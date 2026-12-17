import Nyxis.Authz
import Nyxis.CedarLex

/-!
# Nyxis.CedarSchema — building `Authz.Schema` from a Cedar schema (human-readable format)

Reads a `.cedarschema` document (Cedar's human-readable schema format) and builds nyxis's `Nyxis.Authz.Schema` (tables
and columns, and the effect declaration of each action). It is called at build time from the `nyxis_schema` command of
`Nyxis.Build`, and rejects the following documents (construction fails, so the build fails):

- An action without an effect declaration (`@effect("…")` annotation), or with two or more effects.
- An effect whose referenced table (entity type) is not in the schema, or is the reserved type `Anonymous` or an enum
  type.
- An `update` effect whose referenced columns are not in that table, are empty, or are duplicated.
- An effect whose target table is not in the `resource` of that action's `appliesTo`.
- An `@effect` attached to something other than an action (an entity, a common type, an attribute).
- A malformed or misplaced `@default("…")` (see "Declared defaults" below).
- An action whose parent (`in`) is not a declared action, or a cycle in the action hierarchy (including an action that
  is its own parent).
- A document with namespace, common type (`type`) or enum type declarations, or an action whose `context` declaration
  does not match the context type nyxis determines (the cedar-lean type environment `Authz.Schema.types` cannot be
  built).
- A document that does not follow the grammar.

The effect grammar is `@effect("read T")` / `@effect("list T")` / `@effect("insert T")` /
`@effect("update T(c1, c2, …)")` / `@effect("delete T")` / `@effect("upload T")` / `@effect("download T")` /
`@effect("mail T(recipientColumn; subjectColumn, bodyColumn…)")` /
`@effect("call <destination> <method> <path | url: column> T(column, …) (sync [<seconds>s] -> <record type> | async)")`.
`T` is an entity type. `list` is a listing (each row of the table is judged and only the permitted rows are returned).
`upload` / `download` issue signed URLs for an attachment (declared external effects) and are rejected unless table `T`
has an attachment column declaration `@attachment("column")` (a String column that stores the name of the attached
object). `@attachment` is at most one per table and cannot be attached to an entity that is not a table. `mail` sends
mail (a declared external effect); the recipient column (an email address) and the subject and body columns must be
String (required) columns of `T`, and empty, duplicated or missing columns are rejected. `call` is an external API call
(a declared external effect). The destination is a reserved-style `entity Stripe;` carrying
`@external("base: https://…; auth: bearer <ENV_VAR_NAME> | header <header-name> <ENV_VAR_NAME> | none")` (not a table;
it cannot have attributes, parents or tags, and cannot appear as a principal, resource, attribute type or parent in
`appliesTo`). The same annotation may also declare `body: json | form` (the format of the bodies sent to the
destination; `json` if omitted) and `idempotency: <header-name>` (the header that carries an idempotency key whose value
nyxis determines). Rejected (`docs/external-calls.md` §3.4): naming a type without `@external`, a `base` that is not
`https://`, a malformed `auth`, an unknown `body` format, a malformed or reserved `idempotency` header name, a path containing placeholders other than `{key}` or `?` / `#`, a fixed path for a
destination without `base` (use `url: column`) and `url: column` for a destination with `base`, body columns for `GET` /
`DELETE`, missing or duplicated columns or columns named like a `context.values` attribute, a response type that cannot
be built as a record type, `->` with `async` (and a missing `->` with `sync`), and a non-String `url:` column. For a
`call` action that declares `context.values`, the proposed values go into the decision context and the body (`proposes`
of `EffectKind.call`). The reserved type `Service` (the service principal) is, like `Anonymous`, not a table and cannot
have attributes, parents or tags. It may be written only as a principal in `appliesTo` of actions in a source schema
that declares `entity Service;`.

The parsed grammar is Cedar's human-readable schema (`namespace`, `entity` (`in`, `=`, `tags`, `enum`), `action` (`in`,
`appliesTo`), `type`, annotations, `//` comments). Cedar's schema format has no block comments `/* */`; they are
rejected, as in the policy format. The lexical rules (identifiers, whitespace, string escapes) are shared with the
policy format (`Nyxis.CedarLex`). Cedar's own validation of the schema is done separately with `cedar validate`; here
nyxis checks the structure and effect declarations it needs.

cedar-lean's `Cedar.Validation.Schema` has no annotations, so nyxis does the parsing and builds the type environment
(attribute types, `appliesTo`, ancestors, context types) from the same document, storing it in `Authz.Schema.types`
(used by the precondition check for restricting decision materials; `Nyxis.Materials`). The ancestors of an action are
the transitive closure of its parents (`in`), as in Cedar. This construction code is not covered by proofs; its behavior
is checked by the tests in `Test/Schema.lean` and `Test/Smoke.lean` (Assumption 1 in `ASSUMPTIONS.md`).
-/

namespace Nyxis.CedarSchema

open Cedar.Spec
open Nyxis.Db
open Nyxis.CedarLex

/-! ## Lexing -/

/-- Single-character symbols. `::` is handled separately. -/
def symbolChars : List Char := ['{', '}', '[', ']', '(', ')', ',', ';', ':', '?', '=', '@', '<', '>']

/-- The lexer proper. Fuel is the remaining character count (each step reads at least one character). The tokens read
    so far are accumulated in reverse. -/
def tokenizeAux : Nat → List Char → Nat → Nat → List Tok → Except CedarLex.Error (List Tok)
  | 0, _, line, col, _ => .error ⟨⟨line, col⟩, "internal error: lexer ran out of fuel"⟩
  | fuel + 1, cs, line, col, acc =>
    match cs with
    | [] => .ok acc.reverse
    | '\n' :: rest => tokenizeAux fuel rest (line + 1) 1 acc
    | '/' :: '/' :: rest => tokenizeAux fuel (rest.dropWhile (fun c => c != '\n' && c != '\r')) line col acc
    | '/' :: '*' :: _ => .error ⟨⟨line, col⟩, "the schema format has no block comments /* */ (use //)"⟩
    | '"' :: rest =>
      match readRaw ⟨line, col⟩ (rest.length + 1) rest line (col + 1) [] with
      | .ok (raw, rest', line', col') =>
        match unescape raw with
        | .ok s => tokenizeAux fuel rest' line' col' (⟨.str s, ⟨line, col⟩⟩ :: acc)
        | .error msg => .error ⟨⟨line, col⟩, s!"string literal escape: {msg}"⟩
      | .error e => .error e
    | ':' :: ':' :: rest => tokenizeAux fuel rest line (col + 2) (⟨.sym "::", ⟨line, col⟩⟩ :: acc)
    | c :: rest =>
      if isSpace c then tokenizeAux fuel rest line (col + 1) acc
      else if isIdentStart c then
        let (a, r) := takeIdent rest
        let s := String.ofList (c :: a)
        tokenizeAux fuel r line (col + s.length) (⟨.ident s, ⟨line, col⟩⟩ :: acc)
      else if symbolChars.contains c then
        tokenizeAux fuel rest line (col + 1) (⟨.sym c.toString, ⟨line, col⟩⟩ :: acc)
      else .error ⟨⟨line, col⟩, s!"unexpected character '{c}'"⟩

/-- Turns the characters of a document into a token sequence. -/
def tokenizeChars (cs : List Char) : Except CedarLex.Error (List Tok) :=
  tokenizeAux (cs.length + 1) cs 1 1 []

/-- Turns a document into a token sequence. -/
def tokenize (s : String) : Except CedarLex.Error (List Tok) := tokenizeChars s.toList

/-! ## Syntax tree -/

/-- An annotation `@key("value")`. A `@key` without a value has the empty string. -/
structure Annotation where
  key : String
  value : String
  pos : Pos
  deriving Repr, Inhabited

/-- A type: a path (entity type, common type, primitive), a set, or a record (attributes are name, whether optional,
    type; `defaults` are the `@default("…")` annotations on the attributes, by attribute name). -/
inductive Ty where
  | path (p : List String)
  | set (elem : Ty)
  | record (attrs : List (String × Bool × Ty)) (defaults : List (String × Annotation))
  deriving Repr, Inhabited

/-- An `entity` declaration. -/
structure Entity where
  annotations : List Annotation
  names : List String
  parents : List (List String)
  /-- `= Type` (the `=` is optional). `none` if absent. -/
  shape : Option Ty
  tags : Option Ty
  /-- The choices of `enum ["a", "b"]`. `none` if not an enum. -/
  enum : Option (List String)
  pos : Pos
  deriving Repr, Inhabited

/-- An `action` declaration. -/
structure Action where
  annotations : List Annotation
  names : List String
  parents : List (List String × String)
  principals : Option (List (List String))
  resources : Option (List (List String))
  context : Option Ty
  pos : Pos
  deriving Repr, Inhabited

/-- A `type` declaration (common type). -/
structure TypeAlias where
  annotations : List Annotation
  name : String
  ty : Ty
  pos : Pos
  deriving Repr, Inhabited

inductive Decl where
  | entity (e : Entity)
  | action (a : Action)
  | typeAlias (t : TypeAlias)
  deriving Repr, Inhabited

/-- A namespace and its declarations. Top-level declarations go into the namespace with the empty path. -/
structure Namespace where
  path : List String
  decls : List Decl
  deriving Repr, Inhabited

abbrev Document := List Namespace

/-! ## Parsing -/

def expectStr : P String := do
  match ← cur with
  | some ⟨.str s, _⟩ => advance; return s
  | _ => failUnexpected "a string"

/-- A name (identifier or string). -/
def expectName : P String := do
  match ← cur with
  | some ⟨.ident s, _⟩ | some ⟨.str s, _⟩ => advance; return s
  | _ => failUnexpected "a name (identifier or string)"

/-- One or more items separated by `,`. -/
def sepByComma (item : P α) : P (List α) := do
  let first ← item
  let rest ← manyWhile (atSym ",") (do advance; item)
  return first :: rest

/-- A path `A::B::C`. -/
def parsePath : P (List String) := do
  let first ← expectIdent
  let rest ← manyWhile (atSym "::") (do advance; expectIdent)
  return first :: rest

/-- A sequence of annotations `@key("value")` / `@key`. -/
def parseAnnotations : P (List Annotation) :=
  manyWhile (atSym "@") do
    let pos ← curPos
    advance
    let key ← expectIdent
    let value ← if ← atSym "(" then
        advance
        let v ← expectStr
        expectSym ")"
        pure v
      else pure ""
    return ⟨key, value, pos⟩

/-- A type: a `{ … }` record, `Set<…>`, or a path. Fuel is the number of tokens. -/
def parseType : Nat → P Ty
  | 0 => fail "internal error: type parser ran out of fuel"
  | fuel + 1 => do
    if ← atSym "{" then
      advance
      let entries ← manyWhile (do return !(← atSym "}")) do
        let annots ← parseAnnotations
        if let some a := annots.find? (·.key == "effect") then
          throw ⟨a.pos, "@effect may be attached only to actions (found on an attribute)"⟩
        let defaults := annots.filter (·.key == "default")
        if let _ :: second :: _ := defaults then
          throw ⟨second.pos, "more than one @default on an attribute"⟩
        let name ← expectName
        let optional ← if ← atSym "?" then advance; pure true else pure false
        expectSym ":"
        let ty ← parseType fuel
        if ← atSym "," then advance
        else unless ← atSym "}" do failUnexpected "',' or '}'"
        return ((name, optional, ty), defaults.head?.map (name, ·))
      expectSym "}"
      return .record (entries.map (·.1)) (entries.filterMap (·.2))
    else
      let p ← parsePath
      if p == ["Set"] && (← atSym "<") then
        advance
        let t ← parseType fuel
        expectSym ">"
        return .set t
      else return .path p

def parseTypeTop : P Ty := do parseType ((← get).size + 1)

/-- A list of entity types: `T` or `[T1, T2, …]` (may be empty). -/
def parseTypeList : P (List (List String)) := do
  if ← atSym "[" then
    advance
    if ← atSym "]" then
      advance
      return []
    let tys ← sepByComma parsePath
    expectSym "]"
    return tys
  else return [← parsePath]

/-- A possibly qualified name: `"name"`, `name`, `NS::Action::"name"`, `NS::name`. Returns the path and the name. -/
def parseQualName : P (List String × String) := do
  match ← cur with
  | some ⟨.str s, _⟩ => advance; return ([], s)
  | _ =>
    let first ← expectIdent
    go ((← get).size + 1) [first]
where
  go : Nat → List String → P (List String × String)
    | 0, _ => fail "internal error: parser ran out of fuel"
    | fuel + 1, acc => do
      if ← atSym "::" then
        advance
        match ← cur with
        | some ⟨.ident s, _⟩ => advance; go fuel (s :: acc)
        | some ⟨.str s, _⟩ => advance; return (acc.reverse, s)
        | _ => failUnexpected "an identifier or a string"
      else
        match acc with
        | name :: path => return (path.reverse, name)
        | [] => fail "internal error: empty name"

def parseQualNameList : P (List (List String × String)) := do
  if ← atSym "[" then
    advance
    if ← atSym "]" then
      advance
      return []
    let ns ← sepByComma parseQualName
    expectSym "]"
    return ns
  else return [← parseQualName]

/-- An `entity` declaration (after `entity` has been read). -/
def parseEntity (annotations : List Annotation) (pos : Pos) : P Entity := do
  let names ← sepByComma expectIdent
  if ← atIdent "enum" then
    advance
    expectSym "["
    let choices ← sepByComma expectStr
    expectSym "]"
    expectSym ";"
    return { annotations, names, parents := [], shape := none, tags := none, enum := some choices, pos }
  let parents ← if ← atIdent "in" then advance; parseTypeList else pure []
  let shape ← if ← atSym "=" then
      advance
      some <$> parseTypeTop
    else if ← atSym "{" then some <$> parseTypeTop
    else pure none
  let tags ← if ← atIdent "tags" then advance; some <$> parseTypeTop else pure none
  expectSym ";"
  return { annotations, names, parents, shape, tags, enum := none, pos }

inductive AppDecl where
  | principal (tys : List (List String))
  | resource (tys : List (List String))
  | context (ty : Ty)

/-- An `action` declaration (after `action` has been read). -/
def parseAction (annotations : List Annotation) (pos : Pos) : P Action := do
  let names ← sepByComma expectName
  let parents ← if ← atIdent "in" then advance; parseQualNameList else pure []
  let mut principals := none
  let mut resources := none
  let mut context := none
  if ← atIdent "appliesTo" then
    advance
    expectSym "{"
    let decls ← manyWhile (do return !(← atSym "}")) do
      let keyPos ← curPos
      let key ← expectIdent
      expectSym ":"
      let d ← match key with
        | "principal" => AppDecl.principal <$> parseTypeList
        | "resource" => AppDecl.resource <$> parseTypeList
        | "context" => AppDecl.context <$> parseTypeTop
        | other => throw ⟨keyPos, s!"unexpected key {other} in appliesTo (principal / resource / context)"⟩
      if ← atSym "," then advance
      else unless ← atSym "}" do failUnexpected "',' or '}'"
      return (keyPos, d)
    expectSym "}"
    for (keyPos, d) in decls do
      match d with
      | .principal tys =>
        if principals.isSome then throw ⟨keyPos, "appliesTo has principal twice"⟩
        principals := some tys
      | .resource tys =>
        if resources.isSome then throw ⟨keyPos, "appliesTo has resource twice"⟩
        resources := some tys
      | .context ty =>
        if context.isSome then throw ⟨keyPos, "appliesTo has context twice"⟩
        context := some ty
  expectSym ";"
  return { annotations, names, parents, principals, resources, context, pos }

/-- A `type` declaration (after `type` has been read). -/
def parseTypeAlias (annotations : List Annotation) (pos : Pos) : P TypeAlias := do
  let name ← expectIdent
  expectSym "="
  let ty ← parseTypeTop
  expectSym ";"
  return { annotations, name, ty, pos }

/-- One declaration (after its annotations have been read). -/
def parseDecl (annotations : List Annotation) (pos : Pos) : P Decl := do
  match ← cur with
  | some ⟨.ident "entity", _⟩ => advance; Decl.entity <$> parseEntity annotations pos
  | some ⟨.ident "action", _⟩ => advance; Decl.action <$> parseAction annotations pos
  | some ⟨.ident "type", _⟩ => advance; Decl.typeAlias <$> parseTypeAlias annotations pos
  | _ => failUnexpected "entity / action / type"

/-- The declarations inside a namespace (up to just before `}`). -/
def parseNamespaceBody : P (List Decl) :=
  manyWhile (do return !(← atSym "}")) do
    let pos ← curPos
    let annotations ← parseAnnotations
    parseDecl annotations pos

/-- The whole document: `namespace` blocks and top-level declarations (each top-level declaration is listed as a
    namespace with the empty path. Annotations on a namespace itself are not effects, so they are skipped, and `@effect`
    is rejected). -/
def parseDocument : P Document :=
  manyWhile (do return !(← atEnd)) do
    let pos ← curPos
    let annotations ← parseAnnotations
    if ← atIdent "namespace" then
      if let some a := annotations.find? (·.key == "effect") then
        throw ⟨a.pos, "@effect may be attached only to actions (found on a namespace)"⟩
      advance
      let path ← parsePath
      expectSym "{"
      let decls ← parseNamespaceBody
      expectSym "}"
      return ⟨path, decls⟩
    else
      let d ← parseDecl annotations pos
      return ⟨[], [d]⟩

/-- Parses a document given as its characters. -/
def parseDocumentChars (cs : List Char) : Except CedarLex.Error Document := do
  runToEnd parseDocument (← tokenizeChars cs) (endPosChars cs) "document"

/-- Parses a document. -/
def parseDocumentString (s : String) : Except CedarLex.Error Document := parseDocumentChars s.toList

/-! ## Effect declarations -/

/-- A `call` effect declaration (parsed): the destination name, the method, a fixed path (`path`) or `url: column`
    (`urlColumn`), the timing (`sync` / `async`), the overridden `sync` limit (seconds), and the response type. -/
structure CallSpec where
  destination : String
  method : String
  path : Option String := none
  urlColumn : Option String := none
  mode : String
  timeout : Option Nat := none
  response : Option Ty := none
  deriving Repr, Inhabited

/-- The contents of `@effect("…")`: the kind, the table path, the `update` columns (the content columns for `mail`, the
    body columns for `call`), the `mail` recipient column (`target`), and the `call` declaration (`call`). -/
structure EffectSpec where
  kind : String
  table : List String
  columns : List String
  target : Option String := none
  call : Option CallSpec := none
  deriving Repr, Inhabited

def effectKinds : List String := ["read", "list", "insert", "update", "delete", "upload", "download", "mail", "call"]

/-! `splitChars`, `splitText`, `wordsBy`, `natOfChars`, `intOfChars`, `wordsOf` and `trimmed` work on the list of
characters of a string by structural recursion, so that the parse of a schema text can be evaluated by unfolding
definitions. -/

/-- Splits a list of characters at each occurrence of a non-empty separator, leftmost first and without overlap (an
    empty separator does not split). `skip` counts the characters of a separator still to be passed over. -/
def splitChars (sep : List Char) (cs : List Char) : List (List Char) :=
  if sep.isEmpty then [cs] else go cs 0 []
where
  go : List Char → Nat → List Char → List (List Char)
    | [], _, acc => [acc.reverse]
    | _ :: rest, skip + 1, acc => go rest skip acc
    | c :: rest, 0, acc =>
      if sep.isPrefixOf (c :: rest) then acc.reverse :: go rest (sep.length - 1) [] else go rest 0 (c :: acc)

/-- Splits a string at each occurrence of a separator (`splitChars`). -/
def splitText (s : String) (sep : String) : List String := (splitChars sep.toList s.toList).map String.ofList

/-- The maximal non-empty runs of characters that do not satisfy `p`. -/
def wordsBy (p : Char → Bool) (s : String) : List String := go s.toList []
where
  go : List Char → List Char → List String
    | [], acc => if acc.isEmpty then [] else [String.ofList acc.reverse]
    | c :: rest, acc =>
      if p c then (if acc.isEmpty then go rest [] else String.ofList acc.reverse :: go rest []) else go rest (c :: acc)

/-- Reads a decimal natural number: digits, where single `_` separators are allowed after a digit and not at the end. -/
def natOfChars (cs : List Char) : Option Nat := go cs false 0
where
  go : List Char → Bool → Nat → Option Nat
    | [], lastWasDigit, n => if lastWasDigit then some n else none
    | c :: rest, lastWasDigit, n =>
      if c == '_' then (if lastWasDigit then go rest false n else none)
      else if c.isDigit then go rest true (n * 10 + (c.toNat - '0'.toNat))
      else none

/-- Reads a decimal integer: `natOfChars`, optionally after one `-`. -/
def intOfChars (cs : List Char) : Option Int :=
  match cs with
  | '-' :: rest => (natOfChars rest).map Int.negOfNat
  | _ => (natOfChars cs).map Int.ofNat

/-- Whitespace-separated words (empty words dropped). The separators are the space, the tab and the line feed. -/
def wordsOf (s : String) : List String := wordsBy (fun c => c == ' ' || c == '\t' || c == '\n') s

/-- Strips leading and trailing whitespace (`Char.isWhitespace`). -/
def trimmed (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Strips the trailing `/` characters. -/
def withoutTrailingSlashes (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (· == '/')).reverse

/-- A column name (may be quoted). -/
def columnName (s : String) : String :=
  let t := trimmed s
  if t.length ≥ 2 && t.startsWith "\"" && t.endsWith "\"" then ((t.drop 1).toString.dropEnd 1).toString else t

/-- Whether the only placeholder in a `call` path is `{key}` (every `{` starts a `{key}` and there is no other `}`). -/
def placeholdersOk (path : String) : Bool :=
  match (splitText path "{") with
  | [] => true
  | first :: rest =>
    !first.toList.contains '}' &&
      rest.all fun part => part.startsWith "key}" && !(part.drop 4).toString.toList.contains '}'

/-- Whether a string can be used as a fixed `call` path: printable ASCII starting with `/`, without `?`, `#`, `"`, `\`
    or whitespace (up to 2048 characters), whose only placeholder is `{key}`. -/
def validCallPath (path : String) : Bool :=
  path.startsWith "/" && path.length ≤ 2048 &&
    path.toList.all (fun c => 33 ≤ c.toNat && c.toNat ≤ 126 && c != '?' && c != '#' && c != '"' && c != '\\') &&
    placeholdersOk path

/-- Parses
    `call <destination> <method> <path | url: column> <T>(<column>, …) (sync [<seconds>s] -> <record type> | async)`. It
    is read as a string (the path contains `/` and `{`, which the lexer does not handle). -/
def parseCallEffect (text : String) (pos : Pos) : Except CedarLex.Error EffectSpec := do
  let form := "call <destination> <GET|POST|PUT|PATCH|DELETE> <path | url: column> <T>(<column>, …) (sync [<seconds>s] -> <record type> | async)"
  let err {α} (msg : String) : Except CedarLex.Error α := .error ⟨pos, s!"@effect(\"{text}\") syntax: {msg}"⟩
  let (head, responseText) ← match (splitText text "->") with
    | [h] => pure (h, none)
    | [h, t] => pure (h, some t)
    | _ => err s!"only one -> is allowed ({form})"
  let [before, afterOpen] := splitText head "("
    | err s!"T(column, …) must have exactly one pair of parentheses ({form})"
  let [inside, tail] := splitText afterOpen ")"
    | err s!"T(column, …) must have exactly one pair of parentheses ({form})"
  let columns ← if (trimmed inside).isEmpty then pure [] else
    let names := ((splitText inside ",")).map columnName
    if names.any (· == "") then err "a body column has an empty name" else pure names
  let (destination, method, path, urlColumn, table) ← match wordsOf before with
    | ["call", dest, method, "url:", col, table] => pure (dest, method, none, some (columnName col), table)
    | ["call", dest, method, spec, table] =>
      if spec.startsWith "url:" then pure (dest, method, none, some (columnName (spec.drop 4).toString), table)
      else
        unless validCallPath spec do
          err s!"path {spec} must be printable ASCII starting with /, must not contain ? or #, and its only placeholder may be {"{key}"}"
        pure (dest, method, some spec, none, table)
    | _ => err form
  unless ["GET", "POST", "PUT", "PATCH", "DELETE"].contains method do
    err s!"unknown method {method} (GET / POST / PUT / PATCH / DELETE)"
  let (mode, timeout) ← match wordsOf tail with
    | ["sync"] => pure ("sync", none)
    | ["sync", secs] =>
      if secs.endsWith "s" then
        match natOfChars (secs.dropEnd 1).toString.toList with
        | some n => if n > 0 then pure ("sync", some n) else err "the sync limit must be at least 1 second"
        | none => err s!"the sync limit {secs} must have the form <seconds>s"
      else err s!"the sync limit {secs} must have the form <seconds>s"
    | ["async"] => pure ("async", none)
    | _ => err s!"T(column, …) must be followed by sync [<seconds>s] or async ({form})"
  let response ← match responseText with
    | none => pure none
    | some t =>
      match runToEnd parseTypeTop (← (tokenize t).mapError fun e => ⟨pos, s!"@effect(\"{text}\") syntax: response type: {e.msg}"⟩)
          (endPos t) "response type" with
      | .ok ty => pure (some ty)
      | .error e => err s!"response type: {e.msg}"
  if mode == "async" && response.isSome then err "async cannot have -> <response type> (the response is discarded)"
  if mode == "sync" && response.isNone then err "sync requires a response type written as -> <record type>"
  return { kind := "call", table := (splitText table "::"), columns,
           call := some { destination, method, path, urlColumn, mode, timeout, response } }

/-- Parses an effect string `read T` / `list T` / `insert T` / `update T(c1, c2, …)` / `delete T` / `upload T` /
    `download T` / `mail T(recipientColumn; subjectColumn, bodyColumn…)` / `call …`. -/
def parseEffectText (text : String) (pos : Pos) : Except CedarLex.Error EffectSpec :=
  if (wordsOf text).head? == some "call" then parseCallEffect text pos else
  let body : P EffectSpec := do
    let kind ← expectIdent
    unless effectKinds.contains kind do
      fail s!"unknown effect kind {kind} (read / list / insert / update / delete / upload / download / mail / call)"
    let table ← parsePath
    let (target, columns) ← if kind == "update" then
        expectSym "("
        let cols ← if ← atSym ")" then pure [] else sepByComma expectName
        expectSym ")"
        pure (none, cols)
      else if kind == "mail" then
        expectSym "("
        let target ← expectName
        expectSym ";"
        let cols ← if ← atSym ")" then pure [] else sepByComma expectName
        expectSym ")"
        pure (some target, cols)
      else pure (none, [])
    unless ← atEnd do failUnexpected "the end of the effect"
    return { kind, table, columns, target }
  let run : Except CedarLex.Error EffectSpec := do
    let (spec, _) ← body.run (PState.start (← tokenize text) (endPos text))
    pure spec
  match run with
  | .ok spec => .ok spec
  | .error e => .error ⟨pos, s!"@effect(\"{text}\") syntax: {e.msg}"⟩

/-- Header names nyxis or curl sets itself; an idempotency header may not use them (compared case-insensitively). -/
def reservedHeaderNames : List String :=
  ["authorization", "content-type", "content-length", "host", "transfer-encoding", "connection", "cookie"]

/-- The named signature schemes nyxis provides for receiving (`signature: <scheme> <ENV_VAR_NAME>`). -/
def signatureSchemeOf : String → Option SignatureScheme
  | "stripe-v1" => some .stripeV1
  | _ => none

/-- A receive path: `/` followed by non-empty segments of ASCII letters, digits, `-`, `_` and `.` separated by `/`, at
    most 128 characters, with no `.` / `..` segment, and neither the fixed health path `/health` nor the readiness
    path `/health/ready`. -/
def validReceivePath (p : String) : Bool :=
  p.length ≤ 128 && p != "/health" && p != "/health/ready" &&
    match (splitText p "/") with
    | "" :: segments =>
      !segments.isEmpty && segments.all fun seg =>
        !seg.isEmpty && seg != "." && seg != ".." &&
          seg.toList.all fun c => c.toNat < 128 && (c.isAlphanum || c == '-' || c == '_' || c == '.')
    | _ => false

/-- A top-level JSON key holding the notification ID: ASCII letters, digits, `-`, `_` and `.`, 1 to 128 characters. -/
def validBodyKey (k : String) : Bool :=
  k.length > 0 && k.length ≤ 128 &&
    k.toList.all fun c => c.toNat < 128 && (c.isAlphanum || c == '-' || c == '_' || c == '.')

/-- Parses the contents of
    `@external("base: https://…; auth: bearer <ENV_VAR_NAME> | header <header-name> <ENV_VAR_NAME> | none; body: json | form; idempotency: <header-name>")`.
    `base` may be omitted (a destination addressed by `url: column`). `auth` is required. `body` (the format of the
    bodies sent to the destination) may be omitted and is then `json`. `idempotency` (the name of the header that
    carries the idempotency key nyxis determines) may be omitted and then no such header is sent. Environment variable
    names consist of uppercase ASCII letters, digits and `_` (starting with an uppercase letter). An idempotency header
    name consists of ASCII letters, digits and `-`, starts with a letter, is at most 64 characters long, and is neither
    a header nyxis sets itself (`reservedHeaderNames`) nor the header named by `auth`.
    Receiving (`receive: <path>; signature: <scheme> <ENV_VAR_NAME>; event: header <header-name> | body <key>`) is
    declared with all three keys or none: `receive` is a fixed path (`/` followed by segments of ASCII letters, digits,
    `-`, `_` and `.`, at most 128 characters, no empty, `.` or `..` segment, neither `/health` nor `/health/ready`:
    `validReceivePath`), `signature` names a scheme nyxis provides (`stripe-v1`) and
    the environment variable holding the secret, and `event` says where the notification ID is read. -/
def parseExternal (value : String) (pos : Pos) : Except CedarLex.Error Destination := do
  let form := "@external(\"base: https://…; auth: bearer <ENV_VAR_NAME> | header <header-name> <ENV_VAR_NAME> | none; body: json | form; idempotency: <header-name>; receive: <path>; signature: stripe-v1 <ENV_VAR_NAME>; event: header <header-name> | body <key>\")"
  let err {α} (msg : String) : Except CedarLex.Error α := .error ⟨pos, s!"@external syntax: {msg} ({form})"⟩
  let validEnv (env : String) : Bool :=
    env.length > 0 && env.length ≤ 128 && (env.toList.head?.map Char.isUpper).getD false &&
      env.toList.all fun c => c.toNat < 128 && (c.isUpper || c.isDigit || c == '_')
  let validHeaderName (name : String) : Bool :=
    name.length > 0 && name.length ≤ 128 &&
      name.toList.all fun c => c.toNat < 128 && (c.isAlphanum || c == '-')
  let mut base : Option String := none
  let mut auth : Option DestinationAuth := none
  let mut body : Option CallBody := none
  let mut idempotency : Option String := none
  let mut receivePath : Option String := none
  let mut signature : Option (SignatureScheme × String) := none
  let mut event : Option EventIdAt := none
  for item in (splitText value ";") do
    let item := trimmed item
    if item.isEmpty then continue
    let (key, v) := match (splitText item ":") with
      | k :: rest => (trimmed k, trimmed (":".intercalate rest))
      | [] => ("", "")
    match key with
    | "base" =>
      if base.isSome then err "base appears twice"
      unless isHttpsUrl v do err s!"base {v} must be a URL starting with https://"
      base := some (withoutTrailingSlashes v)
    | "auth" =>
      if auth.isSome then err "auth appears twice"
      match wordsOf v with
      | ["none"] => auth := some .none
      | ["bearer", env] =>
        unless validEnv env do err s!"environment variable name {env} must start with an uppercase letter and contain only uppercase letters, digits and _"
        auth := some (.bearer env)
      | ["header", name, env] =>
        unless validHeaderName name do err s!"header name {name} must contain only alphanumerics and -"
        unless validEnv env do err s!"environment variable name {env} must start with an uppercase letter and contain only uppercase letters, digits and _"
        auth := some (.header name env)
      | _ => err s!"auth {v} must be one of bearer <ENV_VAR_NAME> / header <header-name> <ENV_VAR_NAME> / none"
    | "body" =>
      if body.isSome then err "body appears twice"
      match v with
      | "json" => body := some .json
      | "form" => body := some .form
      | _ => err s!"unknown body format {v} (json / form)"
    | "idempotency" =>
      if idempotency.isSome then err "idempotency appears twice"
      unless validHeaderName v && v.length ≤ 64 && (v.toList.head?.map Char.isAlpha).getD false do
        err s!"idempotency header name {v} must start with a letter, contain only alphanumerics and -, and be at most 64 characters long"
      if reservedHeaderNames.contains v.toLower then
        err s!"idempotency header name {v} is a header nyxis sets itself"
      idempotency := some v
    | "receive" =>
      if receivePath.isSome then err "receive appears twice"
      unless validReceivePath v do
        err s!"receive path {v} must be / followed by segments of letters, digits, -, _ and . (at most 128 characters, not /health)"
      receivePath := some v
    | "signature" =>
      if signature.isSome then err "signature appears twice"
      match wordsOf v with
      | [scheme, env] =>
        let some sch := signatureSchemeOf scheme | err s!"unknown signature scheme {scheme} (stripe-v1)"
        unless validEnv env do err s!"environment variable name {env} must start with an uppercase letter and contain only uppercase letters, digits and _"
        signature := some (sch, env)
      | _ => err s!"signature {v} must be <scheme> <ENV_VAR_NAME> (e.g. stripe-v1 NYXIS_RECV_STRIPE)"
    | "event" =>
      if event.isSome then err "event appears twice"
      match wordsOf v with
      | ["header", name] =>
        unless validHeaderName name && name.length ≤ 64 && (name.toList.head?.map Char.isAlpha).getD false do
          err s!"event header name {name} must start with a letter, contain only alphanumerics and -, and be at most 64 characters long"
        event := some (.header name)
      | ["body", key] =>
        unless validBodyKey key do
          err s!"event body key {key} must contain only letters, digits, -, _ and . (at most 128 characters)"
        event := some (.body key)
      | _ => err s!"event {v} must be header <header-name> or body <key>"
    | other => err s!"unknown key {other} (base / auth / body / idempotency / receive / signature / event)"
  let some a := auth | err "auth is required"
  let receive ← match receivePath, signature, event with
    | none, none, none => pure none
    | some path, some (scheme, secret), some ev => pure (some { path, scheme, secret, event := ev : Receive })
    | none, _, _ => err "signature and event require receive (the path notifications are sent to)"
    | some _, none, _ => err "receive requires signature (the scheme and the environment variable holding the secret)"
    | some _, some _, none => err "receive requires event (where the notification ID is read: header <header-name> or body <key>)"
  if let (some name, .header authName _) := (idempotency, a) then
    if name.toLower == authName.toLower then
      err s!"idempotency header name {name} is the header named by auth"
  return { base, auth := a, body := body.getD .json, idempotency, receive }

/-! ## Construction and checks -/

/-- A table (entity type), its columns, its attachment column (`@attachment("column")`), and the declared defaults of
    its required attributes (`@default("…")`). -/
structure TableInfo where
  ty : EntityType
  columns : List Column
  pos : Pos
  attachment : Option Column := none
  defaults : List (Column × Value) := []

/-- `@attachment("column")` (attachment column): reads the column name from the annotation on the entity. `none` if
    absent. Rejects two or more annotations and an empty name. -/
def attachmentColumnOf (e : Entity) : Except CedarLex.Error (Option (String × Pos)) := do
  match e.annotations.filter (·.key == "attachment") with
  | [] => return none
  | [a] =>
    let col := (trimmed a.value)
    if col.isEmpty then throw ⟨a.pos, "@attachment must name one column that stores the name of the attached object"⟩
    return some (col, a.pos)
  | _ :: second :: _ => throw ⟨second.pos, "more than one @attachment (one per entity)"⟩

/-- The construction context: tables, entity types that are not tables (with the reason), common types, and named
    destinations (`@external`). -/
structure Ctx where
  tables : List TableInfo := []
  nonTables : List (EntityType × String) := []
  commons : List ((List String × String) × Ty) := []
  destinations : List (String × Destination × Pos) := []

/-- Whether `ty` is the name of a named destination. -/
def Ctx.isDestination (ctx : Ctx) (ty : EntityType) : Bool :=
  ty.path.isEmpty && ctx.destinations.any (·.1 == ty.id)

/-- Whether `ty` is a named destination that declares receiving (`receive:`). Only such a type can be the principal of
    an action (the principal of a notification nyxis verified). -/
def Ctx.isReceiver (ctx : Ctx) (ty : EntityType) : Bool :=
  ty.path.isEmpty && ctx.destinations.any fun d => d.1 == ty.id && d.2.1.receive.isSome

/-- The types of the destinations that declare receiving. -/
def Ctx.receiverTypes (ctx : Ctx) : List EntityType :=
  ctx.destinations.filterMap fun d => if d.2.1.receive.isSome then some ⟨d.1, []⟩ else none

/-- Resolves a path inside namespace `ns`. An unqualified name is in the same namespace; a qualified name is absolute.
    -/
def resolveType (ns : List String) : List String → EntityType
  | [n] => ⟨n, ns⟩
  | p => ⟨p.getLastD "", p.dropLast⟩

def showType (t : EntityType) : String := toString t

/-- Whether this is the reserved type `Anonymous` (top level). -/
def isReservedAnonymous (ns : List String) (name : String) : Bool :=
  ns.isEmpty && name == "Anonymous"

/-- Whether this is the reserved type `Service` (the service principal; top level). -/
def isReservedService (ns : List String) (name : String) : Bool :=
  ns.isEmpty && name == "Service"

/-- Whether this is a reserved type (`Anonymous` / `Service`). Neither is a table, and neither can have attributes,
    parents or tags. -/
def isReserved (ns : List String) (name : String) : Bool :=
  isReservedAnonymous ns name || isReservedService ns name

/-- A description of a reserved type. -/
def reservedLabel (name : String) : String :=
  if name == "Service" then "reserved type Service (the service principal)" else "reserved type Anonymous (the anonymous principal)"

/-- Gets the columns (attribute names) from an entity's shape. It must be a record or a common type that is a record. -/
def columnsOfShape (ctx : Ctx) (ns : List String) (pos : Pos) : Option Ty → Except CedarLex.Error (List Column)
  | none => .ok []
  | some (.record attrs _) => do
    let cols := attrs.map (·.1)
    if let some d := firstDuplicate cols then
      throw ⟨pos, s!"attribute {d} is duplicated"⟩
    return cols
  | some (.path p) =>
    let key := match p with
      | [n] => (ns, n)
      | p => (p.dropLast, p.getLastD "")
    match ctx.commons.lookup key with
    | some (.record attrs _) => .ok (attrs.map (·.1))
    | some _ => .error ⟨pos, s!"entity shape {"::".intercalate p} is not a common type that is a record"⟩
    | none => .error ⟨pos, s!"entity shape {"::".intercalate p} must be a record or a common type that is a record"⟩
  | some (.set _) => .error ⟨pos, "an entity shape must be a record, not a set"⟩

/-- Collects the common types. -/
def collectCommons (doc : Document) : Except CedarLex.Error Ctx := do
  let mut ctx : Ctx := {}
  for ns in doc do
    for d in ns.decls do
      if let .typeAlias t := d then
        if let some a := t.annotations.find? (·.key == "effect") then
          throw ⟨a.pos, s!"@effect may be attached only to actions (found on common type {t.name})"⟩
        if (ctx.commons.lookup (ns.path, t.name)).isSome then
          throw ⟨t.pos, s!"common type {t.name} is duplicated"⟩
        ctx := { ctx with commons := ctx.commons ++ [((ns.path, t.name), t.ty)] }
  return ctx

/-! ### Declared defaults

`@default("…")` on an attribute of a table's own record declares the value that a migration writes into the existing rows
when that attribute is a new required column (`Nyxis.Internal.Migrate`); nothing else uses it (a request always gives
every required value, and the decision never sees a default). It is accepted only on a required `Bool` (`"true"` /
`"false"`), `Long` (a decimal integer in range) or `String` (the text itself) attribute directly in a table's record.
Rejected: two `@default` on one attribute, an optional attribute, another type, a text that is not a value of the type,
and `@default` anywhere else (on a declaration itself, nested records, common types, tags, action contexts, entities that
are not tables). -/

/-- Whether a type carries any `@default`. -/
def Ty.hasDefaults : Ty → Bool
  | .path _ => false
  | .set elem => elem.hasDefaults
  | .record attrs defaults => !defaults.isEmpty || attrs.attach.any fun ⟨(_, _, ty), _⟩ => ty.hasDefaults
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    have := List.sizeOf_lt_of_mem ‹(_, _, ty) ∈ attrs›
    simp only [Prod.mk.sizeOf_spec] at this
    omega

/-- The value of `@default("text")` on an attribute of type `ty`. -/
def defaultValue (ty : Ty) (text : String) : Except String Value :=
  match ty with
  | .path ["Bool"] =>
    match text with
    | "true" => .ok (.prim (.bool true))
    | "false" => .ok (.prim (.bool false))
    | _ => .error "a Bool default must be \"true\" or \"false\""
  | .path ["Long"] =>
    let digits := match text.toList with
      | '-' :: rest => rest
      | cs => cs
    let decimal := !digits.isEmpty && digits.all Char.isDigit && (digits.length == 1 || digits.head? != some '0')
    match (if decimal then intOfChars text.toList else none).bind Int64.ofInt? with
    | some n => .ok (.prim (.int n))
    | none => .error "a Long default must be a decimal integer in the range of Long"
  | .path ["String"] =>
    if text.toList.contains '\x00' then .error "a String default cannot contain NUL" else .ok (.prim (.string text))
  | _ => .error "@default is supported only on Bool, Long and String attributes"

/-- The declared defaults of a table entity's own record. -/
def tableDefaults (e : Entity) : Except CedarLex.Error (List (Column × Value)) :=
  match e.shape with
  | some (.record attrs defaults) => do
    for (name, _, ty) in attrs do
      if ty.hasDefaults then
        throw ⟨e.pos, s!"@default is only for the attributes of a table's own record (found inside attribute {name})"⟩
    defaults.mapM fun (name, a) => do
      let some (_, optional, ty) := attrs.find? (·.1 == name)
        | throw ⟨a.pos, s!"internal error: @default on an unknown attribute {name}"⟩
      if optional then
        throw ⟨a.pos, s!"@default is only for required attributes ({name} is optional: existing rows read it as missing)"⟩
      let value ← (defaultValue ty a.value).mapError (⟨a.pos, s!"@default of attribute {name}: {·}"⟩)
      return (name, value)
  | some ty => if ty.hasDefaults then throw ⟨e.pos, "@default is only for the attributes of a table's own record"⟩ else pure []
  | none => pure []

/-- Rejects `@default` outside a table's own record: declarations themselves, common types, tags and action contexts (entities that are not tables
    have no attributes; nested records are rejected by `tableDefaults`). -/
def checkDefaultPlacement (doc : Document) : Except CedarLex.Error Unit := do
  for ns in doc do
    for d in ns.decls do
      let annotations := match d with
        | .typeAlias t => t.annotations
        | .action a => a.annotations
        | .entity e => e.annotations
      if let some a := annotations.find? (·.key == "default") then
        throw ⟨a.pos, "@default may be attached only to an attribute of a table (found on a declaration)"⟩
      match d with
      | .typeAlias t =>
        if t.ty.hasDefaults then throw ⟨t.pos, s!"@default is only for the attributes of a table (found in common type {t.name})"⟩
      | .action a =>
        if (a.context.map Ty.hasDefaults).getD false then
          throw ⟨a.pos, s!"@default is only for the attributes of a table (found in the context of action {", ".intercalate a.names})"⟩
      | .entity e =>
        if (e.tags.map Ty.hasDefaults).getD false then
          throw ⟨e.pos, s!"@default is only for the attributes of a table (found in the tags of {", ".intercalate e.names})"⟩

/-- Collects the entity types and splits them into tables and non-table types. -/
def collectEntities (doc : Document) (ctx : Ctx) : Except CedarLex.Error Ctx := do
  let mut ctx := ctx
  for ns in doc do
    for d in ns.decls do
      if let .entity e := d then
        if let some a := e.annotations.find? (·.key == "effect") then
          throw ⟨a.pos, s!"@effect may be attached only to actions (found on entity {", ".intercalate e.names})"⟩
        let attachment ← attachmentColumnOf e
        let external ← match e.annotations.filter (·.key == "external") with
          | [] => pure none
          | [a] => some <$> parseExternal a.value a.pos
          | _ :: second :: _ => throw ⟨second.pos, "more than one @external (one per entity)"⟩
        for name in e.names do
          let ty : EntityType := ⟨name, ns.path⟩
          if ctx.tables.any (·.ty == ty) || ctx.nonTables.any (·.1 == ty) then
            throw ⟨e.pos, s!"entity type {showType ty} is duplicated"⟩
          if let some decl := external then
            -- A named destination: not a table; it cannot have attributes, parents, tags, enum or other annotations.
            if let some (_, pos) := attachment then
              throw ⟨pos, s!"destination {name} (@external) is not a table, so it cannot carry @attachment"⟩
            if e.enum.isSome then throw ⟨e.pos, s!"destination {name} (@external) cannot be an enum"⟩
            if isReserved ns.path name then throw ⟨e.pos, s!"{reservedLabel name} cannot carry @external"⟩
            unless ns.path.isEmpty do throw ⟨e.pos, s!"namespaced destination {showType ty} is not supported"⟩
            let cols ← columnsOfShape ctx ns.path e.pos e.shape
            unless cols.isEmpty && e.parents.isEmpty && e.tags.isNone do
              throw ⟨e.pos, s!"destination {name} (@external) cannot have attributes, parents, or tags"⟩
            if let some r := decl.receive then
              for (other, d, _) in ctx.destinations do
                if let some r' := d.receive then
                  if r'.path == r.path then
                    throw ⟨e.pos, s!"receive path {r.path} of {name} overlaps the receive path of {other} (each service needs its own path)"⟩
                  if r'.secret == r.secret then
                    throw ⟨e.pos, s!"the signature secret {r.secret} of {name} is also the secret of {other} (each service needs its own secret)"⟩
            ctx := { ctx with nonTables := ctx.nonTables ++ [(ty, "an external API destination (@external), not a table")],
                              destinations := ctx.destinations ++ [(name, decl, e.pos)] }
          else if let some _ := e.enum then
            if let some (_, pos) := attachment then
              throw ⟨pos, s!"entity {name} is not a table, so it cannot carry @attachment"⟩
            ctx := { ctx with nonTables := ctx.nonTables ++ [(ty, "an enum type is not a table")] }
          else if isReserved ns.path name then
            if let some (_, pos) := attachment then
              throw ⟨pos, s!"{reservedLabel name} is not a table, so it cannot carry @attachment"⟩
            let cols ← columnsOfShape ctx ns.path e.pos e.shape
            unless cols.isEmpty && e.parents.isEmpty && e.tags.isNone do
              throw ⟨e.pos, s!"{reservedLabel name} cannot have attributes, parents, or tags"⟩
            let reason := if isReservedService ns.path name then "the service principal type reserved by nyxis, not a table"
              else "the anonymous principal type reserved by nyxis, not a table"
            ctx := { ctx with nonTables := ctx.nonTables ++ [(ty, reason)] }
          else
            let cols ← columnsOfShape ctx ns.path e.pos e.shape
            let attachmentColumn ← match attachment with
              | none => pure none
              | some (col, pos) =>
                unless cols.contains col do
                  throw ⟨pos, s!"@attachment column {col} is not in entity {name} (columns: {", ".intercalate cols})"⟩
                pure (some col)
            let defaults ← tableDefaults e
            ctx := { ctx with tables := ctx.tables ++ [{ ty, columns := cols, pos := e.pos, attachment := attachmentColumn,
                                                         defaults }] }
  return ctx

/-- Looks up the effect's target table. -/
def resolveTable (ctx : Ctx) (ns : List String) (p : List String) (pos : Pos) : Except CedarLex.Error TableInfo := do
  let ty := resolveType ns p
  match ctx.tables.find? (·.ty == ty) with
  | some t => return t
  | none =>
    match ctx.nonTables.lookup ty with
    | some reason => throw ⟨pos, s!"the effect target {showType ty} is not a table ({reason})"⟩
    | none => throw ⟨pos, s!"the effect target table (entity type) {showType ty} is not in the schema"⟩

/-! ## Building the cedar-lean type environment

`Cedar.Validation.Schema` has no annotations, so the parsing is done by the construction above; here we copy the
attribute types and `appliesTo`. The type of an action's `context` is determined by the effect declaration from the
context nyxis passes to the decision (`Authz.judgementRequest`: for insert and update, the proposed values in
`context.values`; otherwise empty), and if the source schema writes a `context`, it must match. If the source `context`
declares the server-generated attributes `now: datetime` / `id: String`, those attributes are added to the type (nyxis
puts per-request values in `context.now` / `context.id` when judging that action). Entity parents: `entity T in [P]`
becomes the ancestor types in the type environment, and `@parents("column, …")` names the parent columns (of type `P` or
`Set<P>`; their values become the ancestors of the row's entity). Membership rows (second stage):
`@memberships("M: column -> column, …")` adds to the ancestors the parent-column values of those rows of table `M` whose
member-side column points at the row's entity (many-to-many membership represented by rows of another table).
Namespaces, common types and enums are not supported (the same scope as `PostgresShape`). -/

/-- Cedar extension types usable as columns. They may be qualified with `__cedar::`. -/
def extensionType : String → Option Cedar.Validation.ExtType
  | "decimal" => some .decimal
  | "datetime" => some .datetime
  | "duration" => some .duration
  | "ipaddr" => some .ipAddr
  | _ => none

/-- The entity types declared in the document (including tables and the non-table `Anonymous`). -/
def entityTypesOf (doc : Document) : List EntityType :=
  doc.flatMap fun ns => ns.decls.flatMap fun
    | .entity e => e.names.map fun n => (⟨n, ns.path⟩ : EntityType)
    | _ => []

/-- Resolves an unqualified entity type path. Namespaced types are not supported. -/
def resolveEntity (tys : List EntityType) : List String → Except String EntityType
  | [name] =>
    if tys.contains ⟨name, []⟩ then .ok ⟨name, []⟩
    else .error s!"entity type {name} does not exist"
  | p => .error s!"namespaced type {"::".intercalate p} is not supported"

/-- A scalar type written as a path: a built-in type, an extension type, or an entity type. Common types are not
    supported. -/
def scalarType (tys : List EntityType) : List String → Except String Cedar.Validation.CedarType
  | ["Bool"] => .ok (.bool .anyBool)
  | ["Long"] => .ok .int
  | ["String"] => .ok .string
  | ["__cedar", name] =>
    match extensionType name with
    | some x => .ok (.ext x)
    | none => .error s!"type __cedar::{name} does not exist"
  | [name] =>
    match extensionType name with
    | some x => .ok (.ext x)
    | none =>
      if tys.contains ⟨name, []⟩ then .ok (.entity ⟨name, []⟩)
      else .error s!"type {name} is neither an entity type nor a built-in type (common types are not supported)"
  | p => .error s!"namespaced type {"::".intercalate p} is not supported"

/-- Maps a source-schema type to a cedar-lean type. A `?` on a record attribute becomes `optional`. -/
def cedarType (tys : List EntityType) : Ty → Except String Cedar.Validation.CedarType
  | .path p => scalarType tys p
  | .set elem => do return .set (← cedarType tys elem)
  | .record attrs _ => do
    let fields ← attrs.attach.mapM fun ⟨(name, optional, ty), _⟩ => do
      let t ← cedarType tys ty
      return (name, if optional then Cedar.Validation.Qualified.optional t else .required t)
    if let some d := firstDuplicate (fields.map (·.1)) then
      throw s!"attribute {d} is duplicated"
    return .record (Cedar.Data.Map.make fields)
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    have := List.sizeOf_lt_of_mem ‹(name, optional, ty) ∈ attrs›
    simp only [Prod.mk.sizeOf_spec] at this
    omega

/-- Whether a type refers to any of the names `names` (unqualified paths). Used to check that destination (`@external`)
    types do not appear in attribute types. -/
def mentionsAny (names : List String) : Ty → Bool
  | .path [n] => names.contains n
  | .path _ => false
  | .set elem => mentionsAny names elem
  | .record attrs _ => attrs.attach.any fun ⟨(_, _, ty), _⟩ => mentionsAny names ty
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    have := List.sizeOf_lt_of_mem ‹(_, _, ty) ∈ attrs›
    simp only [Prod.mk.sizeOf_spec] at this
    omega

/-- The entity types declared in the document that are not destinations (`@external`): the types usable in attributes,
    parents, `appliesTo` and response types. -/
def entityTypesExceptDestinations (doc : Document) (ctx : Ctx) : List EntityType :=
  (entityTypesOf doc).filter fun t => !ctx.isDestination t

/-- Checks and builds a `call` effect declaration: the destination declaration, the destination's shape (`base` with a
    fixed path, or no `base` with `url: column`), the method and body columns, `context.values` (whether it takes
    proposed values; attributes named like a body column are rejected), the timing and the response type (`sync` needs a
    record type). Column types are checked by `checkExternalColumns`. -/
def callEffect (ctx : Ctx) (tys : List EntityType) (a : Action) (table : TableInfo) (spec : EffectSpec)
    (effPos : Pos) : Except CedarLex.Error Nyxis.Db.EffectKind := do
  let some c := spec.call | throw ⟨effPos, "internal error: missing call declaration"⟩
  let some (_, decl, _) := ctx.destinations.find? (·.1 == c.destination)
    | if ctx.tables.any (·.ty == ⟨c.destination, []⟩) then
        throw ⟨effPos, s!"call destination {c.destination} is a table and has no @external declaration (declare a destination as @external(\"…\") entity {c.destination};)"⟩
      else
        throw ⟨effPos, s!"call destination {c.destination} has no @external declaration (@external(\"base: https://…; auth: …\") entity {c.destination};)"⟩
  let method ← match c.method with
    | "GET" => pure CallMethod.get
    | "POST" => pure .post
    | "PUT" => pure .put
    | "PATCH" => pure .patch
    | "DELETE" => pure .delete
    | other => throw ⟨effPos, s!"unknown method {other}"⟩
  let target ← match c.path, c.urlColumn, decl.base with
    | some p, _, some _ => pure (CallTarget.path p)
    | some _, _, none =>
      throw ⟨effPos, s!"destination {c.destination} has no base, so write the destination with url: column (the column holding the target row's URL) instead of a fixed path"⟩
    | none, some col, none =>
      unless table.columns.contains col do
        throw ⟨effPos, s!"url: column {col} is not in table {showType table.ty} (columns: {", ".intercalate table.columns})"⟩
      pure (.column col)
    | none, some _, some _ =>
      throw ⟨effPos, s!"destination {c.destination} has a base, so url: column cannot be used (base and url: cannot be combined)"⟩
    | none, none, _ => throw ⟨effPos, "internal error: missing call destination shape"⟩
  unless method.hasBody || spec.columns.isEmpty do
    throw ⟨effPos, s!"{c.method} sends no body, so body columns cannot be listed ({showType table.ty}())"⟩
  if let some dup := firstDuplicate spec.columns then
    throw ⟨effPos, s!"column {dup} is duplicated in the call effect"⟩
  for col in spec.columns do
    unless table.columns.contains col do
      throw ⟨effPos, s!"column {col} is not in table {showType table.ty} (columns: {", ".intercalate table.columns})"⟩
  if let some col := c.urlColumn then
    if spec.columns.contains col then
      throw ⟨effPos, s!"url: column {col} cannot also be a body column"⟩
  let proposes ← match a.context with
    | some (.record attrs _) =>
      match attrs.find? (·.1 == "values") with
      | some (_, false, .record vattrs _) =>
        for (n, _, _) in vattrs do
          if spec.columns.contains n then
            throw ⟨a.pos, s!"attribute {n} of the call's context.values has the same name as a body column (it is ambiguous which value to send)"⟩
        pure true
      | some _ => throw ⟨a.pos, "the call's context.values must be a record type (required)"⟩
      | none => pure false
    | _ => pure false
  let mode ← match c.mode with
    | "async" =>
      if c.response.isSome then throw ⟨effPos, "async cannot have -> <response type>"⟩
      pure CallMode.async
    | _ =>
      let some ty := c.response | throw ⟨effPos, "sync requires a response type written as -> <record type>"⟩
      let cty ← (cedarType tys ty).mapError (⟨effPos, s!"call response type: {·}"⟩)
      let .record _ := cty | throw ⟨effPos, "the call response type must be a record type { name: type, name?: type }"⟩
      pure (.sync c.timeout cty)
  return .call c.destination method target spec.columns proposes mode

/-- Collects the actions and checks their effect declarations. -/
def collectActions (doc : Document) (ctx : Ctx) : Except CedarLex.Error (List Authz.ActionDecl) := do
  let tys := entityTypesExceptDestinations doc ctx
  let mut actions : List Authz.ActionDecl := []
  for ns in doc do
    for d in ns.decls do
      if let .action a := d then
        let label := ", ".intercalate (a.names.map (s!"\"{·}\""))
        let effects := a.annotations.filter (·.key == "effect")
        let spec ← match effects with
          | [] => throw ⟨a.pos, s!"action {label} has no effect declaration (@effect)"⟩
          | [one] => parseEffectText one.value one.pos
          | _ :: second :: _ => throw ⟨second.pos, s!"action {label} has more than one effect declaration (@effect) (one effect per action)"⟩
        let effPos := (effects.head?.map (·.pos)).getD a.pos
        let table ← resolveTable ctx ns.path spec.table effPos
        let kind ← match spec.kind with
          | "read" => pure Nyxis.Db.EffectKind.read
          | "list" => pure .list
          | "insert" => pure .insert
          | "delete" => pure .delete
          | "upload" | "download" =>
            -- Issuing signed attachment URLs can be declared only for a table that declares an attachment column.
            unless table.attachment.isSome do
              throw ⟨effPos, s!"the {spec.kind} effect target {showType table.ty} has no attachment column declaration @attachment(\"column\")"⟩
            pure (if spec.kind == "upload" then .upload else .download)
          | "mail" =>
            -- Mail sending. The recipient and content columns are table columns (their types are checked against the
            -- type environment by `checkExternalColumns`).
            let some target := spec.target
              | throw ⟨effPos, s!"a mail effect must name the recipient column (mail {showType table.ty}(column; column, …))"⟩
            unless table.columns.contains target do
              throw ⟨effPos, s!"column {target} is not in table {showType table.ty} (columns: {", ".intercalate table.columns})"⟩
            if spec.columns.isEmpty then
              throw ⟨effPos, s!"a mail effect must name at least one subject column (mail {showType table.ty}(recipientColumn; subjectColumn, bodyColumn…))"⟩
            if let some dup := firstDuplicate spec.columns then
              throw ⟨effPos, s!"column {dup} is duplicated in the mail effect"⟩
            if spec.columns.contains target then
              throw ⟨effPos, s!"the mail effect's recipient column {target} cannot also be a content column"⟩
            for c in spec.columns do
              unless table.columns.contains c do
                throw ⟨effPos, s!"column {c} is not in table {showType table.ty} (columns: {", ".intercalate table.columns})"⟩
            pure (.mail target spec.columns)
          | "call" => callEffect ctx tys a table spec effPos
          | _ =>
            if spec.columns.isEmpty then
              throw ⟨effPos, s!"an update effect must name at least one column to update (update {showType table.ty}(column, …))"⟩
            if let some dup := firstDuplicate spec.columns then
              throw ⟨effPos, s!"column {dup} is duplicated in the update effect"⟩
            for c in spec.columns do
              unless table.columns.contains c do
                throw ⟨effPos, s!"column {c} is not in table {showType table.ty} (columns: {", ".intercalate table.columns})"⟩
            pure (.update spec.columns)
        -- A destination (`@external`) cannot be written as a resource in `appliesTo` (it is named only inside the
        -- effect), and only a destination that declares receiving can be a principal (the principal of a verified
        -- notification).
        for t in (a.resources.getD []).map (resolveType ns.path) do
          if ctx.isDestination t then
            throw ⟨a.pos, s!"destination {showType t} (@external) cannot be a resource in the appliesTo of action {label} (name it only inside the effect's call)"⟩
        for t in (a.principals.getD []).map (resolveType ns.path) do
          if ctx.isDestination t && !ctx.isReceiver t then
            throw ⟨a.pos, s!"destination {showType t} (@external) declares no receive, so it cannot be a principal in the appliesTo of action {label} (declare receive: …; signature: …; event: … to accept its notifications)"⟩
        match a.resources with
        | none =>
          throw ⟨a.pos, s!"action {label} has no appliesTo resource (include the effect target {showType table.ty} in resource)"⟩
        | some rs =>
          let resolved := rs.map (resolveType ns.path)
          unless resolved.contains table.ty do
            throw ⟨a.pos, s!"the effect target {showType table.ty} is not in the appliesTo resource ({", ".intercalate (resolved.map showType)}) of action {label}"⟩
        for name in a.names do
          let uid : EntityUID := ⟨⟨"Action", ns.path⟩, name⟩
          if actions.any (·.action == uid) then
            throw ⟨a.pos, s!"action {showType uid.ty}::\"{name}\" is duplicated"⟩
          actions := actions ++ [⟨uid, ⟨kind, table.ty⟩⟩]
  return actions

/-- `@parents("column, …")` (parent columns): reads the column names from the annotation on the entity. `none` if
    absent. Rejects two or more annotations, empty names and duplicates. -/
def parentColumnsOf (e : Entity) : Except CedarLex.Error (Option (List String)) := do
  match e.annotations.filter (·.key == "parents") with
  | [] => return none
  | [a] =>
    let cols := ((splitText a.value ",")).map trimmed
    if cols.any (· == "") then
      throw ⟨a.pos, "@parents takes comma-separated names of the parent columns (there is an empty name)"⟩
    if let some d := firstDuplicate cols then
      throw ⟨a.pos, s!"column {d} is duplicated in @parents"⟩
    return some cols
  | _ :: second :: _ => throw ⟨second.pos, "more than one @parents (one per entity)"⟩

/-- `@memberships("M: column -> column, …; …")` (membership rows): reads, from the annotation on the entity, the
    membership table name, the member-side column and the parent columns (items are separated by `;`). Empty if absent.
    Rejects two or more annotations, malformed items, and empty or duplicated names. Column types are checked by
    `membershipsOf` against the type environment. -/
def membershipItemsOf (e : Entity) : Except CedarLex.Error (List (String × String × List String × Pos)) := do
  match e.annotations.filter (·.key == "memberships") with
  | [] => return []
  | [a] =>
    let form := "each @memberships item must be \"membershipTable: memberColumn -> parentColumn, …\" (items are separated by ;)"
    ((splitText a.value ";")).mapM fun item => do
      let [table, rest] := ((splitText item ":")).map trimmed | throw ⟨a.pos, form⟩
      let [member, parents] := ((splitText rest "->")).map trimmed | throw ⟨a.pos, form⟩
      let cols := ((splitText parents ",")).map trimmed
      if table == "" || member == "" || cols.any (· == "") then throw ⟨a.pos, s!"{form} (there is an empty name)"⟩
      if let some d := firstDuplicate cols then throw ⟨a.pos, s!"@memberships parent column {d} is duplicated"⟩
      return (table, member, cols, a.pos)
  | _ :: second :: _ => throw ⟨second.pos, "more than one @memberships (one per entity; separate multiple items with ;)"⟩

/-- Checks and builds the membership-row declarations against the type environment: the membership table is a table of
    the source schema (neither the reserved type Anonymous nor the entity itself), the member-side column's type is
    exactly this entity's type, and the parent columns' types are a declared parent type `P` or `Set<P>`. Duplicate
    items with the same table and the same member-side column are rejected. -/
def membershipsOf (tys : List EntityType) (ets : Cedar.Validation.EntitySchema) (ty : EntityType)
    (parents : List EntityType) (items : List (String × String × List String × Pos)) :
    Except CedarLex.Error (List Nyxis.Materials.Membership) := do
  let mut out : List Nyxis.Materials.Membership := []
  for (table, member, cols, pos) in items do
    let m ← (resolveEntity tys [table]).mapError (⟨pos, ·⟩)
    if isReserved m.path m.id then
      throw ⟨pos, s!"{reservedLabel m.id} cannot be a membership table"⟩
    if m == ty then throw ⟨pos, s!"entity {showType ty} cannot use itself as its membership table"⟩
    if out.any (fun o => o.table == m && o.member == member) then
      throw ⟨pos, s!"the @memberships item {table}: {member} is duplicated"⟩
    let some entry := ets.find? m | throw ⟨pos, s!"the type of membership table {table} does not exist"⟩
    let some q := entry.attrs.find? member
      | throw ⟨pos, s!"@memberships member-side column {member} is not in entity {table}"⟩
    unless q.getType == .entity ty do
      throw ⟨pos, s!"the type of @memberships member-side column {member} must be {showType ty} (this entity's type)"⟩
    for c in cols do
      let some qc := entry.attrs.find? c
        | throw ⟨pos, s!"@memberships parent column {c} is not in entity {table}"⟩
      let ok := match qc.getType with
        | .entity p => parents.contains p
        | .set (.entity p) => parents.contains p
        | _ => false
      unless ok do
        throw ⟨pos, s!"the type of @memberships parent column {c} must be a declared parent type or a set of it (Set<ParentType>)"⟩
    out := out ++ [⟨m, member, cols⟩]
  return out

/-- The entry for an entity type, and its parent columns. The shape is a record, the parents are ancestor types, tags
    are optional. Enums are not supported. An entity that declares parents (`in [P, …]`) must carry
    `@parents("column, …")` naming its parent columns, or declare membership rows with `@memberships` (`hasMemberships`;
    both are allowed). The type of each `@parents` column must be a parent type `P` or `Set<P>` (the column's values
    become the ancestors of the row's entity: `Nyxis.Materials.rowAncestors`). The reserved type `Anonymous` cannot be a
    parent. A parent type that is the entity itself, or a parent type that itself has parents (multi-level parents;
    `withParents` is the names of the entities that declare parents), is also rejected: the ancestors of nyxis's row
    entities are only the direct parents, while Cedar's `in` assumes the set of ancestors is transitively closed, so
    allowing multiple levels would shift the meaning of `in` (especially in forbid) in the approved source. -/
def entityEntry (tys : List EntityType) (withParents : List String) (hasMemberships : Bool) (e : Entity) :
    Except CedarLex.Error (Cedar.Validation.EntitySchemaEntry × List String) := do
  let wrap {α} (r : Except String α) : Except CedarLex.Error α := r.mapError (⟨e.pos, ·⟩)
  if e.enum.isSome then throw ⟨e.pos, "enum entity types are not supported"⟩
  let attrs : Cedar.Validation.RecordType ← match e.shape with
    | none => pure Cedar.Data.Map.empty
    | some ty =>
      match ← wrap (cedarType tys ty) with
      | .record rty => pure rty
      | _ => throw ⟨e.pos, "an entity shape must be a record"⟩
  let tags ← match e.tags with
    | none => pure none
    | some ty => some <$> wrap (cedarType tys ty)
  let parents ← wrap (e.parents.mapM (resolveEntity tys))
  let label := ", ".intercalate e.names
  for p in parents do
    if isReserved p.path p.id then
      throw ⟨e.pos, s!"{reservedLabel p.id} cannot be a parent"⟩
    if e.names.contains p.id then
      throw ⟨e.pos, s!"entity {label} cannot have itself as a parent"⟩
    if withParents.contains p.id then
      throw ⟨e.pos, s!"parent {p.id} itself has parents (multi-level parents are not supported: the ancestors of a row's entity are only its direct parents, which would shift the meaning of Cedar's in)"⟩
  if hasMemberships && parents.isEmpty then
    throw ⟨e.pos, s!"@memberships on entity {label} may be attached only to an entity that declares parents (in [ParentType])"⟩
  let cols ← match ← parentColumnsOf e, parents with
    | none, [] => pure []
    | none, _ :: _ =>
      if hasMemberships then pure [] else
      throw ⟨e.pos, s!"entity {label} declares parents (in) but has neither a parent-column declaration @parents(\"column, …\") nor a membership-row declaration @memberships(\"…\")"⟩
    | some _, [] =>
      throw ⟨e.pos, s!"@parents on entity {label} may be attached only to an entity that declares parents (in [ParentType])"⟩
    | some cols, _ :: _ =>
      for c in cols do
        let some q := attrs.find? c
          | throw ⟨e.pos, s!"@parents column {c} is not in entity {label}"⟩
        let ok := match q.getType with
          | .entity p => parents.contains p
          | .set (.entity p) => parents.contains p
          | _ => false
        unless ok do
          throw ⟨e.pos, s!"the type of @parents column {c} must be a declared parent type or a set of it (Set<ParentType>)"⟩
      pure cols
  return (.standard { ancestors := Cedar.Data.Set.make parents, attrs, tags }, cols)

/-- The decision context type `{ values: … }`. -/
def valuesContext (values : Cedar.Validation.RecordType) : Cedar.Validation.RecordType :=
  Cedar.Data.Map.make [("values", .required (.record values))]

/-- Determines, from the effect declaration, the type of the context nyxis passes to decision
    (`Authz.judgementRequest`). Empty for read, list and delete. For insert, `context.values` is the whole row of the
    target table; for update, it is the declared columns (each optional). -/
def effectContext (ets : Cedar.Validation.EntitySchema) (effect : Nyxis.Db.Effect) :
    Except String Cedar.Validation.RecordType := do
  let some entry := ets.find? effect.table
    | throw s!"the type of effect target {showType effect.table} does not exist"
  let attrs := entry.attrs
  match effect.kind with
  | .read | .list | .delete | .upload | .download | .mail _ _ | .call .. => return Cedar.Data.Map.empty
  | .insert => return valuesContext attrs
  | .update cols =>
    let fields ← cols.mapM fun c => do
      let some q := attrs.find? c | throw s!"column {c} is not in {showType effect.table}"
      return (c, Cedar.Validation.Qualified.optional q.getType)
    return valuesContext (Cedar.Data.Map.make fields)

/-- Context attributes with server-generated values: `now` (the current time when processing of the request started,
    `datetime`) and `id` (a unique ID freshly created for this request, `String`). nyxis puts them in the decision
    context only when they are declared under these names in the `context` of the source schema's action
    (`Authz.contextAttrs`). If declared, their types must be exactly these. -/
def generatedAttrs : List (Attr × Cedar.Validation.CedarType) :=
  [("now", .ext .datetime), ("id", .string)]

/-- Determines the type of the context nyxis passes to decision from the `context` written in the source schema: it must
    equal the part determined from the effect (`effectContext`) plus the server-generated attributes declared in the
    source. For a `call` effect (`callValues`), if the source declares `values` as a record type (required), it is added
    as the type of the proposed values (nyxis puts the proposed values in `context.values` and in the body of that
    call). -/
def declaredContext (name : String) (pos : Pos) (base : Cedar.Validation.RecordType)
    (declared : Cedar.Validation.CedarType) (callValues : Bool := false) :
    Except CedarLex.Error Cedar.Validation.RecordType := do
  let .record rty := declared | throw ⟨pos, s!"the context of action {name} must be a record"⟩
  let mut fields := base.toList
  if callValues then
    if let some q := rty.find? "values" then
      match q with
      | .required (.record _) => fields := fields ++ [("values", q)]
      | _ => throw ⟨pos, s!"the context.values of action {name} must be a record type (required)"⟩
  for (attr, ty) in generatedAttrs do
    if let some q := rty.find? attr then
      unless q == .required ty do
        throw ⟨pos, s!"the context.{attr} of action {name} must have the type of nyxis's server-generated value"⟩
      fields := fields ++ [(attr, .required ty)]
  let expected := Cedar.Data.Map.make fields
  unless rty == expected do
    throw ⟨pos, s!"the context of action {name} must match the context type nyxis determines from the effect (plus the server-generated values now / id)"⟩
  return expected

/-- The entry for an action: the principal and resource types of `appliesTo`, the parents (action groups), and the
    context type. If the source schema writes a `context`, it must match the context type determined from the effect
    (plus the declared server-generated values `now` / `id`). -/
def actionEntry (tys : List EntityType) (ets : Cedar.Validation.EntitySchema)
    (actions : List Authz.ActionDecl) (a : Action) (name : String) (receivers : List EntityType := []) :
    Except CedarLex.Error Cedar.Validation.ActionSchemaEntry := do
  let wrap {α} (r : Except String α) : Except CedarLex.Error α := r.mapError (⟨a.pos, ·⟩)
  let uid : EntityUID := ⟨⟨"Action", []⟩, name⟩
  let some decl := actions.find? (·.action == uid) | throw ⟨a.pos, s!"action {name} has no effect declaration"⟩
  let base ← wrap (effectContext ets decl.effect)
  let callValues := match decl.effect.kind with
    | .call .. => true
    | _ => false
  let context ← match a.context with
    | none => pure base
    | some declared => declaredContext name a.pos base (← wrap (cedarType tys declared)) callValues
  -- Destinations that declare receiving can be principals (checked in `collectActions`); they are never resources.
  let principals ← wrap ((a.principals.getD []).mapM (resolveEntity (tys ++ receivers)))
  let resources ← wrap ((a.resources.getD []).mapM (resolveEntity tys))
  let parents ← a.parents.mapM fun (path, n) =>
    if path.isEmpty || path == ["Action"] then pure (⟨⟨"Action", []⟩, n⟩ : EntityUID)
    else throw ⟨a.pos, s!"namespaced action {"::".intercalate path}::\"{n}\" is not supported"⟩
  return { appliesToPrincipal := Cedar.Data.Set.make principals, appliesToResource := Cedar.Data.Set.make resources,
           ancestors := Cedar.Data.Set.make parents, context }

/-- Widens each action's ancestors from its direct parents (the `ancestors` of `actionEntry`) to their transitive
    closure. Cedar's schema also closes the hierarchy (`compute_tc`) and rejects undeclared parents and cycles.
    cedar-lean's well-formedness of the type environment likewise requires the ancestors to be declared actions,
    transitive and acyclic (in a type environment that fails it, the per-decision premises do not hold and
    `Authz.permits` denies every request). Duplicate declarations of the same action are rejected earlier by
    `collectActions`. -/
def closeActionHierarchy (acts : List (EntityUID × Cedar.Validation.ActionSchemaEntry × Pos)) :
    Except CedarLex.Error (List (EntityUID × Cedar.Validation.ActionSchemaEntry)) := do
  let parentsOf (uid : EntityUID) : List EntityUID :=
    ((acts.find? (·.1 == uid)).map (·.2.1.ancestors.toList)).getD []
  for (uid, entry, pos) in acts do
    for p in entry.ancestors.toList do
      unless acts.any (·.1 == p) do
        throw ⟨pos, s!"the parent {p.eid} of action {uid.eid} is not a declared action"⟩
  acts.mapM fun (uid, entry, pos) => do
    -- Breadth-first from the parents. Widening as many times as there are actions collects every reachable action.
    let mut seen : List EntityUID := []
    let mut frontier := entry.ancestors.toList
    for _ in [0:acts.length] do
      let fresh := frontier.eraseDups.filter (!seen.contains ·)
      if fresh.isEmpty then break
      seen := seen ++ fresh
      frontier := fresh.flatMap parentsOf
    if seen.contains uid then
      throw ⟨pos, s!"the action hierarchy is cyclic at action {uid.eid}"⟩
    return (uid, { entry with ancestors := Cedar.Data.Set.make seen })

/-- Builds the cedar-lean type environment, the parent columns and the membership rows from the parsed source schema and
    the action declarations built from it. Destinations (`@external`) are not put in the type environment, and are
    rejected if they appear in attribute types, parents or tags. -/
def typeSchema (doc : Document) (ctx : Ctx) (actions : List Authz.ActionDecl) :
    Except CedarLex.Error
      (Cedar.Validation.Schema × Nyxis.Materials.ParentColumns × Nyxis.Materials.MembershipColumns) := do
  let tys := entityTypesExceptDestinations doc ctx
  let destNames := ctx.destinations.map (·.1)
  let withParents : List String := doc.flatMap fun ns => ns.decls.flatMap fun
    | .entity e => if e.parents.isEmpty then [] else e.names
    | _ => []
  let mut ets : List (EntityType × Cedar.Validation.EntitySchemaEntry) := []
  let mut parents : Nyxis.Materials.ParentColumns := []
  let mut pending : List (EntityType × List (String × String × List String × Pos)) := []
  for ns in doc do
    unless ns.path.isEmpty do
      throw ⟨default, s!"namespace {"::".intercalate ns.path} is not supported (cannot build the type environment)"⟩
    for d in ns.decls do
      match d with
      | .typeAlias t => throw ⟨t.pos, s!"common type {t.name} is not supported (cannot build the type environment)"⟩
      | .entity e =>
        if e.annotations.any (·.key == "external") then
          -- A destination that declares receiving is the principal type of its verified notifications: an entity type
          -- with no attributes, parents or tags (like `Service`). Other destinations are not in the type environment.
          for n in e.names do
            if ctx.isReceiver ⟨n, []⟩ then
              ets := ets ++ [(⟨n, []⟩, .standard { ancestors := Cedar.Data.Set.empty, attrs := Cedar.Data.Map.empty, tags := none })]
          continue
        let label := ", ".intercalate e.names
        for p in e.parents do
          if let [n] := p then
            if destNames.contains n then
              throw ⟨e.pos, s!"destination {n} (@external) cannot be a parent of entity {label}"⟩
        if (e.shape.map (mentionsAny destNames)).getD false || (e.tags.map (mentionsAny destNames)).getD false then
          throw ⟨e.pos, s!"a destination (@external) type cannot be used in the attribute or tags types of entity {label}"⟩
        let items ← membershipItemsOf e
        let (entry, cols) ← entityEntry tys withParents (!items.isEmpty) e
        for n in e.names do
          ets := ets ++ [(⟨n, []⟩, entry)]
          unless cols.isEmpty do
            parents := parents ++ [(⟨n, []⟩, cols)]
          unless items.isEmpty do
            pending := pending ++ [(⟨n, []⟩, items)]
      | .action _ => pure ()
  let etsMap : Cedar.Validation.EntitySchema := Cedar.Data.Map.make ets
  let mut memberships : Nyxis.Materials.MembershipColumns := []
  for (ty, items) in pending do
    let some entry := etsMap.find? ty | throw ⟨default, s!"the type of entity {showType ty} does not exist"⟩
    memberships := memberships ++ [(ty, ← membershipsOf tys etsMap ty entry.ancestors.toList items)]
  let mut acts : List (EntityUID × Cedar.Validation.ActionSchemaEntry × Pos) := []
  for ns in doc do
    for d in ns.decls do
      if let .action a := d then
        for n in a.names do
          let entry ← actionEntry tys etsMap actions a n ctx.receiverTypes
          acts := acts ++ [(⟨⟨"Action", []⟩, n⟩, entry, a.pos)]
  return (⟨etsMap, Cedar.Data.Map.make (← closeActionHierarchy acts)⟩, parents, memberships)

/-! ## Uniqueness and referential-integrity declarations

On a table (entity), the annotation `@unique("column, …; column, …")` declares uniqueness of column groups (groups
separated by `;`, columns separated by `,`), and `@references("column restrict, column cascade action, …")` declares
referential integrity of entity-reference columns (the referenced table is the column's type. On delete, `restrict` =
conflict if a referencing row exists; `cascade action` = referencing rows are also judged with that action (a declared
action with this table's delete effect) and deleted). Rejected: the annotations on an entity that is not a table,
missing columns, empty or duplicated names, references from columns that are not entity references (including sets),
references to types that are not tables, `cascade` with a missing action or an action that is not this table's delete
effect, and `cascade` cycles (including self-cycles).
-/

/-- The `@unique` groups (a list of column names, and the position). -/
def uniqueGroupsOf (e : Entity) : Except CedarLex.Error (List (List String × Pos)) := do
  match e.annotations.filter (·.key == "unique") with
  | [] => return []
  | [a] =>
    let groups := ((splitText a.value ";")).map fun g => ((splitText g ",")).map trimmed
    for g in groups do
      if g.any (· == "") then
        throw ⟨a.pos, "@unique takes groups of unique columns, comma-separated (groups separated by ;) (there is an empty name)"⟩
      if let some d := firstDuplicate g then
        throw ⟨a.pos, s!"column {d} is duplicated in a @unique group"⟩
    return groups.map (·, a.pos)
  | _ :: second :: _ =>
    throw ⟨second.pos, "more than one @unique (one per entity; separate multiple groups with ;)"⟩

/-- The `@references` items (column, the `cascade` action name (none for `restrict`), position). -/
def referenceItemsOf (e : Entity) : Except CedarLex.Error (List (String × Option String × Pos)) := do
  match e.annotations.filter (·.key == "references") with
  | [] => return []
  | [a] =>
    (((splitText a.value ",")).map fun s => wordsBy (fun c => c == ' ' || c == '\t') s).mapM fun words =>
      match words with
      | [c, "restrict"] => pure (c, none, a.pos)
      | [c, "cascade", act] => pure (c, some act, a.pos)
      | _ => throw ⟨a.pos, "each @references item must be \"column restrict\" or \"column cascade actionName\" (items are comma-separated)"⟩
  | _ :: second :: _ => throw ⟨second.pos, "more than one @references (one per entity)"⟩

/-- Whether deleting a row of table `start` reaches, following the `cascade` declarations, the deletion of a row of
    table `goal`. -/
def cascadeReaches (edges : List Nyxis.Db.Reference) (start goal : EntityType) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    (edges.filter (·.target == start)).any fun e => e.table == goal || cascadeReaches edges e.table goal fuel

/-- Builds and checks the constraints from the annotations. -/
def collectConstraints (doc : Document) (ctx : Ctx) (actions : List Authz.ActionDecl)
    (ets : Cedar.Validation.EntitySchema) : Except CedarLex.Error Nyxis.Db.Constraints := do
  let mut uniques : List Nyxis.Db.Unique := []
  let mut references : List Nyxis.Db.Reference := []
  for ns in doc do
    for d in ns.decls do
      if let .entity e := d then
        let label := ", ".intercalate e.names
        let groups ← uniqueGroupsOf e
        let items ← referenceItemsOf e
        for name in e.names do
          let ty : EntityType := ⟨name, ns.path⟩
          match ctx.tables.find? (·.ty == ty) with
          | none =>
            unless groups.isEmpty && items.isEmpty do
              throw ⟨e.pos, s!"entity {label} is not a table, so it cannot carry @unique / @references"⟩
          | some table =>
            for (cols, pos) in groups do
              for c in cols do
                unless table.columns.contains c do
                  throw ⟨pos, s!"@unique column {c} is not in entity {label}"⟩
              uniques := uniques ++ [⟨ty, cols⟩]
            let some entry := ets.find? ty | throw ⟨e.pos, s!"the type of entity {label} does not exist"⟩
            for (c, cascade, pos) in items do
              if references.any (fun r => r.table == ty && r.column == c) then
                throw ⟨pos, s!"column {c} is duplicated in @references"⟩
              let some q := entry.attrs.find? c
                | throw ⟨pos, s!"@references column {c} is not in entity {label}"⟩
              let target ← match q.getType with
                | .entity p =>
                  if ctx.tables.any (·.ty == p) then pure p
                  else throw ⟨pos, s!"the type {showType p} of @references column {c} is not a table"⟩
                | _ => throw ⟨pos, s!"the type of @references column {c} must be an entity reference (a table type) (sets and other types are not supported)"⟩
              let onDelete ← match cascade with
                | none => pure Nyxis.Db.OnDelete.restrict
                | some act =>
                  let uid : EntityUID := ⟨⟨"Action", []⟩, act⟩
                  match actions.find? (·.action == uid) with
                  | none => throw ⟨pos, s!"the @references cascade action {act} does not exist"⟩
                  | some decl =>
                    unless decl.effect == ⟨.delete, ty⟩ do
                      throw ⟨pos, s!"the effect of the @references cascade action {act} must be delete {showType ty} (deletion from this table)"⟩
                    pure (.cascade uid)
              references := references ++ [⟨ty, c, target, onDelete⟩]
  let cascades := references.filter fun r => match r.onDelete with | .cascade _ => true | .restrict => false
  for r in cascades do
    if cascadeReaches cascades r.table r.target (cascades.length + 1) then
      throw ⟨default, s!"the @references cascades form a cycle (deleting {showType r.target} returns to {showType r.target} via {showType r.table})"⟩
  return { uniques, references }

/-! ## Attachment columns

The table annotation `@attachment("column")` names the String column that stores the name of the attached object (a
unique ID issued by nyxis). The `download` effect determines the object's path from the current value of this column.
Rejected: a missing column (`collectEntities`) and a column whose type is not String. -/

/-- Checks and builds the attachment-column declarations against the type environment: the column type must be String.
    -/
def collectAttachments (ctx : Ctx) (ets : Cedar.Validation.EntitySchema) :
    Except CedarLex.Error (List (Table × Column)) := do
  let mut out : List (Table × Column) := []
  for t in ctx.tables do
    if let some col := t.attachment then
      let some entry := ets.find? t.ty | throw ⟨t.pos, s!"the type of entity {showType t.ty} does not exist"⟩
      let some q := entry.attrs.find? col
        | throw ⟨t.pos, s!"@attachment column {col} is not in entity {showType t.ty}"⟩
      unless q == .required .string do
        throw ⟨t.pos, s!"the type of @attachment column {col} must be String (required)"⟩
      out := out ++ [(t.ty, col)]
  return out

/-! ## Mail and external API call columns

The recipient, subject and body columns of `mail T(recipientColumn; subjectColumn, bodyColumn…)` and the URL column of
`call … url: column …` must be String (required) (the recipient is an email address, the destination an HTTPS URL, and
the subject and body are sent as-is). The body columns of `call` may have any type (mapped to JSON). -/

/-- Checks the column types of external-effect declarations against the type environment. -/
def checkExternalColumns (actions : List Authz.ActionDecl) (ets : Cedar.Validation.EntitySchema) :
    Except CedarLex.Error Unit := do
  for decl in actions do
    let requireString (what : String) (cols : List Column) : Except CedarLex.Error Unit := do
      let some entry := ets.find? decl.effect.table
        | throw ⟨default, s!"the type of effect target {showType decl.effect.table} does not exist"⟩
      for c in cols do
        let some q := entry.attrs.find? c
          | throw ⟨default, s!"{what} column {c} is not in entity {showType decl.effect.table}"⟩
        unless q == .required .string do
          throw ⟨default, s!"the type of {what} column {c} of action {decl.action.eid} must be String (required)"⟩
    match decl.effect.kind with
    | .mail recipient content => requireString "mail effect recipient/subject/body" (recipient :: content)
    | .call _ _ (.column url) _ _ _ => requireString "call effect url:" [url]
    | _ => pure ()

/-- Builds and checks `Authz.Schema` from the syntax tree: tables and columns, actions with effects, the cedar-lean type
    environment from the same document, parent columns and membership rows, uniqueness and referential-integrity
    declarations, attachment columns, the column types of mail and external API calls, and named destinations. -/
def elaborate (doc : Document) : Except CedarLex.Error Authz.Schema := do
  checkDefaultPlacement doc
  let ctx ← collectCommons doc
  let ctx ← collectEntities doc ctx
  let actions ← collectActions doc ctx
  let (types, parents, memberships) ← typeSchema doc ctx actions
  let constraints ← collectConstraints doc ctx actions types.ets
  let attachments ← collectAttachments ctx types.ets
  checkExternalColumns actions types.ets
  return { tables := ctx.tables.map (fun t => (t.ty, t.columns)), actions, types, parents, memberships, constraints,
           attachments, destinations := ctx.destinations.map fun (name, decl, _) => (name, decl) }

/-- Builds `Authz.Schema` from a Cedar schema document (human-readable format). On failure, a positioned error. -/
def parse (s : String) : Except CedarLex.Error Authz.Schema := do
  elaborate (← parseDocumentString s)

/-- The declared defaults (`@default`) of the tables of a Cedar schema document: (table, column, value). Used only by
    migration; the document is checked as by `parse`. -/
def defaults (s : String) : Except CedarLex.Error (List (Table × Column × Value)) := do
  let doc ← parseDocumentString s
  let _ ← elaborate doc
  let ctx ← collectEntities doc (← collectCommons doc)
  return ctx.tables.flatMap fun t => t.defaults.map fun (c, v) => (t.ty, c, v)

/-! ## The receiving paths of a parsed schema

`collectEntities` refuses a destination whose receiving path equals the receiving path of a destination collected before
it. The theorems below state the consequence for every schema the parser returns: no two destinations declare the same
receiving path. This is the premise of `Nyxis.Internal.Receive.Config.load_routeOf`. They say nothing else about the
parser (not that the returned value means what the Cedar text means). -/

/-- No two receiving declarations among the collected destinations have the same path. -/
def Ctx.ReceivePathsDistinct (ctx : Ctx) : Prop :=
  (ctx.destinations.filterMap (·.2.1.receive)).Pairwise (fun a b => a.path ≠ b.path)

private theorem forIn_ok_invariant {ε α β : Type} (P : β → Prop) (f : α → β → Except ε (ForInStep β))
    (hf : ∀ a b s r, P b → f a b = .ok s → (s = ForInStep.yield r ∨ s = ForInStep.done r) → P r) :
    ∀ (l : List α) (b r : β), P b → forIn l b f = .ok r → P r := by
  intro l
  induction l with
  | nil => intro b r hb h; cases h; exact hb
  | cons a rest ih =>
    intro b r hb h
    rw [List.forIn_cons] at h
    cases hs : f a b with
    | error e => rw [hs] at h; cases h
    | ok s =>
      rw [hs] at h
      cases s with
      | done b' => cases h; exact hf a b _ _ hb hs (.inr rfl)
      | yield b' => exact ih b' r (hf a b _ b' hb hs (.inl rfl)) h

private theorem forIn_ok_all {ε α β : Type} (Q : α → Prop) (f : α → β → Except ε (ForInStep β))
    (hf : ∀ a b s, f a b = .ok s → Q a ∧ ∃ b', s = .yield b') :
    ∀ (l : List α) (b r : β), forIn l b f = .ok r → ∀ a ∈ l, Q a := by
  intro l
  induction l with
  | nil => intro b r _ a ha; cases ha
  | cons x rest ih =>
    intro b r h a ha
    rw [List.forIn_cons] at h
    cases hs : f x b with
    | error e => rw [hs] at h; cases h
    | ok s =>
      rw [hs] at h
      obtain ⟨hq, b', rfl⟩ := hf x b s hs
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hq
      · exact ih b' r h a ha

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem pure_step {ε β : Type} {c r : β} {s : ForInStep β}
    (h : (pure (ForInStep.yield c) : Except ε (ForInStep β)) = .ok s)
    (hs : s = ForInStep.yield r ∨ s = ForInStep.done r) : r = c := by
  cases h; rcases hs with h | h <;> cases h; rfl

private theorem distinct_append (c : Ctx) (name : String) (decl : Db.Destination) (pos : CedarLex.Pos)
    (nonTables : List (Cedar.Spec.EntityType × String)) (hc : c.ReceivePathsDistinct)
    (h : ∀ r, decl.receive = some r → ∀ x ∈ c.destinations, ∀ r', x.2.1.receive = some r' → r'.path ≠ r.path) :
    Ctx.ReceivePathsDistinct { tables := c.tables, nonTables := nonTables, commons := c.commons,
                               destinations := c.destinations ++ [(name, decl, pos)] } := by
  unfold Ctx.ReceivePathsDistinct
  simp only [List.filterMap_append]
  rw [List.pairwise_append]
  refine ⟨hc, ?_, ?_⟩
  · cases hd : decl.receive <;> simp [hd]
  · intro a ha b hb
    obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.mp ha
    cases hd : decl.receive with
    | none => simp [hd] at hb
    | some r =>
      simp [hd] at hb
      rw [hb]
      exact h r hd x hx a hxa

/-- `collectEntities` keeps the receiving paths apart: if it returns a context from one in which no two receiving
    declarations have the same path, no two have the same path in the returned context. This is the comparison in its
    loop over the entity declarations (a new destination that declares receiving is added only after its path was
    compared with the path of every destination collected so far). -/
theorem collectEntities_receivePaths (doc : Document) (ctx ctx' : Ctx)
    (h : collectEntities doc ctx = .ok ctx') (hp : ctx.ReceivePathsDistinct) : ctx'.ReceivePathsDistinct := by
  unfold collectEntities at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  refine forIn_ok_invariant Ctx.ReceivePathsDistinct _ ?_ doc ctx _ hp hr
  intro ns c s r hc hs hsr
  try dsimp only at hs
  obtain ⟨c', hc', hs⟩ := bind_ok hs
  obtain rfl := pure_step hs hsr
  clear hs hsr
  refine forIn_ok_invariant Ctx.ReceivePathsDistinct _ ?_ ns.decls c _ hc hc'
  intro d c s r hc hs hsr
  try dsimp only at hs
  split at hs
  · split at hs
    · obtain ⟨_, ht, _⟩ := bind_ok hs
      cases ht
    · obtain ⟨attachment, _, hs⟩ := bind_ok hs
      split at hs
      all_goals obtain ⟨external, hext, hs⟩ := bind_ok hs
      case h_3 => cases hext
      all_goals
        obtain ⟨c', hc', hs⟩ := bind_ok hs
        obtain rfl := pure_step hs hsr
        clear hs hsr
        refine forIn_ok_invariant Ctx.ReceivePathsDistinct _ ?_ _ c _ hc hc'
        intro name c s r hc hs hsr
        simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
        repeat' split at hs
        all_goals try (cases hs; done)
        all_goals
          cases hs
          obtain rfl : r = _ := by rcases hsr with h | h <;> cases h; rfl
          first
            | exact hc
            | (rename_i _ r0 hrecv _ _ hloop
               refine distinct_append c _ _ _ _ hc ?_
               intro r1 hr1
               rw [hrecv] at hr1
               cases hr1
               refine forIn_ok_all (fun x => ∀ r', x.2.1.receive = some r' → r'.path ≠ r0.path) _ ?_ _ _ _ hloop
               intro x b s hx
               obtain ⟨other, d, p⟩ := x
               repeat' split at hx
               all_goals try (cases hx; done)
               all_goals
                 cases hx
                 refine ⟨?_, _, rfl⟩
                 intro r' hr'
                 first
                   | (rename_i _ r2 heq hne _
                      rw [heq] at hr'
                      cases hr'
                      simpa using hne)
                   | (rename_i _ hnone
                      exact (hnone r' hr').elim))
            | (rename_i _ hnone
               refine distinct_append c _ _ _ _ hc ?_
               intro r1 hr1
               exact (hnone r1 hr1).elim)
  · obtain rfl := pure_step hs hsr
    exact hc

private theorem collectCommons_destinations (doc : Document) (ctx : Ctx) (h : collectCommons doc = .ok ctx) :
    ctx.destinations = [] := by
  unfold collectCommons at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  refine forIn_ok_invariant (fun c : Ctx => c.destinations = []) _ ?_ doc _ _ rfl hr
  intro ns c s r hc hs hsr
  obtain ⟨c', hc', hs⟩ := bind_ok hs
  obtain rfl := pure_step hs hsr
  clear hs hsr
  refine forIn_ok_invariant (fun c : Ctx => c.destinations = []) _ ?_ ns.decls c _ hc hc'
  intro d c s r hc hs hsr
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
  repeat' split at hs
  all_goals try (cases hs; done)
  all_goals
    cases hs
    obtain rfl : r = _ := by rcases hsr with h | h <;> cases h; rfl
    exact hc

/-- The receiving paths of a schema that elaborates: no two destinations of the returned schema declare the same
    receiving path. -/
theorem elaborate_receivePaths (doc : Document) (schema : Authz.Schema) (h : elaborate doc = .ok schema) :
    (schema.destinations.filterMap (·.2.receive)).Pairwise (fun a b => a.path ≠ b.path) := by
  unfold elaborate at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨c0, h0, h⟩ := bind_ok h
  obtain ⟨c1, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  have hd : c1.ReceivePathsDistinct := by
    refine collectEntities_receivePaths doc c0 c1 h1 ?_
    unfold Ctx.ReceivePathsDistinct
    rw [collectCommons_destinations doc c0 h0]
    exact List.Pairwise.nil
  unfold Ctx.ReceivePathsDistinct at hd
  have he : (c1.destinations.map fun x => (x.1, x.2.1)).filterMap (·.2.receive) =
      c1.destinations.filterMap (·.2.1.receive) := by
    rw [List.filterMap_map]; rfl
  exact he ▸ hd

/-- The receiving paths of a schema that parses: no two destinations of the schema `parse` returns declare the same
    receiving path. -/
theorem parse_receivePaths (s : String) (schema : Authz.Schema) (h : parse s = .ok schema) :
    (schema.destinations.filterMap (·.2.receive)).Pairwise (fun a b => a.path ≠ b.path) := by
  unfold parse at h
  obtain ⟨doc, _, h⟩ := bind_ok h
  exact elaborate_receivePaths doc schema h

/-! ## The form of the receiving paths of a parsed schema

By its definition `parseExternal` stores a receiving path only after `validReceivePath` accepted it. The theorems below
state the consequence for every schema the parser returns: every declared receiving path passes `validReceivePath`, so none is
the health path `/health` or the readiness path `/health/ready` (`validReceivePath_ne_health`).
`Nyxis.Internal.Receive.Config.load_health_of_parse` uses them. They say nothing else about the parser. -/

/-- Every receiving declaration among the collected destinations has a path that `validReceivePath` accepts. -/
def Ctx.ReceivePathsValid (ctx : Ctx) : Prop :=
  ∀ x ∈ ctx.destinations, ∀ r, x.2.1.receive = some r → validReceivePath r.path = true

/-- A path that `validReceivePath` accepts is neither the health path nor the readiness path (two of the comparisons
    at the start of its definition). -/
theorem validReceivePath_ne_health (p : String) (h : validReceivePath p = true) :
    p ≠ "/health" ∧ p ≠ "/health/ready" := by
  unfold validReceivePath at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

/-- If the actual `parseExternal` returns a destination that declares receiving, `validReceivePath` accepted the
    declared path. -/
theorem parseExternal_receive (value : String) (pos : Pos) (d : Destination)
    (h : parseExternal value pos = .ok d) : ∀ r, d.receive = some r → validReceivePath r.path = true := by
  unfold parseExternal at h
  simp only [] at h
  obtain ⟨st, hst, h⟩ := bind_ok h
  have hinv := forIn_ok_invariant (fun st => ∀ p, st.2.2.2.2.1 = some p → validReceivePath p = true) _ ?step _ _ st
    ?init hst
  case init => intro p hp; cases hp
  case step =>
    intro item b s r hb hs hsr
    simp only [bind, Except.bind, pure, Except.pure] at hs
    repeat' split at hs
    all_goals try (cases hs; done)
    all_goals
      cases hs
      obtain rfl : r = _ := by rcases hsr with h | h <;> cases h; rfl
      first
        | exact hb
        | (intro p hp; cases hp; assumption)
  clear hst
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (cases h; done)
  all_goals
    cases h
    intro r hr
    first
      | (cases hr; done)
      | (cases hr; exact hinv _ (by assumption))

private theorem external_valid (x : Except CedarLex.Error Destination) (external : Option Destination)
    (hx : ∀ d, x = .ok d → ∀ r, d.receive = some r → validReceivePath r.path = true)
    (h : (some <$> x) = .ok external) :
    ∀ decl, external = some decl → ∀ r, decl.receive = some r → validReceivePath r.path = true := by
  intro decl hd
  cases x with
  | error e => cases h
  | ok d => cases h; cases hd; exact hx _ rfl

/-- `collectEntities` adds only receiving paths that `validReceivePath` accepts: if it returns a context from one in
    which every receiving path is accepted, every receiving path of the returned context is accepted. By the
    definition of `collectEntities` (not by this statement) a destination is added only with the declaration
    `parseExternal` returned for its `@external` annotation; the proof applies `parseExternal_receive` to it. -/
theorem collectEntities_receiveValid (doc : Document) (ctx ctx' : Ctx)
    (h : collectEntities doc ctx = .ok ctx') (hp : ctx.ReceivePathsValid) : ctx'.ReceivePathsValid := by
  unfold collectEntities at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  refine forIn_ok_invariant Ctx.ReceivePathsValid _ ?_ doc ctx _ hp hr
  intro ns c s r hc hs hsr
  try dsimp only at hs
  obtain ⟨c', hc', hs⟩ := bind_ok hs
  obtain rfl := pure_step hs hsr
  clear hs hsr
  refine forIn_ok_invariant Ctx.ReceivePathsValid _ ?_ ns.decls c _ hc hc'
  intro d c s r hc hs hsr
  try dsimp only at hs
  split at hs
  · split at hs
    · obtain ⟨_, ht, _⟩ := bind_ok hs
      cases ht
    · obtain ⟨attachment, _, hs⟩ := bind_ok hs
      split at hs
      all_goals obtain ⟨external, hext, hs⟩ := bind_ok hs
      case h_3 => cases hext
      all_goals
        have hvalid : ∀ decl, external = some decl → ∀ r, decl.receive = some r →
            validReceivePath r.path = true := by
          first
            | (cases hext; intro decl hd; cases hd; done)
            | exact external_valid _ _ (fun d hd => parseExternal_receive _ _ d hd) hext
        obtain ⟨c', hc', hs⟩ := bind_ok hs
        obtain rfl := pure_step hs hsr
        clear hs hsr
        refine forIn_ok_invariant Ctx.ReceivePathsValid _ ?_ _ c _ hc hc'
        intro name c s r hc hs hsr
        simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
        repeat' split at hs
        all_goals try (cases hs; done)
        all_goals
          cases hs
          obtain rfl : r = _ := by rcases hsr with h | h <;> cases h; rfl
          first
            | exact hc
            | (intro x hx
               rcases List.mem_append.mp hx with hx | hx
               · exact hc x hx
               · rw [List.mem_singleton] at hx
                 subst hx
                 exact hvalid _ rfl)
  · obtain rfl := pure_step hs hsr
    exact hc

/-- The receiving paths of a schema that elaborates: `validReceivePath` accepts the path of every receiving
    declaration of the returned schema. -/
theorem elaborate_receiveValid (doc : Document) (schema : Authz.Schema) (h : elaborate doc = .ok schema) :
    ∀ x ∈ schema.destinations, ∀ r, x.2.receive = some r → validReceivePath r.path = true := by
  unfold elaborate at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨c0, h0, h⟩ := bind_ok h
  obtain ⟨c1, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  have hd : c1.ReceivePathsValid := by
    refine collectEntities_receiveValid doc c0 c1 h1 ?_
    intro x hx
    rw [collectCommons_destinations doc c0 h0] at hx
    cases hx
  intro x hx r hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hd y hy r hr

/-- The receiving paths of a schema that parses: `validReceivePath` accepts the path of every receiving declaration
    of the schema `parse` returns. -/
theorem parse_receiveValid (s : String) (schema : Authz.Schema) (h : parse s = .ok schema) :
    ∀ x ∈ schema.destinations, ∀ r, x.2.receive = some r → validReceivePath r.path = true := by
  unfold parse at h
  obtain ⟨doc, _, h⟩ := bind_ok h
  exact elaborate_receiveValid doc schema h

/-! ## A destination does not have a reserved name

`collectEntities` refuses `@external` on a reserved type and on a namespaced type before it adds a destination. The
theorems below state the consequence for every schema the parser returns: no destination has the name `Anonymous` or
`Service`. `Nyxis.Internal.Receive.Config.load_unreserved_of_parse` uses them. They say nothing else about the
parser. -/

/-- No collected destination has a reserved name (`Anonymous` / `Service` at the top level). -/
def Ctx.DestinationsUnreserved (ctx : Ctx) : Prop :=
  ∀ x ∈ ctx.destinations, isReserved [] x.1 = false

/-- A name that is not reserved at the top level is neither `Anonymous` nor `Service` (the definition of `isReserved`,
    read as a statement about the name), and conversely. -/
theorem isReserved_nil_eq_false (name : String) :
    isReserved [] name = false ↔ name ≠ "Anonymous" ∧ name ≠ "Service" := by
  simp [isReserved, isReservedAnonymous, isReservedService]

/-- `collectEntities` adds only destinations whose name is not reserved: if it returns a context from one in which no
    destination has a reserved name, no destination of the returned context has one. -/
theorem collectEntities_unreserved (doc : Document) (ctx ctx' : Ctx)
    (h : collectEntities doc ctx = .ok ctx') (hp : ctx.DestinationsUnreserved) : ctx'.DestinationsUnreserved := by
  unfold collectEntities at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  refine forIn_ok_invariant Ctx.DestinationsUnreserved _ ?_ doc ctx _ hp hr
  intro ns c s r hc hs hsr
  try dsimp only at hs
  obtain ⟨c', hc', hs⟩ := bind_ok hs
  obtain rfl := pure_step hs hsr
  clear hs hsr
  refine forIn_ok_invariant Ctx.DestinationsUnreserved _ ?_ ns.decls c _ hc hc'
  intro d c s r hc hs hsr
  try dsimp only at hs
  split at hs
  · split at hs
    · obtain ⟨_, ht, _⟩ := bind_ok hs
      cases ht
    · obtain ⟨attachment, _, hs⟩ := bind_ok hs
      split at hs
      all_goals obtain ⟨external, hext, hs⟩ := bind_ok hs
      case h_3 => cases hext
      all_goals
        obtain ⟨c', hc', hs⟩ := bind_ok hs
        obtain rfl := pure_step hs hsr
        clear hs hsr
        refine forIn_ok_invariant Ctx.DestinationsUnreserved _ ?_ _ c _ hc hc'
        intro name c s r hc hs hsr
        simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
        repeat' split at hs
        all_goals try (cases hs; done)
        all_goals
          cases hs
          obtain rfl : r = _ := by rcases hsr with h | h <;> cases h; rfl
          first
            | exact hc
            | (intro x hx
               rcases List.mem_append.mp hx with hx | hx
               · exact hc x hx
               · rw [List.mem_singleton] at hx
                 subst hx
                 have hres : ¬isReserved ns.path name = true := by assumption
                 have hpath : ns.path.isEmpty = true := by assumption
                 rw [List.isEmpty_iff] at hpath
                 rw [hpath] at hres
                 simpa using hres)
  · obtain rfl := pure_step hs hsr
    exact hc

/-- The destinations of a schema that elaborates: none has a reserved name. -/
theorem elaborate_unreserved (doc : Document) (schema : Authz.Schema) (h : elaborate doc = .ok schema) :
    ∀ x ∈ schema.destinations, isReserved [] x.1 = false := by
  unfold elaborate at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨c0, h0, h⟩ := bind_ok h
  obtain ⟨c1, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  have hd : c1.DestinationsUnreserved := by
    refine collectEntities_unreserved doc c0 c1 h1 ?_
    intro x hx
    rw [collectCommons_destinations doc c0 h0] at hx
    cases hx
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hd y hy

/-- The destinations of a schema that parses: no destination of the schema `parse` returns has a reserved name. -/
theorem parse_unreserved (s : String) (schema : Authz.Schema) (h : parse s = .ok schema) :
    ∀ x ∈ schema.destinations, isReserved [] x.1 = false := by
  unfold parse at h
  obtain ⟨doc, _, h⟩ := bind_ok h
  exact elaborate_unreserved doc schema h

/-! ## Where a declared default comes from

`defaults` returns the `@default` values that `collectEntities` stored with the tables it collected. The theorems below
read a returned entry back to the parsed document: which entity declaration it belongs to, that the attribute it names
is a required attribute of that declaration's own record, and which of the three supported types and values it is.
`Nyxis.Internal.PostgresShape.compile_default_checked` uses them for the shape a migration checks rows against. Which
value the text of a default gives is `defaultValue_ok_iff`. They say nothing about the parser. -/

private theorem forIn_ok_invariant_mem {ε α β : Type} (P : β → Prop) (f : α → β → Except ε (ForInStep β)) :
    ∀ (l : List α) (b r : β),
      (∀ a ∈ l, ∀ b s r, P b → f a b = .ok s → (s = ForInStep.yield r ∨ s = ForInStep.done r) → P r) →
      P b → forIn l b f = .ok r → P r := by
  intro l
  induction l with
  | nil => intro b r _ hb h; cases h; exact hb
  | cons a rest ih =>
    intro b r hf hb h
    rw [List.forIn_cons] at h
    cases hs : f a b with
    | error e => rw [hs] at h; cases h
    | ok s =>
      rw [hs] at h
      cases s with
      | done b' => cases h; exact hf a List.mem_cons_self b _ _ hb hs (.inr rfl)
      | yield b' =>
        exact ih b' r (fun x hx => hf x (List.mem_cons_of_mem _ hx))
          (hf a List.mem_cons_self b _ b' hb hs (.inl rfl)) h

private theorem mapM_mem {ε α β : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ y ∈ r, ∃ x ∈ l, f x = .ok y := by
  intro l
  induction l with
  | nil => intro r h y hy; simp [pure, Except.pure] at h; subst h; cases hy
  | cons a rest ih =>
    intro r h y hy
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hbs, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, hfx⟩ := ih bs hbs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- A value the actual `defaultValue` returns: the attribute's type is written `Bool`, `Long` or `String`, and the value
    is a Boolean, an integer or a string without NUL respectively. Which value a text gives is `defaultValue_ok_iff`. -/
theorem defaultValue_ok (ty : Ty) (text : String) (v : Cedar.Spec.Value) (h : defaultValue ty text = .ok v) :
    (ty = .path ["Bool"] ∧ ∃ b, v = .prim (.bool b)) ∨ (ty = .path ["Long"] ∧ ∃ n, v = .prim (.int n)) ∨
    (ty = .path ["String"] ∧ ∃ s, v = .prim (.string s) ∧ s.contains '\x00' = false) := by
  unfold defaultValue at h
  split at h
  · split at h
    · cases h; exact .inl ⟨rfl, _, rfl⟩
    · cases h; exact .inl ⟨rfl, _, rfl⟩
    · cases h
  · dsimp only at h
    split at h
    · cases h; exact .inr (.inl ⟨rfl, _, rfl⟩)
    · cases h
  · split at h
    · cases h
    · rename_i hc
      cases h; exact .inr (.inr ⟨rfl, _, rfl, by simpa using hc⟩)
  · cases h

/-! Which value a default's text gives. `defaultValue_ok_iff` is the exact form of `defaultValue_ok`; the reading of a
`Long` text is stated with the standard library's `Nat.ofDigitChars`. -/

private theorem natOfChars_go_digits : ∀ (ds : List Char) (b : Bool) (n : Nat), (∀ c ∈ ds, c.isDigit = true) →
    natOfChars.go ds b n = if ds = [] then (if b then some n else none) else some (Nat.ofDigitChars 10 ds n)
  | [], b, n, _ => by simp [natOfChars.go]
  | c :: rest, b, n, h => by
    have hc : c.isDigit = true := h c List.mem_cons_self
    have hne : (c == '_') = false := by
      cases h' : c == '_' with
      | false => rfl
      | true => rw [eq_of_beq h'] at hc; exact absurd hc (by decide)
    simp only [natOfChars.go, hne, hc, Bool.false_eq_true, ↓reduceIte]
    rw [natOfChars_go_digits rest true _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [Nat.ofDigitChars_cons, Nat.mul_comm n 10]
    cases rest <;> simp [Nat.ofDigitChars_nil]

/-- On a non-empty list of decimal digits the actual `natOfChars` returns the number the digits write
    (`Nat.ofDigitChars 10`, the standard library's reading, for which `Nat.ofDigitChars_ten_toDigits` holds). -/
theorem natOfChars_digits (ds : List Char) (hne : ds ≠ []) (hall : ∀ c ∈ ds, c.isDigit = true) :
    natOfChars ds = some (Nat.ofDigitChars 10 ds 0) := by
  simp [natOfChars, natOfChars_go_digits ds false 0 hall, hne]

/-- The texts of a `Long` default and the integer each gives: an optional `-`, then one or more decimal digits without
    a leading `0` (unless the digit is alone), and `n` is the `Long` whose integer is the number the digits write
    (`Nat.ofDigitChars 10`), negated after `-`. Only used in statements. -/
def LongDefault (cs : List Char) (n : Int64) : Prop :=
  ∃ ds : List Char, ds ≠ [] ∧ (∀ c ∈ ds, c.isDigit = true) ∧ (ds.length = 1 ∨ ds.head? ≠ some '0') ∧
    ((cs = ds ∧ n.toInt = Int.ofNat (Nat.ofDigitChars 10 ds 0)) ∨
      (cs = '-' :: ds ∧ n.toInt = -Int.ofNat (Nat.ofDigitChars 10 ds 0)))

private theorem ofInt?_eq_some_iff (i : Int) (n : Int64) : Int64.ofInt? i = some n ↔ n.toInt = i := by
  constructor
  · intro h
    have h2 := Int64.ofInt?_toInt n
    by_cases hr : Int64.MIN ≤ i ∧ i ≤ Int64.MAX
    · rw [Int64.ofInt?_some_iff.mp hr] at h
      cases h
      simp only [Int64.MIN, Int64.MAX] at hr
      exact Int64.toInt_ofInt_of_le (by omega) (by omega)
    · have : Int64.ofInt? i = none := Int64.ofInt?_none_iff.mp (by omega)
      rw [this] at h; cases h
  · rintro rfl; exact Int64.ofInt?_toInt n

private theorem longDefault_cond (ds : List Char) :
    ((!ds.isEmpty && ds.all Char.isDigit && (ds.length == 1 || ds.head? != some '0')) = true) ↔
      (ds ≠ [] ∧ (∀ c ∈ ds, c.isDigit = true) ∧ (ds.length = 1 ∨ ds.head? ≠ some '0')) := by
  simp [and_assoc]

private theorem longDefault_core (cs : List Char) (n : Int64) :
    ((if (!(match cs with | '-' :: rest => rest | cs => cs).isEmpty &&
          (match cs with | '-' :: rest => rest | cs => cs).all Char.isDigit &&
          ((match cs with | '-' :: rest => rest | cs => cs).length == 1 ||
            (match cs with | '-' :: rest => rest | cs => cs).head? != some '0')) = true
        then intOfChars cs else none).bind Int64.ofInt? = some n) ↔ LongDefault cs n := by
  have hm : (∀ rest, cs ≠ '-' :: rest) → (match cs with | '-' :: rest => rest | cs => cs) = cs := by
    intro hno
    split
    · exact absurd rfl (hno _)
    · rfl
  have hi : (∀ rest, cs ≠ '-' :: rest) → intOfChars cs = (natOfChars cs).map Int.ofNat := by
    intro hno
    unfold intOfChars
    split
    · exact absurd rfl (hno _)
    · rfl
  by_cases hd : ∃ rest, cs = '-' :: rest
  · obtain ⟨rest, rfl⟩ := hd
    simp only [intOfChars]
    constructor
    · intro h
      by_cases hc : (!rest.isEmpty && rest.all Char.isDigit && (rest.length == 1 || rest.head? != some '0')) = true
      · simp only [hc, ↓reduceIte] at h
        obtain ⟨hne, hall, hlead⟩ := (longDefault_cond rest).mp hc
        rw [natOfChars_digits rest hne hall] at h
        simp only [Option.map_some, Option.bind_some, ofInt?_eq_some_iff] at h
        exact ⟨rest, hne, hall, hlead, .inr ⟨rfl, by rw [h, Int.negOfNat_eq]⟩⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_none, reduceCtorEq] at h
    · rintro ⟨ds, hne, hall, hlead, ⟨heq, hn⟩ | ⟨heq, hn⟩⟩
      · exact absurd (hall '-' (heq ▸ List.mem_cons_self)) (by decide)
      · cases heq
        simp only [(longDefault_cond rest).mpr ⟨hne, hall, hlead⟩, ↓reduceIte]
        rw [natOfChars_digits rest hne hall]
        simp only [Option.map_some, Option.bind_some, ofInt?_eq_some_iff]
        rw [hn, Int.negOfNat_eq]
  · rw [hm (fun rest h => hd ⟨rest, h⟩), hi (fun rest h => hd ⟨rest, h⟩)]
    constructor
    · intro h
      by_cases hc : (!cs.isEmpty && cs.all Char.isDigit && (cs.length == 1 || cs.head? != some '0')) = true
      · simp only [hc, ↓reduceIte] at h
        obtain ⟨hne, hall, hlead⟩ := (longDefault_cond cs).mp hc
        rw [natOfChars_digits cs hne hall] at h
        simp only [Option.map_some, Option.bind_some, ofInt?_eq_some_iff] at h
        exact ⟨cs, hne, hall, hlead, .inl ⟨rfl, h⟩⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_none, reduceCtorEq] at h
    · rintro ⟨ds, hne, hall, hlead, ⟨heq, hn⟩ | ⟨heq, hn⟩⟩
      · cases heq
        simp only [(longDefault_cond cs).mpr ⟨hne, hall, hlead⟩, ↓reduceIte]
        rw [natOfChars_digits cs hne hall]
        simp only [Option.map_some, Option.bind_some, ofInt?_eq_some_iff]
        exact hn
      · exact absurd ⟨_, heq⟩ hd

/-- Exactly when the actual `defaultValue` returns a value, and which: a `Bool` default is the constant its text
    names, a `Long` default is the integer its decimal text writes (`LongDefault`), and a `String` default is the text
    itself, which has no NUL. -/
theorem defaultValue_ok_iff (ty : Ty) (text : String) (v : Cedar.Spec.Value) :
    defaultValue ty text = .ok v ↔
      (ty = .path ["Bool"] ∧
        ((text = "true" ∧ v = .prim (.bool true)) ∨ (text = "false" ∧ v = .prim (.bool false)))) ∨
      (ty = .path ["Long"] ∧ ∃ n, v = .prim (.int n) ∧ LongDefault text.toList n) ∨
      (ty = .path ["String"] ∧ text.toList.contains '\x00' = false ∧ v = .prim (.string text)) := by
  unfold defaultValue
  split
  · split
    · simp [eq_comm]
    · simp [eq_comm]
    · rename_i h1 h2
      simp only [reduceCtorEq, false_iff]
      rintro (⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h1 h
      · exact h2 h
      · simp at h
      · simp at h
  · dsimp only
    split
    · rename_i n hn
      constructor
      · intro h; cases h
        exact .inr (.inl ⟨rfl, n, rfl, (longDefault_core _ n).mp hn⟩)
      · rintro (⟨h, -⟩ | ⟨-, n', rfl, hl⟩ | ⟨h, -⟩)
        · simp at h
        · have := ((longDefault_core _ n').mpr hl).symm.trans hn
          cases this; rfl
        · simp at h
    · rename_i hn
      simp only [reduceCtorEq, false_iff]
      rintro (⟨h, -⟩ | ⟨-, n', rfl, hl⟩ | ⟨h, -⟩)
      · simp at h
      · have := ((longDefault_core _ n').mpr hl).symm.trans hn
        cases this
      · simp at h
  · split
    · rename_i hc
      simp only [reduceCtorEq, false_iff]
      rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩)
      · simp at h
      · simp at h
      · rw [hc] at h; cases h
    · rename_i hc
      constructor
      · intro h; cases h
        exact .inr (.inr ⟨rfl, by simpa using hc, rfl⟩)
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, rfl⟩)
        · simp at h
        · simp at h
        · rfl
  · rename_i h1 h2 h3
    simp only [reduceCtorEq, false_iff]
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h1 h
    · exact h2 h
    · exact h3 h

/-- An entry the actual `tableDefaults` returns for an entity declaration: the declaration's shape is a record written
    in place, the record carries a `@default` annotation under the entry's name, the first attribute of that record
    with the entry's name is required, and the entry's value is what `defaultValue` returns for that attribute's type
    and that annotation's text (`defaultValue_ok_iff` says which value that is). -/
theorem tableDefaults_mem (e : Entity) (ds : List (Db.Column × Cedar.Spec.Value)) (h : tableDefaults e = .ok ds)
    (c : Db.Column) (v : Cedar.Spec.Value) (hm : (c, v) ∈ ds) :
    ∃ attrs dflts name ty a, e.shape = some (.record attrs dflts) ∧ (c, a) ∈ dflts ∧
      attrs.find? (·.1 == c) = some (name, false, ty) ∧ defaultValue ty a.value = .ok v := by
  unfold tableDefaults at h
  split at h
  · rename_i attrs dflts hshape
    obtain ⟨_, _, h⟩ := bind_ok h
    refine ⟨attrs, dflts, ?_⟩
    obtain ⟨⟨n, a⟩, hmem, hx⟩ := mapM_mem _ _ _ h _ hm
    dsimp only at hx
    split at hx
    · rename_i n' optional ty hfind
      split at hx
      · cases hx
      · rename_i hopt
        obtain ⟨value, hv, hx⟩ := bind_ok hx
        cases hx
        cases hdv : defaultValue ty a.value with
        | error er => rw [hdv] at hv; cases hv
        | ok v' =>
          rw [hdv] at hv; cases hv
          refine ⟨n', ty, a, hshape, hmem, ?_, hdv⟩
          simpa using hfind ▸ (by simpa using hopt : optional = false) ▸ rfl
    · cases hx
  · split at h <;> cases h; cases hm
  · cases h; cases hm

/-- A collected table whose defaults are those of an entity declaration of the document: the declaration names the
    table's type in its namespace, the name is not a reserved type, and the declaration carries no `@external`. -/
def DefaultsFrom (doc : Document) (t : TableInfo) : Prop :=
  ∃ ns ∈ doc, ∃ e, Decl.entity e ∈ ns.decls ∧ ∃ name ∈ e.names, t.ty = ⟨name, ns.path⟩ ∧
    isReserved ns.path name = false ∧ e.annotations.filter (·.key == "external") = [] ∧
    tableDefaults e = .ok t.defaults

/-- `collectEntities` stores with each table it adds the defaults `tableDefaults` returns for the declaration that
    names it: if every table of the starting context satisfies `DefaultsFrom`, so does every table of the returned
    one. -/
theorem collectEntities_tables (doc : Document) (ctx ctx' : Ctx)
    (h : collectEntities doc ctx = .ok ctx') (hp : ∀ t ∈ ctx.tables, DefaultsFrom doc t) :
    ∀ t ∈ ctx'.tables, DefaultsFrom doc t := by
  unfold collectEntities at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  refine forIn_ok_invariant_mem (fun c : Ctx => ∀ t ∈ c.tables, DefaultsFrom doc t) _ doc ctx _ ?_ hp hr
  intro ns hns c s r hc hs hsr
  try dsimp only at hs
  obtain ⟨c', hc', hs⟩ := bind_ok hs
  obtain rfl := pure_step hs hsr
  clear hs hsr
  refine forIn_ok_invariant_mem (fun c : Ctx => ∀ t ∈ c.tables, DefaultsFrom doc t) _ ns.decls c _ ?_ hc hc'
  intro d hd c s r hc hs hsr
  try dsimp only at hs
  split at hs
  · rename_i e
    split at hs
    · obtain ⟨_, ht, _⟩ := bind_ok hs
      cases ht
    · obtain ⟨attachment, _, hs⟩ := bind_ok hs
      split at hs
      all_goals obtain ⟨external, hext, hs⟩ := bind_ok hs
      case h_3 => cases hext
      all_goals
        obtain ⟨c', hc', hs⟩ := bind_ok hs
        obtain rfl := pure_step hs hsr
        clear hs hsr
        refine forIn_ok_invariant_mem (fun c : Ctx => ∀ t ∈ c.tables, DefaultsFrom doc t) _ _ c _ ?_ hc hc'
        intro name hname c s r hc hs hsr
        simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
        repeat' split at hs
        all_goals try (cases hs; done)
        all_goals
          cases hs
          obtain rfl : r = _ := by rcases hsr with h | h <;> cases h; rfl
          try exact hc
      all_goals
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hc t ht
        · obtain rfl := List.mem_singleton.mp ht
          first
            | exact ⟨ns, hns, e, hd, name, hname, rfl, by simpa using ‹¬isReserved ns.path name = true›,
                ‹List.filter _ e.annotations = []›, ‹tableDefaults e = _›⟩
            | (exfalso
               cases external with
               | some d => exact ‹∀ decl, some d = some decl → False› d rfl
               | none =>
                 simp only [Functor.map, Except.map] at hext
                 split at hext <;> cases hext)
  · obtain rfl := pure_step hs hsr
    exact hc

private theorem collectCommons_tables (doc : Document) (ctx : Ctx) (h : collectCommons doc = .ok ctx) :
    ctx.tables = [] := by
  unfold collectCommons at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  refine forIn_ok_invariant_mem (fun c : Ctx => c.tables = []) _ doc _ _ ?_ rfl hr
  intro ns _ c s r hc hs hsr
  obtain ⟨c', hc', hs⟩ := bind_ok hs
  obtain rfl := pure_step hs hsr
  clear hs hsr
  refine forIn_ok_invariant_mem (fun c : Ctx => c.tables = []) _ ns.decls c _ ?_ hc hc'
  intro d _ c s r hc hs hsr
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
  repeat' split at hs
  all_goals try (cases hs; done)
  all_goals
    cases hs
    obtain rfl : r = _ := by rcases hsr with h | h <;> cases h; rfl
    exact hc

/-- An entry `(t, c, v)` the actual `defaults` returns for a schema text: the text parses to a document that has an
    entity declaration without `@external`, in a namespace `ns`, with a name `name` that is not a reserved type, such
    that `t` is that name in that namespace and `(c, v)` is one of the entries `tableDefaults` returns for the
    declaration (`tableDefaults_mem` says what such an entry is). -/
theorem defaults_mem (s : String) (declared : List (Db.Table × Db.Column × Cedar.Spec.Value))
    (h : defaults s = .ok declared) (t : Db.Table) (c : Db.Column) (v : Cedar.Spec.Value)
    (hm : (t, c, v) ∈ declared) :
    ∃ doc, parseDocumentString s = .ok doc ∧ ∃ ns ∈ doc, ∃ e, Decl.entity e ∈ ns.decls ∧ ∃ name ∈ e.names,
      t = ⟨name, ns.path⟩ ∧ isReserved ns.path name = false ∧
      e.annotations.filter (·.key == "external") = [] ∧ ∃ ds, tableDefaults e = .ok ds ∧ (c, v) ∈ ds := by
  unfold defaults at h
  obtain ⟨doc, hdoc, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨c0, h0, h⟩ := bind_ok h
  obtain ⟨c1, h1, h⟩ := bind_ok h
  cases h
  obtain ⟨info, hinfo, hx⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨c', v'⟩, hcv, hx⟩ := List.mem_map.mp hx
  cases hx
  have h00 : ∀ t ∈ c0.tables, DefaultsFrom doc t := by
    rw [collectCommons_tables doc c0 h0]; intro t ht; cases ht
  obtain ⟨ns, hns, e, he, name, hname, hty, hres, hext, htd⟩ :=
    collectEntities_tables doc c0 c1 h1 h00 info hinfo
  exact ⟨doc, hdoc, ns, hns, e, he, name, hname, hty, hres, hext, _, htd, hcv⟩

/-! ## What the declared constraints name

`collectConstraints` accepts a `@unique` group only when each of its columns is a column of the table, and a
`@references` item only when its column is an attribute of the table's entity type whose type is the type of a
table. The theorems below state the consequence for every schema the parser returns (`ConstraintsLaidOut`).
`Nyxis.Internal.Migrate.diff_unique_column_kept` and `diff_referenced_table_kept` use it for the new schema of a
migration. Not stated in this section: that the column of a `@references` item is a column the table lays out (the
item is checked against the attributes of the entity type in the type environment; the link between those attributes
and the laid-out columns is `parse_columns`, in the next section), and nothing else about the parser. -/

/-- Every uniqueness declaration names a collected table (the first of that type) and columns of that table. -/
def UniquesDeclared (ctx : Ctx) (us : List Db.Unique) : Prop :=
  ∀ u ∈ us, ∃ t, ctx.tables.find? (·.ty == u.table) = some t ∧ ∀ c ∈ u.columns, c ∈ t.columns

/-- Every referential-integrity declaration names a collected table (the first of that type), an attribute of that
    table's entry in `ets` whose type is the entity type `target`, and `target` is the type of a collected table. -/
def ReferencesDeclared (ctx : Ctx) (ets : Cedar.Validation.EntitySchema) (rs : List Db.Reference) : Prop :=
  ∀ r ∈ rs, (∃ t, ctx.tables.find? (·.ty == r.table) = some t) ∧
    (∃ entry q, ets.find? r.table = some entry ∧ entry.attrs.find? r.column = some q ∧
      q.getType = .entity r.target) ∧
    ctx.tables.any (·.ty == r.target) = true

/-- `collectConstraints` returns only declarations it checked: every uniqueness declaration it returns names a
    collected table (the first of that type) and columns of that table (`UniquesDeclared`), and every
    referential-integrity declaration it returns names a collected table, an attribute of that table's entry in `ets`
    whose type is an entity type, and that entity type as its target, which is the type of a collected table
    (`ReferencesDeclared`). -/
theorem collectConstraints_declared (doc : Document) (ctx : Ctx) (actions : List Authz.ActionDecl)
    (ets : Cedar.Validation.EntitySchema) (cs : Db.Constraints)
    (h : collectConstraints doc ctx actions ets = .ok cs) :
    UniquesDeclared ctx cs.uniques ∧ ReferencesDeclared ctx ets cs.references := by
  unfold collectConstraints at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  have hP : UniquesDeclared ctx s.1 ∧ ReferencesDeclared ctx ets s.2 := by
    refine forIn_ok_invariant_mem (fun s : List Db.Unique × List Db.Reference => UniquesDeclared ctx s.1 ∧ ReferencesDeclared ctx ets s.2) _ doc ([], []) s ?_ (by constructor <;> intro _ h <;> cases h) hs
    intro ns hns b s r hb hs hsr
    try dsimp only at hs
    obtain ⟨b', hb', hs⟩ := bind_ok hs
    obtain rfl := pure_step hs hsr
    clear hs hsr
    refine forIn_ok_invariant_mem (fun s : List Db.Unique × List Db.Reference => UniquesDeclared ctx s.1 ∧ ReferencesDeclared ctx ets s.2) _ ns.decls _ _ ?_ hb hb'
    intro d hd b s r hb hs hsr
    try dsimp only at hs
    split at hs
    · rename_i e
      obtain ⟨groups, _, hs⟩ := bind_ok hs
      obtain ⟨items, _, hs⟩ := bind_ok hs
      obtain ⟨b', hb', hs⟩ := bind_ok hs
      obtain rfl := pure_step hs hsr
      clear hs hsr
      refine forIn_ok_invariant_mem (fun s : List Db.Unique × List Db.Reference => UniquesDeclared ctx s.1 ∧ ReferencesDeclared ctx ets s.2) _ e.names _ _ ?_ hb hb'
      intro name hname b s r hb hs hsr
      try dsimp only at hs
      split at hs
      · split at hs
        · obtain rfl := pure_step hs hsr; exact hb
        · cases hs
      · rename_i table htable
        obtain ⟨us, hus, hs⟩ := bind_ok hs
        have hU : UniquesDeclared ctx us := by
          refine forIn_ok_invariant_mem (UniquesDeclared ctx) _ groups _ _ ?_ hb.1 hus
          intro ⟨cols, pos⟩ hg b s r hb hs hsr
          try dsimp only at hs
          obtain ⟨u, hu, hs⟩ := bind_ok hs
          obtain rfl := pure_step hs hsr
          have hall : ∀ c ∈ cols, table.columns.contains c = true := by
            refine forIn_ok_all (fun c => table.columns.contains c = true) _ ?_ cols _ _ hu
            intro c b s hs
            split at hs
            · cases hs; exact ⟨‹_›, _, rfl⟩
            · cases hs
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact hb u hu
          · obtain rfl := List.mem_singleton.mp hu
            exact ⟨table, htable, fun c hc => by simpa using hall c hc⟩
        try dsimp only at hs
        split at hs
        · rename_i entry hentry
          obtain ⟨rs, hrs, hs⟩ := bind_ok hs
          obtain rfl := pure_step hs hsr
          refine ⟨hU, ?_⟩
          refine forIn_ok_invariant_mem (ReferencesDeclared ctx ets) _ items _ _ ?_ hb.2 hrs
          intro ⟨c, cascade, pos⟩ hi b s r hb hs hsr
          simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
          repeat' split at hs
          all_goals try (cases hs; done)
          all_goals
            cases hs
            obtain rfl : r = _ := by rcases hsr with h | h <;> cases h; rfl
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hb x hx
            · obtain rfl := List.mem_singleton.mp hx
              exact ⟨⟨table, htable⟩, ⟨entry, _, hentry, ‹_›, ‹_›⟩, ‹_›⟩
        · cases hs
    · obtain rfl := pure_step hs hsr; exact hb
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  exact hP

/-- What the constraints of a schema value name in its own layout. Every uniqueness declaration is on a table the
    schema lays out (the columns are those of the first entry of `tables` for that table) and each of its columns is
    one of those columns. Every referential-integrity declaration is on a table the schema lays out, its column is an
    attribute of that table's entry in the type environment whose type is the entity type `target`, and `target` is
    a table the schema lays out. (Not part of this: that the column of a referential-integrity declaration is one of
    the laid-out columns; that follows with `ColumnsAreAttributes`.) -/
def ConstraintsLaidOut (s : Authz.Schema) : Prop :=
  (∀ u ∈ s.constraints.uniques, ∃ cols, (s.tables.find? (·.1 == u.table)).map (·.2) = some cols ∧
    ∀ c ∈ u.columns, c ∈ cols) ∧
  (∀ r ∈ s.constraints.references,
    (∃ cols, (s.tables.find? (·.1 == r.table)).map (·.2) = some cols) ∧
    (∃ entry q, s.types.ets.find? r.table = some entry ∧ entry.attrs.find? r.column = some q ∧
      q.getType = .entity r.target) ∧
    r.target ∈ s.tables.map (·.1))

/-- A schema the actual `elaborate` returns satisfies `ConstraintsLaidOut`. -/
theorem elaborate_constraints (doc : Document) (schema : Authz.Schema) (h : elaborate doc = .ok schema) :
    ConstraintsLaidOut schema := by
  unfold elaborate at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨c0, _, h⟩ := bind_ok h
  obtain ⟨ctx, _, h⟩ := bind_ok h
  obtain ⟨actions, _, h⟩ := bind_ok h
  obtain ⟨⟨types, parents, memberships⟩, _, h⟩ := bind_ok h
  obtain ⟨constraints, hcs, h⟩ := bind_ok h
  obtain ⟨attachments, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  obtain ⟨hu, hr⟩ := collectConstraints_declared doc ctx actions types.ets constraints hcs
  have hfind : ∀ ty t, ctx.tables.find? (·.ty == ty) = some t →
      ((ctx.tables.map (fun t => (t.ty, t.columns))).find? (·.1 == ty)).map (·.2) = some t.columns := by
    intro ty t ht
    rw [List.find?_map]
    simp only [Function.comp_def]
    rw [ht]; rfl
  refine ⟨fun u hmem => ?_, fun r hmem => ?_⟩
  · obtain ⟨t, ht, hc⟩ := hu u hmem
    exact ⟨t.columns, hfind _ t ht, hc⟩
  · obtain ⟨⟨t, ht⟩, he, ha⟩ := hr r hmem
    refine ⟨⟨t.columns, hfind _ t ht⟩, he, ?_⟩
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp ha
    exact List.mem_map.mpr ⟨(x.ty, x.columns), List.mem_map.mpr ⟨x, hx, rfl⟩, by simpa using hxe⟩

/-- A schema the actual `parse` returns for a schema text satisfies `ConstraintsLaidOut`: its uniqueness declarations
    name columns its tables lay out, and its referential-integrity declarations name tables it lays out. -/
theorem parse_constraints (s : String) (schema : Authz.Schema) (h : parse s = .ok schema) :
    ConstraintsLaidOut schema := by
  unfold parse at h
  obtain ⟨doc, _, h⟩ := bind_ok h
  exact elaborate_constraints doc schema h

/-! ## The laid-out columns and the attributes of the type environment

`collectEntities` reads a table's columns from the shape of the entity declaration that names it (`columnsOfShape`),
and `typeSchema` builds the entry of the type environment for the same declaration (`entityEntry`, `cedarType`). The
theorems below state that the two agree for every schema the parser returns (`ColumnsAreAttributes`): a name is a
column a table lays out exactly when the table's entry in the type environment declares an attribute of that name.
They rest on four facts about the actual functions, each read back from a successful run: `collectEntities` refuses
a type that was already collected, so no type is named by two declarations; `typeSchema` refuses a namespace with a
path, and any common type, so both functions name a type alike and a shape that is accepted is a record written in
place; `entityEntry` returns a standard entry whose attributes are a `Cedar.Data.Map.make` of one field per attribute
of that record, in order; and looking a key up in such a map finds the first pair of the list with that key.
`Nyxis.Internal.Migrate.diff_referenced_column_kept` and `diff_same` use them. They say nothing about the types of
the attributes, and nothing else about the parser. -/

private theorem forIn_ok_prefix {ε α β : Type} (P : List α → β → Prop)
    (f : α → β → Except ε (ForInStep β)) :
    ∀ (l pre : List α) (b r : β),
      (∀ a ∈ l, ∀ pre b s, P pre b → f a b = .ok s → ∃ r, s = ForInStep.yield r ∧ P (pre ++ [a]) r) →
      P pre b → forIn l b f = .ok r → P (pre ++ l) r := by
  intro l
  induction l with
  | nil => intro pre b r _ hb h; cases h; simpa using hb
  | cons a rest ih =>
    intro pre b r hf hb h
    rw [List.forIn_cons] at h
    cases hs : f a b with
    | error e => rw [hs] at h; cases h
    | ok s =>
      rw [hs] at h
      obtain ⟨b', rfl, hb'⟩ := hf a List.mem_cons_self pre b s hb hs
      have := ih (pre ++ [a]) b' r (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hb' h
      simpa using this

/-- The entity types one declaration names in a namespace. -/
private def declTypes (path : List String) : Decl → List EntityType
  | .entity e => e.names.map fun n => ⟨n, path⟩
  | _ => []

/-- The entity types a document names, declaration by declaration (one entry per name of each declaration). -/
private def docTypes (doc : Document) : List EntityType :=
  doc.flatMap fun ns => ns.decls.flatMap (declTypes ns.path)

/-- What `collectEntities` has collected after the declarations naming the types `L`: no type is named twice, and a
    type is one of `L` exactly when it is a collected table or a collected non-table type. -/
private def Collected (L : List EntityType) (c : Ctx) : Prop :=
  L.Nodup ∧ ∀ ty, ty ∈ L ↔ (c.tables.any (·.ty == ty) || c.nonTables.any (·.1 == ty)) = true

private theorem collected_step {L : List EntityType} {c c' : Ctx} {ty : EntityType}
    (h : Collected L c) (hk : ¬(c.tables.any (·.ty == ty) || c.nonTables.any (·.1 == ty)) = true)
    (hadd : (∃ t : TableInfo, t.ty = ty ∧ c'.tables = c.tables ++ [t] ∧ c'.nonTables = c.nonTables) ∨
            (∃ reason, c'.tables = c.tables ∧ c'.nonTables = c.nonTables ++ [(ty, reason)])) :
    Collected (L ++ [ty]) c' := by
  have hnot : ty ∉ L := fun hm => hk ((h.2 ty).mp hm)
  refine ⟨?_, fun x => ?_⟩
  · rw [List.nodup_append]
    refine ⟨h.1, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact fun he => hnot (he ▸ ha)
  · have hx := h.2 x
    rcases hadd with ⟨t, rfl, ht, hn⟩ | ⟨reason, ht, hn⟩
    · rw [ht, hn, List.mem_append, hx]
      simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, List.mem_singleton,
        beq_iff_eq]
      grind
    · rw [ht, hn, List.mem_append, hx]
      simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, List.mem_singleton,
        beq_iff_eq]
      grind

/-- A collected table and the entity declaration it was collected from: a declaration without `@external` that names
    the table's type in its namespace, and whose shape gives the table's columns (`columnsOfShape`). -/
private def TableFrom (doc : Document) (t : TableInfo) : Prop :=
  ∃ ns ∈ doc, ∃ e, Decl.entity e ∈ ns.decls ∧ ∃ name ∈ e.names, t.ty = ⟨name, ns.path⟩ ∧
    e.annotations.filter (·.key == "external") = [] ∧
    ∃ c pos, columnsOfShape c ns.path pos e.shape = .ok t.columns

private theorem collectEntities_collected (doc : Document) (ctx ctx' : Ctx)
    (h : collectEntities doc ctx = .ok ctx') (ht : ctx.tables = []) (hn : ctx.nonTables = []) :
    Collected (docTypes doc) ctx' ∧ ∀ t ∈ ctx'.tables, TableFrom doc t := by
  unfold collectEntities at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  have h0 : Collected ([] : List EntityType) ctx ∧ ∀ t ∈ ctx.tables, TableFrom doc t := by
    refine ⟨⟨List.nodup_nil, fun ty => ?_⟩, ?_⟩
    · simp [ht, hn]
    · rw [ht]; intro t h; cases h
  have key := forIn_ok_prefix
    (fun (pre : List Namespace) (c : Ctx) => Collected (docTypes pre) c ∧ ∀ t ∈ c.tables, TableFrom doc t)
    _ doc [] ctx _ ?_ h0 hr
  · simpa using key
  intro ns hns pre c s hc hs
  try dsimp only at hs
  obtain ⟨c', hc', hs⟩ := bind_ok hs
  cases hs
  refine ⟨_, rfl, ?_⟩
  have key := forIn_ok_prefix
    (fun (ds : List Decl) (c : Ctx) =>
      Collected (docTypes pre ++ ds.flatMap (declTypes ns.path)) c ∧ ∀ t ∈ c.tables, TableFrom doc t)
    _ ns.decls [] c _ ?_ (by simpa using hc) hc'
  · simpa [docTypes, List.flatMap_append] using key
  clear hc hc'
  intro d hd ds c s hc hs
  try dsimp only at hs
  split at hs
  · rename_i e
    split at hs
    · obtain ⟨_, ht, _⟩ := bind_ok hs
      cases ht
    · obtain ⟨attachment, _, hs⟩ := bind_ok hs
      split at hs
      all_goals obtain ⟨external, hext, hs⟩ := bind_ok hs
      case h_3 => cases hext
      all_goals
        obtain ⟨c', hc', hs⟩ := bind_ok hs
        cases hs
        refine ⟨_, rfl, ?_⟩
        have key := forIn_ok_prefix
          (fun (names : List String) (c : Ctx) =>
            Collected ((docTypes pre ++ ds.flatMap (declTypes ns.path)) ++ names.map fun n => ⟨n, ns.path⟩) c ∧
              ∀ t ∈ c.tables, TableFrom doc t)
          _ e.names [] c _ ?_ (by simpa using hc) hc'
        · simpa [List.flatMap_append, declTypes] using key
        clear hc hc'
        intro name hname names c s hc hs
        simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
        repeat' split at hs
        all_goals try (cases hs; done)
        all_goals
          cases hs
          refine ⟨_, rfl, ?_, ?_⟩
          · rw [List.map_append, ← List.append_assoc]
            exact collected_step hc.1 ‹¬(List.any _ _ || List.any _ _) = true›
              (by first | exact .inl ⟨_, rfl, rfl, rfl⟩ | exact .inr ⟨_, rfl, rfl⟩)
          · first
              | exact hc.2
              | (intro t ht
                 rcases List.mem_append.mp ht with ht | ht
                 · exact hc.2 t ht
                 · obtain rfl := List.mem_singleton.mp ht
                   first
                     | exact ⟨ns, hns, e, hd, name, hname, rfl, ‹List.filter _ e.annotations = []›, _, _,
                         ‹columnsOfShape _ _ _ _ = _›⟩
                     | (exfalso
                        cases external with
                        | some d => exact ‹∀ decl, some d = some decl → False› d rfl
                        | none =>
                          simp only [Functor.map, Except.map] at hext
                          split at hext <;> cases hext))
  · rename_i hne
    cases hs
    refine ⟨_, rfl, ?_⟩
    have hnil : declTypes ns.path d = [] := by
      cases d with
      | entity e => exact (hne e rfl).elim
      | _ => rfl
    simpa [List.flatMap_append, hnil] using hc


private theorem forIn_ok_collect {ε α β γ : Type} (π : β → List γ) (G : α → List γ → Prop)
    (f : α → β → Except ε (ForInStep β)) :
    ∀ (l : List α) (b r : β),
      (∀ a ∈ l, ∀ b s, f a b = .ok s → ∃ r ys, s = ForInStep.yield r ∧ G a ys ∧ π r = π b ++ ys) →
      forIn l b f = .ok r →
      ∃ zs, π r = π b ++ zs ∧ (∀ z ∈ zs, ∃ a ∈ l, ∃ ys, G a ys ∧ z ∈ ys) ∧
        (∀ a ∈ l, ∃ ys, G a ys ∧ ∀ z ∈ ys, z ∈ zs) := by
  intro l
  induction l with
  | nil => intro b r _ h; cases h; exact ⟨[], by simp, by simp, by simp⟩
  | cons a rest ih =>
    intro b r hf h
    rw [List.forIn_cons] at h
    cases hs : f a b with
    | error e => rw [hs] at h; cases h
    | ok s =>
      rw [hs] at h
      obtain ⟨b', ys, rfl, hG, hπ⟩ := hf a List.mem_cons_self b s hs
      obtain ⟨zs, hz, h1, h2⟩ := ih b' r (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h
      refine ⟨ys ++ zs, by rw [hz, hπ, List.append_assoc], fun z hzm => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hzm with hzm | hzm
        · exact ⟨a, List.mem_cons_self, ys, hG, hzm⟩
        · obtain ⟨x, hx, ys', hG', hm⟩ := h1 z hzm
          exact ⟨x, List.mem_cons_of_mem _ hx, ys', hG', hm⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨ys, hG, fun z hzm => List.mem_append_left _ hzm⟩
        · obtain ⟨ys', hG', hall⟩ := h2 x hx
          exact ⟨ys', hG', fun z hzm => List.mem_append_right _ (hall z hzm)⟩

/-- The entries of the type environment `typeSchema` makes for one entity declaration: for a declaration with
    `@external`, only empty entries under names of the declaration; otherwise the one entry `entityEntry` returns for
    the declaration, once under each of its names. -/
private def EntityEntries (tys : List EntityType) (wp : List String) (e : Entity)
    (ys : List (EntityType × Cedar.Validation.EntitySchemaEntry)) : Prop :=
  (e.annotations.any (·.key == "external") = true ∧
    ∀ z ∈ ys, ∃ n ∈ e.names, z = (⟨n, []⟩, .standard
      { ancestors := Cedar.Data.Set.empty, attrs := Cedar.Data.Map.empty, tags := none })) ∨
  (e.annotations.any (·.key == "external") = false ∧
    ∃ items entry cols, membershipItemsOf e = .ok items ∧
      entityEntry tys wp (!items.isEmpty) e = .ok (entry, cols) ∧
      ∀ z, z ∈ ys ↔ ∃ n ∈ e.names, z = (⟨n, []⟩, entry))

/-- The entries `typeSchema` makes for one declaration: those of an entity declaration, none for an action; a common
    type is refused. -/
private def DeclEntries (tys : List EntityType) (wp : List String) :
    Decl → List (EntityType × Cedar.Validation.EntitySchemaEntry) → Prop
  | .entity e, ys => EntityEntries tys wp e ys
  | .typeAlias _, _ => False
  | .action _, ys => ys = []

/-- The entries `typeSchema` makes for one namespace: its path is empty, and the entries are those of its
    declarations. -/
private def NsEntries (tys : List EntityType) (wp : List String) (ns : Namespace)
    (ys : List (EntityType × Cedar.Validation.EntitySchemaEntry)) : Prop :=
  ns.path = [] ∧ (∀ z ∈ ys, ∃ d ∈ ns.decls, ∃ ys', DeclEntries tys wp d ys' ∧ z ∈ ys') ∧
    (∀ d ∈ ns.decls, ∃ ys', DeclEntries tys wp d ys' ∧ ∀ z ∈ ys', z ∈ ys)

private theorem typeSchema_entries (doc : Document) (ctx : Ctx) (actions : List Authz.ActionDecl)
    (types : Cedar.Validation.Schema) (ps : Nyxis.Materials.ParentColumns) (ms : Nyxis.Materials.MembershipColumns)
    (h : typeSchema doc ctx actions = .ok (types, ps, ms)) :
    ∃ tys wp, ∃ ets : List (EntityType × Cedar.Validation.EntitySchemaEntry),
      types.ets = Cedar.Data.Map.make ets ∧
      (∀ z ∈ ets, ∃ ns ∈ doc, ∃ ys, NsEntries tys wp ns ys ∧ z ∈ ys) ∧
      (∀ ns ∈ doc, ∃ ys, NsEntries tys wp ns ys ∧ ∀ z ∈ ys, z ∈ ets) := by
  unfold typeSchema at h
  extract_lets tys destNames wp ets0 parents0 pending0 at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  refine ⟨tys, wp, ?_⟩
  have key := forIn_ok_collect Prod.fst
    (NsEntries tys wp) _ doc _ _ ?_ hs
  · obtain ⟨zs, hz, h1, h2⟩ := key
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h
    exact ⟨s.1, rfl, by rw [hz]; exact h1, by rw [hz]; exact h2⟩
  intro ns hns b s hs
  split at hs
  case isFalse =>
    obtain ⟨_, ht, _⟩ := bind_ok hs
    cases ht
  rename_i hpath
  obtain ⟨s', hs', hs⟩ := bind_ok hs
  cases hs
  have key := forIn_ok_collect Prod.fst
    (DeclEntries tys wp) _ ns.decls _ _ ?_ hs'
  · obtain ⟨zs, hz, h1, h2⟩ := key
    exact ⟨_, zs, rfl, ⟨by simpa using hpath, h1, h2⟩, hz⟩
  intro d hd b s hs
  split at hs
  · obtain ⟨_, ht, _⟩ := bind_ok hs
    cases ht
  · rename_i e
    split at hs
    · rename_i hext
      obtain ⟨ets', hl, hs⟩ := bind_ok hs
      cases hs
      have key := forIn_ok_collect id
        (fun (n : String) (ys : List (EntityType × Cedar.Validation.EntitySchemaEntry)) =>
          ∀ z ∈ ys, z = (⟨n, []⟩,
            .standard { ancestors := Cedar.Data.Set.empty, attrs := Cedar.Data.Map.empty, tags := none }))
        _ e.names _ _ ?_ hl
      · obtain ⟨zs, hz, h1, h2⟩ := key
        refine ⟨_, zs, rfl, .inl ⟨hext, fun z hzm => ?_⟩, hz⟩
        obtain ⟨n, hn, ys, hG, hm⟩ := h1 z hzm
        exact ⟨n, hn, hG z hm⟩
      intro n hn b s hs
      split at hs <;> cases hs
      · exact ⟨_, [_], rfl, by simp, rfl⟩
      · exact ⟨_, [], rfl, by simp, by simp⟩
    · rename_i hext
      obtain ⟨_, hpar, hs⟩ := bind_ok hs
      split at hs
      · obtain ⟨_, ht, _⟩ := bind_ok hs
        cases ht
      · obtain ⟨items, hitems, hs⟩ := bind_ok hs
        obtain ⟨⟨entry, cols⟩, hentry, hs⟩ := bind_ok hs
        obtain ⟨s', hl, hs⟩ := bind_ok hs
        cases hs
        have key := forIn_ok_collect Prod.fst
          (fun (n : String) (ys : List (EntityType × Cedar.Validation.EntitySchemaEntry)) =>
            ys = [(⟨n, []⟩, entry)])
          _ e.names _ _ ?_ hl
        · obtain ⟨zs, hz, h1, h2⟩ := key
          refine ⟨_, zs, rfl,
            .inr ⟨by simpa using hext, items, entry, cols, hitems, hentry, fun z => ⟨fun hzm => ?_, ?_⟩⟩, hz⟩
          · obtain ⟨n, hn, ys, rfl, hm⟩ := h1 z hzm
            exact ⟨n, hn, List.mem_singleton.mp hm⟩
          · rintro ⟨n, hn, rfl⟩
            obtain ⟨ys, rfl, hall⟩ := h2 n hn
            exact hall _ List.mem_cons_self
        intro n hn b s hs
        dsimp only at hs
        repeat' split at hs
        all_goals
          cases hs
          exact ⟨_, _, rfl, rfl, rfl⟩
  · cases hs
    exact ⟨_, [], rfl, rfl, by simp⟩

private theorem flatMap_nodup_inj {α β : Type} (f : α → List β) :
    ∀ (l : List α), (l.flatMap f).Nodup → ∀ a ∈ l, ∀ b ∈ l, ∀ x, x ∈ f a → x ∈ f b → a = b := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons h t ih =>
    intro hn a ha b hb x hxa hxb
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨_, ht, hdis⟩ := hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd rfl (hdis x hxa x (List.mem_flatMap.mpr ⟨b, hb', hxb⟩))
    · exact absurd rfl (hdis x hxb x (List.mem_flatMap.mpr ⟨a, ha', hxa⟩))
    · exact ih ht a ha' b hb' x hxa hxb

private theorem flatMap_nodup_part {α β : Type} (f : α → List β) :
    ∀ (l : List α), (l.flatMap f).Nodup → ∀ a ∈ l, (f a).Nodup := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons h t ih =>
    intro hn a ha
    rw [List.flatMap_cons, List.nodup_append] at hn
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hn.1
    · exact ih hn.2.1 a ha

private theorem docTypes_unique {doc : Document} (hn : (docTypes doc).Nodup) {ns ns' : Namespace} {d d' : Decl}
    {ty : EntityType} (hns : ns ∈ doc) (hd : d ∈ ns.decls) (hty : ty ∈ declTypes ns.path d)
    (hns' : ns' ∈ doc) (hd' : d' ∈ ns'.decls) (hty' : ty ∈ declTypes ns'.path d') : d = d' := by
  have hx : ty ∈ ns.decls.flatMap (declTypes ns.path) := List.mem_flatMap.mpr ⟨d, hd, hty⟩
  have hx' : ty ∈ ns'.decls.flatMap (declTypes ns'.path) := List.mem_flatMap.mpr ⟨d', hd', hty'⟩
  obtain rfl := flatMap_nodup_inj _ doc hn ns hns ns' hns' ty hx hx'
  exact flatMap_nodup_inj _ ns.decls (flatMap_nodup_part _ doc hn ns hns) d hd d' hd' ty hty hty'

private theorem make_find?_mem {α β : Type} [DecidableEq α] [LT α] [DecidableLT α] [Cedar.Data.StrictLT α]
    {l : List (α × β)} {k : α} {v : β} (h : (Cedar.Data.Map.make l).find? k = some v) : (k, v) ∈ l := by
  rw [Cedar.Data.Map.make_find?_eq_list_find?] at h
  cases hf : l.find? (fun x => x.fst == k) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    obtain ⟨k', v'⟩ := x
    simp only [beq_iff_eq] at hk
    simp only [Option.map_some, Option.some.injEq] at h
    subst hk; subst h
    exact hm

private theorem make_find?_of_mem {α β : Type} [DecidableEq α] [LT α] [DecidableLT α] [Cedar.Data.StrictLT α]
    {l : List (α × β)} {k : α} {v : β} (h : (k, v) ∈ l) : ∃ v', (Cedar.Data.Map.make l).find? k = some v' := by
  rw [Cedar.Data.Map.make_find?_eq_list_find?]
  cases hf : l.find? (fun x => x.fst == k) with
  | none => exact absurd (by simp) (List.find?_eq_none.mp hf (k, v) h)
  | some x => exact ⟨x.2, rfl⟩

private theorem columnsOfShape_none (c : Ctx) (ns : List String) (pos : Pos) (cols : List Column)
    (h : columnsOfShape c ns pos none = .ok cols) : cols = [] := by
  cases h; rfl

private theorem columnsOfShape_record (c : Ctx) (ns : List String) (pos : Pos) (fs : List (String × Bool × Ty)) (b)
    (cols : List Column) (h : columnsOfShape c ns pos (some (.record fs b)) = .ok cols) : cols = fs.map (·.1) := by
  simp only [columnsOfShape, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> cases h
  rfl

private theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {r : Except ε α} {a : α} (h : r.mapError f = .ok a) :
    r = .ok a := by
  cases r with
  | error e => cases h
  | ok x => simpa [Except.mapError] using h

private theorem scalarType_not_record (tys : List EntityType) (p : List String) (rty : Cedar.Validation.RecordType) :
    scalarType tys p ≠ .ok (.record rty) := by
  intro h
  unfold scalarType at h
  repeat' split at h
  all_goals cases h

private theorem mapM_map_eq {ε α β γ : Type} (f : α → Except ε β) (g : β → γ) (k : α → γ)
    (hf : ∀ a b, f a = .ok b → g b = k a) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → r.map g = l.map k := by
  intro l
  induction l with
  | nil => intro r h; simp [pure, Except.pure] at h; subst h; rfl
  | cons a rest ih =>
    intro r h
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hbs, h⟩ := bind_ok h
    cases h
    simp only [List.map_cons, hf a b hb, ih bs hbs]

private theorem cedarType_record (tys : List EntityType) (ty : Ty) (rty : Cedar.Validation.RecordType)
    (h : cedarType tys ty = .ok (.record rty)) :
    ∃ fs b fields, ty = .record fs b ∧ rty = Cedar.Data.Map.make fields ∧ fields.map (·.1) = fs.map (·.1) := by
  cases ty with
  | path p => rw [cedarType] at h; exact absurd h (scalarType_not_record tys p rty)
  | set elem =>
    rw [cedarType] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h
  | record fs b =>
    rw [cedarType] at h
    obtain ⟨fields, hf, h⟩ := bind_ok h
    split at h
    · cases h
    · cases h
      refine ⟨fs, b, fields, rfl, rfl, ?_⟩
      have := mapM_map_eq _ Prod.fst (fun x : { x // x ∈ fs } => x.val.1) ?_ _ _ hf
      · rw [this]
        have hv := congrArg (List.map Prod.fst) (List.attach_map_subtype_val fs)
        rw [List.map_map] at hv
        exact hv
      intro ⟨⟨name, optional, ty⟩, hm⟩ y hy
      obtain ⟨t, _, hy⟩ := bind_ok hy
      cases hy
      rfl

private theorem entityEntry_attrs (tys : List EntityType) (wp : List String) (hm : Bool) (e : Entity)
    (entry : Cedar.Validation.EntitySchemaEntry) (cols : List String)
    (h : entityEntry tys wp hm e = .ok (entry, cols)) :
    ∃ se, entry = .standard se ∧
      ((e.shape = none ∧ se.attrs = Cedar.Data.Map.empty) ∨
        ∃ fs b fields, e.shape = some (.record fs b) ∧ se.attrs = Cedar.Data.Map.make fields ∧
          fields.map (·.1) = fs.map (·.1)) := by
  unfold entityEntry at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try (cases h; done)
  all_goals
    cases h
    refine ⟨_, rfl, ?_⟩
    first
      | exact .inl ⟨‹e.shape = none›, rfl⟩
      | (obtain ⟨fs, b, fields, rfl, rfl, hf⟩ :=
           cedarType_record tys _ _ (mapError_ok ‹Except.mapError _ (cedarType tys _) = _›)
         exact .inr ⟨fs, b, fields, ‹_›, rfl, hf⟩)

private theorem collectCommons_nonTables (doc : Document) (ctx : Ctx) (h : collectCommons doc = .ok ctx) :
    ctx.nonTables = [] ∧ ctx.tables = [] := by
  unfold collectCommons at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  refine forIn_ok_prefix (fun _ (c : Ctx) => c.nonTables = [] ∧ c.tables = []) _ doc [] _ _ ?_ ⟨rfl, rfl⟩ hr
  intro ns _ _ c s hc hs
  obtain ⟨c', hc', hs⟩ := bind_ok hs
  cases hs
  refine ⟨_, rfl, ?_⟩
  refine forIn_ok_prefix (fun _ (c : Ctx) => c.nonTables = [] ∧ c.tables = []) _ ns.decls [] c _ ?_ hc hc'
  intro d _ _ c s hc hs
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
  repeat' split at hs
  all_goals try (cases hs; done)
  all_goals
    cases hs
    exact ⟨_, rfl, hc⟩

/-- The columns a schema value lays out for a table are the attributes of the table's entity type: for every table
    the schema lays out (the columns are those of the first entry of `tables` for that table), the type environment
    has a standard entry for the table's type, and a name is one of the columns exactly when that entry declares an
    attribute of that name. -/
def ColumnsAreAttributes (s : Authz.Schema) : Prop :=
  ∀ ty cols, (s.tables.find? (·.1 == ty)).map (·.2) = some cols →
    ∃ entry, s.types.ets.find? ty = some (.standard entry) ∧
      ∀ c, c ∈ cols ↔ ∃ q, entry.attrs.find? c = some q

/-- A schema the actual `elaborate` returns satisfies `ColumnsAreAttributes`. -/
theorem elaborate_columns (doc : Document) (schema : Authz.Schema) (h : elaborate doc = .ok schema) :
    ColumnsAreAttributes schema := by
  unfold elaborate at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨c0, h0, h⟩ := bind_ok h
  obtain ⟨ctx, h1, h⟩ := bind_ok h
  obtain ⟨actions, _, h⟩ := bind_ok h
  obtain ⟨⟨types, parents, memberships⟩, hts, h⟩ := bind_ok h
  obtain ⟨constraints, _, h⟩ := bind_ok h
  obtain ⟨attachments, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  obtain ⟨⟨hnodup, _⟩, hfrom⟩ := collectEntities_collected doc c0 ctx h1 (collectCommons_nonTables doc c0 h0).2
    (collectCommons_nonTables doc c0 h0).1
  obtain ⟨tys, wp, ets, hmap, H1, H2⟩ := typeSchema_entries doc ctx actions types parents memberships hts
  unfold ColumnsAreAttributes
  intro ty cols hfind
  dsimp only at hfind
  rw [List.find?_map] at hfind
  cases hft : ctx.tables.find? ((fun x => x.1 == ty) ∘ fun t => (t.ty, t.columns)) with
  | none => rw [hft] at hfind; cases hfind
  | some t =>
    rw [hft] at hfind
    simp only [Option.map_some, Option.some.injEq] at hfind
    subst hfind
    have htm := List.mem_of_find?_eq_some hft
    have hty : t.ty = ty := by simpa using List.find?_some hft
    obtain ⟨ns, hns, e, hd, name, hname, htn, hext, c, pos, hcols⟩ := hfrom t htm
    have noExternal : ∀ e' : Entity, e' = e → e'.annotations.any (·.key == "external") = true → False := by
      intro e' he hany
      subst he
      obtain ⟨a, ha, hk⟩ := List.any_eq_true.mp hany
      have hm : a ∈ e'.annotations.filter (·.key == "external") := List.mem_filter.mpr ⟨ha, hk⟩
      rw [hext] at hm
      cases hm
    obtain ⟨ys, ⟨hpath, _, hD2⟩, hsub⟩ := H2 ns hns
    obtain ⟨ys', hE, hsub'⟩ := hD2 _ hd
    have hE : EntityEntries tys wp e ys' := hE
    rcases hE with ⟨hany, _⟩ | ⟨_, items, entry, pcols, hitems, hentry, hiff⟩
    · exact (noExternal e rfl hany).elim
    have hty' : ty = ⟨name, []⟩ := by rw [← hty, htn, hpath]
    have hmem : (ty, entry) ∈ ets := hsub _ (hsub' _ ((hiff _).mpr ⟨name, hname, by rw [hty']⟩))
    have hdecl : ty ∈ declTypes ns.path (.entity e) := by
      rw [hty', hpath]; exact List.mem_map.mpr ⟨name, hname, rfl⟩
    have huniq : ∀ entry', (ty, entry') ∈ ets → entry' = entry := by
      intro entry' hm'
      obtain ⟨ns', hns', ys2, ⟨hpath', hD1', _⟩, hz⟩ := H1 _ hm'
      obtain ⟨d', hd', ys3, hDd', hz3⟩ := hD1' _ hz
      cases d' with
      | typeAlias _ => exact hDd'.elim
      | action _ => cases (show ys3 = [] from hDd'); cases hz3
      | entity e' =>
        have hE' : EntityEntries tys wp e' ys3 := hDd'
        have key : ∀ n' ∈ e'.names, ty = ⟨n', []⟩ → e' = e := by
          intro n' hn' hty2
          have hdd := docTypes_unique hnodup hns hd hdecl hns' hd'
            (by rw [hty2, hpath']; exact List.mem_map.mpr ⟨n', hn', rfl⟩)
          cases hdd; rfl
        rcases hE' with ⟨hany', hall⟩ | ⟨_, items', entry'', pcols', hitems', hentry', hiff'⟩
        · obtain ⟨n', hn', hzeq⟩ := hall _ hz3
          exact (noExternal e' (key n' hn' (congrArg Prod.fst hzeq)) hany').elim
        · obtain ⟨n', hn', hzeq⟩ := (hiff' _).mp hz3
          obtain rfl := key n' hn' (congrArg Prod.fst hzeq)
          rw [hitems] at hitems'; cases hitems'
          rw [hentry] at hentry'; cases hentry'
          exact congrArg Prod.snd hzeq
    have hfound : (Cedar.Data.Map.make ets).find? ty = some entry := by
      obtain ⟨v', hv'⟩ := make_find?_of_mem hmem
      rw [hv', huniq v' (make_find?_mem hv')]
    obtain ⟨se, rfl, hshape⟩ := entityEntry_attrs _ _ _ _ _ _ hentry
    refine ⟨se, by rw [hmap]; exact hfound, fun col => ?_⟩
    rcases hshape with ⟨hnone, hattrs⟩ | ⟨fs, b, fields, hrec, hattrs, hfields⟩
    · rw [hnone] at hcols
      rw [columnsOfShape_none _ _ _ _ hcols, hattrs]
      simp
    · rw [hrec] at hcols
      rw [columnsOfShape_record _ _ _ _ _ _ hcols, hattrs, ← hfields]
      constructor
      · intro hc
        obtain ⟨⟨k, q⟩, hkq, rfl⟩ := List.mem_map.mp hc
        exact make_find?_of_mem hkq
      · rintro ⟨q, hq⟩
        exact List.mem_map.mpr ⟨_, make_find?_mem hq, rfl⟩

/-- A schema the actual `parse` returns for a schema text satisfies `ColumnsAreAttributes`: the columns it lays out
    for a table are exactly the attributes its type environment declares for the table's entity type. -/
theorem parse_columns (s : String) (schema : Authz.Schema) (h : parse s = .ok schema) :
    ColumnsAreAttributes schema := by
  unfold parse at h
  obtain ⟨doc, _, h⟩ := bind_ok h
  exact elaborate_columns doc schema h

/-! ## Parsing and elaboration in stages

`parseDocumentChars` and `elaborate` are sequences of stages. The two theorems below put the results of the stages
together: if each stage, applied to the result of the stage before it, returns its value, the whole function returns
the last value. The definitions `collectTables` and `elaborateWith` name two runs of consecutive stages of `elaborate`
so that the theorems can refer to them; `elaborate` itself is not defined through them. The theorems are used where
the stages are evaluated one at a time on a concrete document (`Nyxis.Internal.PostgresShapeBuild`). They say nothing
about what any stage returns. -/

/-- The stages of `elaborate` that collect the common types, the tables and the named destinations. -/
def collectTables (doc : Document) : Except CedarLex.Error Ctx := do
  collectEntities doc (← collectCommons doc)

/-- The stages of `elaborate` after the actions are collected. -/
def elaborateWith (doc : Document) (ctx : Ctx) (actions : List Authz.ActionDecl) :
    Except CedarLex.Error Authz.Schema := do
  let (types, parents, memberships) ← typeSchema doc ctx actions
  let constraints ← collectConstraints doc ctx actions types.ets
  let attachments ← collectAttachments ctx types.ets
  checkExternalColumns actions types.ets
  return { tables := ctx.tables.map (fun t => (t.ty, t.columns)), actions, types, parents, memberships, constraints,
           attachments, destinations := ctx.destinations.map fun (name, decl, _) => (name, decl) }

/-- If the actual lexer returns `toks` for the characters and the actual parser, run on `toks` to the end, returns
    `doc`, then the actual `parseDocumentChars` returns `doc` for the characters. -/
theorem parseDocumentChars_of_stages (cs : List Char) (toks : List Tok) (doc : Document)
    (hToks : tokenizeChars cs = .ok toks)
    (hDoc : runToEnd parseDocument toks (endPosChars cs) "document" = .ok doc) :
    parseDocumentChars cs = .ok doc := by
  unfold parseDocumentChars
  simp only [hToks, bind, Except.bind]
  exact hDoc

/-- If the stages of the actual `elaborate` return, in order, no error for the placement of defaults, `ctx` for the
    tables, `actions` for the actions and `schema` for the rest, then the actual `elaborate` returns `schema`. -/
theorem elaborate_of_stages (doc : Document) (ctx : Ctx) (actions : List Authz.ActionDecl) (schema : Authz.Schema)
    (hPlacement : checkDefaultPlacement doc = .ok ())
    (hCtx : collectTables doc = .ok ctx)
    (hActions : collectActions doc ctx = .ok actions)
    (hSchema : elaborateWith doc ctx actions = .ok schema) :
    elaborate doc = .ok schema := by
  unfold collectTables at hCtx
  unfold elaborateWith at hSchema
  unfold elaborate
  cases hc : collectCommons doc with
  | error e => simp [hc, bind, Except.bind] at hCtx
  | ok c0 =>
    simp only [hc, bind, Except.bind] at hCtx
    simp only [hPlacement, hCtx, hActions, bind, Except.bind]
    exact hSchema

/-! ## What a destination declaration may hold

`collectEntities` refuses an entity declaration that carries `@external`, names at least one type (the check runs once
for each name), and is an enum or has tags, parents or attributes written in place. The theorems below state that for
every such declaration that names at least one type, in every document the elaboration accepts.
`Nyxis.Internal.PostgresShape.compile_supported` uses them: the storage shape passes over such a declaration, so what
it may hold comes from here. They say nothing about the name of such a declaration, and nothing else about the
parser. -/

/-- What `collectEntities` requires of an entity declaration that carries `@external`: it is not an enum, it has no
    tags and no parents, its shape is not a set, and a record written in place as its shape has no attribute. A shape
    written as a name (a common type) is not excluded by this. -/
def DestinationDecl (e : Entity) : Prop :=
  e.enum = none ∧ e.tags = none ∧ e.parents = [] ∧ (∀ t, e.shape ≠ some (.set t)) ∧
    ∀ attrs d, e.shape = some (.record attrs d) → attrs = []

private theorem destination_of {c : Ctx} {ns : List String} {e : Entity} {cols : List Column}
    (henum : ¬e.enum.isSome = true) (hcols : columnsOfShape c ns e.pos e.shape = .ok cols)
    (hempty : (cols.isEmpty && e.parents.isEmpty && e.tags.isNone) = true) : DestinationDecl e := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hempty
  obtain ⟨⟨hc, hp⟩, ht⟩ := hempty
  subst hc
  refine ⟨?_, ht, hp, ?_, ?_⟩
  · cases he : e.enum with
    | none => rfl
    | some x => simp [he] at henum
  · intro t ht
    rw [ht] at hcols
    simp [columnsOfShape] at hcols
  · intro attrs d hs
    rw [hs] at hcols
    have := columnsOfShape_record _ _ _ _ _ _ hcols
    exact List.map_eq_nil_iff.mp this.symm

/-- If the actual `collectEntities` returns for a document, every entity declaration of the document that carries
    `@external` and names at least one type is a `DestinationDecl`. -/
theorem collectEntities_destinations (doc : Document) (ctx ctx' : Ctx)
    (h : collectEntities doc ctx = .ok ctx') :
    ∀ ns ∈ doc, ∀ e, Decl.entity e ∈ ns.decls → e.annotations.filter (·.key == "external") ≠ [] →
      e.names ≠ [] → DestinationDecl e := by
  unfold collectEntities at h
  obtain ⟨r, hr, -⟩ := bind_ok h
  intro ns hns e he
  refine forIn_ok_all (fun (ns : Namespace) => ∀ e, Decl.entity e ∈ ns.decls →
    e.annotations.filter (·.key == "external") ≠ [] → e.names ≠ [] → DestinationDecl e) _ ?_ doc ctx r hr ns hns e he
  intro ns c s hs
  try dsimp only at hs
  obtain ⟨c', hc', hs⟩ := bind_ok hs
  cases hs
  refine ⟨fun e he => ?_, _, rfl⟩
  refine forIn_ok_all (fun (d : Decl) => ∀ e, d = Decl.entity e →
    e.annotations.filter (·.key == "external") ≠ [] → e.names ≠ [] → DestinationDecl e) _ ?_ ns.decls c c' hc'
    _ he e rfl
  intro d c s hs
  try dsimp only at hs
  split at hs
  · rename_i e
    split at hs
    · obtain ⟨_, ht, _⟩ := bind_ok hs
      cases ht
    · obtain ⟨attachment, hatt, hs⟩ := bind_ok hs
      split at hs
      all_goals obtain ⟨external, hext, hs⟩ := bind_ok hs
      case h_3 => cases hext
      case h_1 hnil hx =>
        obtain ⟨c', _, hs⟩ := bind_ok hs
        cases hs
        refine ⟨fun e' he' hne _ => ?_, _, rfl⟩
        cases he'
        exact absurd hnil hne
      case h_2 a hone hx =>
        obtain ⟨c', hc', hs⟩ := bind_ok hs
        cases hs
        refine ⟨fun e' he' _ hnames => ?_, _, rfl⟩
        cases he'
        obtain ⟨name, hname⟩ := List.exists_mem_of_ne_nil _ hnames
        cases hp : parseExternal a.value a.pos with
        | error err => simp [hp, Functor.map, Except.map] at hext
        | ok decl =>
          simp only [hp, Functor.map, Except.map] at hext
          cases hext
          refine forIn_ok_all (fun (_ : String) => DestinationDecl e) _ ?_ e.names c c' hc' name hname
          intro name c s hs
          simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hs
          repeat' split at hs
          all_goals try (cases hs; done)
          all_goals
            cases hs
            exact ⟨destination_of ‹¬e.enum.isSome = true› ‹columnsOfShape _ _ _ _ = Except.ok _›
              ‹(_ && _ && _) = true›, _, rfl⟩
  · cases hs
    rename_i hno
    exact ⟨fun e he => (hno e he).elim, _, rfl⟩

/-- If the actual `elaborate` returns for a document, every entity declaration of the document that carries
    `@external` and names at least one type is a `DestinationDecl`. -/
theorem elaborate_destinations (doc : Document) (schema : Authz.Schema) (h : elaborate doc = .ok schema) :
    ∀ ns ∈ doc, ∀ e, Decl.entity e ∈ ns.decls → e.annotations.filter (·.key == "external") ≠ [] →
      e.names ≠ [] → DestinationDecl e := by
  unfold elaborate at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨c0, _, h⟩ := bind_ok h
  obtain ⟨c1, h1, _⟩ := bind_ok h
  exact collectEntities_destinations doc c0 c1 h1

end Nyxis.CedarSchema
