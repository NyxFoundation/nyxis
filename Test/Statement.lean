import Lean
import Nyxis.Runtime
import Nyxis.Approved

/-!
# Test.Statement — the shape of the main theorem's statement

Checks with `lake build` that the authorization safety theorem is written so that it can be read item by item against
its plain-language reading. If the statement drifts from this shape, the build fails.

- The conclusion of `Nyxis.Runtime.authorization_safety` and of `Nyxis.Approved.authorization_safety` is the one
  structure `Nyxis.Runtime.AuthorizationSafety` applied to arguments, and the statement writes out no chain of
  conjunctions.
- That structure is a proposition with exactly nine fields, in the order (1)–(9); each field carries a comment (its
  reading) that starts with its number `(k)`.
- "The principal and the server-generated values are the request's, and the record is within the legitimate
  permissions" is defined once for each kind of record (`Legitimate` for DB operations, `LegitimateExternal` for
  external effects), and the fields use those names instead of spelling out the equalities and the decision.
- Each field's formal claim fits in three source lines of at most 120 characters.

An application checks the first item for its own theorem where it audits its axioms (its `Main.lean`).
-/

namespace Test.Statement

open Lean Elab Command

/-- The structure every authorization safety theorem concludes with. -/
def conclusion : Name := ``Nyxis.Runtime.AuthorizationSafety

/-- The source file that declares `conclusion` (relative to the package root, where `lake` runs). -/
def source : System.FilePath := "Nyxis/Runtime.lean"

/-- The number of properties, (1)–(9). -/
def fieldCount : Nat := 9

/-- The most source lines one field's formal claim may take, and the most characters per line. -/
def maxLines : Nat := 3
def maxColumns : Nat := 120

/-- The named predicates the fields must use. -/
def predicates : List Name := [``Nyxis.Runtime.Legitimate, ``Nyxis.Runtime.LegitimateExternal]

/-- What those predicates name; a field that mentions one of these directly spells the predicate out again. -/
def spelledOut : List Name :=
  [``Nyxis.Authz.Authorized, ``Nyxis.Authz.ExternalAuthorized,
   ``Nyxis.Authz.Issued.principal, ``Nyxis.Authz.Issued.generated,
   ``Nyxis.Authz.External.principal, ``Nyxis.Authz.External.generated]

/-- `#assert_safety_statement c` — error unless the conclusion of the theorem `c` is `conclusion` applied to arguments
    and its statement mentions no conjunction. -/
elab "#assert_safety_statement " id:ident : command => do
  let n ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo id)
  let type := (← getConstInfo n).type
  unless type.getForallBody.getAppFn.isConstOf conclusion do
    throwError "{n} must conclude with {conclusion} applied to arguments"
  if type.getUsedConstants.contains ``And then
    throwError "the statement of {n} writes out a conjunction; state it with {conclusion} alone"
  logInfo m!"{n} concludes with {conclusion}"

/-- Whether a source line (if any) still belongs to the claim that started above it: it is neither blank nor the start
    of the next comment. -/
def continues : Option String → Bool
  | none => false
  | some line =>
    let text := line.dropWhile Char.isWhitespace
    !text.isEmpty && !text.startsWith "/-"

/-- `#assert_safety_structure` — error unless `conclusion` has the shape described in this file's header. -/
elab "#assert_safety_structure" : command => do
  let env ← getEnv
  let some info := getStructureInfo? env conclusion
    | throwError "{conclusion} is not a structure"
  let .inductInfo ind ← getConstInfo conclusion
    | throwError "{conclusion} is not a structure"
  unless ind.type.getForallBody == .sort .zero do
    throwError "{conclusion} must be a proposition"
  let fields := info.fieldNames
  unless fields.size == fieldCount do
    throwError "{conclusion} must have exactly {fieldCount} fields, but has {fields.size}"
  -- The fields use the named predicates and do not spell them out.
  let used := (← getConstInfo (conclusion ++ `mk)).type.getUsedConstants
  for p in predicates do
    unless used.contains p do
      throwError "no field of {conclusion} uses {p}"
    let .defnInfo d ← getConstInfo p
      | throwError "{p} must be a definition"
    unless spelledOut.any d.value.getUsedConstants.contains do
      throwError "{p} no longer states the principal, the generated values and the decision"
  for c in spelledOut do
    if used.contains c then
      throwError "a field of {conclusion} mentions {c} directly; state it with {predicates}"
  let lines := (← IO.FS.readFile source).splitOn "\n" |>.toArray
  for h : k in [0:fields.size] do
    let field := conclusion ++ fields[k]
    -- The reading sits on the field and starts with its number.
    let some doc ← findDocString? env field
      | throwError "field {fields[k]} of {conclusion} has no comment"
    unless (doc.dropWhile Char.isWhitespace).startsWith s!"({k + 1}) " do
      throwError "the comment of field {fields[k]} must start with ({k + 1})"
    -- The formal claim is short: it runs from the line of the field's name up to the next comment or blank line.
    let some ranges ← findDeclarationRanges? field
      | throwError "field {fields[k]} of {conclusion} has no source range"
    let first := ranges.selectionRange.pos.line
    let mut last := first
    while continues (lines[last]?) do
      last := last + 1
    unless last + 1 - first ≤ maxLines do
      throwError "the claim of field {fields[k]} takes {last + 1 - first} lines (at most {maxLines})"
    for l in [first:last + 1] do
      let some text := lines[l - 1]?
        | throwError "{source} has no line {l}"
      unless text.length ≤ maxColumns do
        throwError "{source}:{l} is {text.length} characters long (at most {maxColumns})"
    unless ((lines[first - 1]?.getD "").dropWhile Char.isWhitespace).startsWith s!"{fields[k]} :" do
      throwError "{source}:{first} is not where field {fields[k]} is declared; rebuild after editing {source}"
  logInfo m!"{conclusion} has {fields.size} fields, each with its numbered reading and a claim of at most {maxLines} lines"

#assert_safety_structure
#assert_safety_statement Nyxis.Runtime.authorization_safety
#assert_safety_statement Nyxis.Approved.authorization_safety

end Test.Statement
