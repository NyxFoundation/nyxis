import Nyxis.Build
import Nyxis.Internal.PostgresShape

/-! Internal build-time metadata. Imported only after the application's final audit. -/
namespace Nyxis.Internal.PostgresShapeBuild
open Lean Elab Command

deriving instance ToExpr for PostgresShape.ScalarType
deriving instance ToExpr for PostgresShape.CellType
deriving instance ToExpr for PostgresShape.Attribute

deriving instance ToExpr for CedarLex.Pos
deriving instance ToExpr for CedarLex.Token
deriving instance ToExpr for CedarLex.Tok
deriving instance ToExpr for CedarSchema.Annotation
deriving instance ToExpr for CedarSchema.Ty
deriving instance ToExpr for CedarSchema.Entity
deriving instance ToExpr for CedarSchema.Action
deriving instance ToExpr for CedarSchema.TypeAlias
deriving instance ToExpr for CedarSchema.Decl
deriving instance ToExpr for CedarSchema.Namespace

/-- A declared default as an expression. `CedarSchema.defaultValue` returns only Bool, Long and String values; any
    value that is not a primitive is refused here, so the command fails rather than embed something else. -/
private def defaultExpr : Cedar.Spec.Value → Except String Expr
  | .prim p => .ok (mkApp (mkConst ``Cedar.Spec.Value.prim) (toExpr p))
  | _ => .error "a declared default that is not a Bool, Long or String value cannot be embedded"

/-- A list of expressions of type `type` as a list expression. -/
private def listExpr (type : Expr) (items : List Expr) : Expr :=
  items.foldr (fun item rest => mkApp3 (mkConst ``List.cons [0]) type item rest) (mkApp (mkConst ``List.nil [0]) type)

/-- The collected tables and destinations as an expression. -/
private def ctxExpr (ctx : CedarSchema.Ctx) : Except String Expr := do
  let valueType := mkConst ``Cedar.Spec.Value
  let defaultType := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) valueType
  let tables ← ctx.tables.mapM fun t => do
    let defaults ← t.defaults.mapM fun (column, value) => do
      return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) valueType (toExpr column) (← defaultExpr value)
    return mkApp5 (mkConst ``CedarSchema.TableInfo.mk) (toExpr t.ty) (toExpr t.columns) (toExpr t.pos)
      (toExpr t.attachment) (listExpr defaultType defaults)
  return mkApp4 (mkConst ``CedarSchema.Ctx.mk) (listExpr (mkConst ``CedarSchema.TableInfo) tables)
    (toExpr ctx.nonTables) (toExpr ctx.commons) (toExpr ctx.destinations)

/-- `nyxis_postgres_shape name from "path/to/schema.cedarschema"` — reads the schema at build time, defines
    `name : PostgresShape.Shape` as the shape `PostgresShape.compileChars` returns for its characters, and adds the
    theorem `name.compiled : PostgresShape.compileChars <the characters of the file> = .ok name`.

    The kernel accepts the theorem only by evaluating the actual functions on the embedded characters. The evaluation
    is split into seven theorems `name.compiled_tokens`, `name.compiled_document`, `name.compiled_placement`,
    `name.compiled_tables`, `name.compiled_actions`, `name.compiled_schema` and `name.compiled_shape`, one per stage
    (the lexer; the parser; the stages of `CedarSchema.elaborate`; `PostgresShape.compileWith`). Each states that the
    actual function of the stage, applied to the embedded results of the earlier stages it takes, returns the embedded
    result of this stage, and each proof is `Eq.refl`. `name.compiled` puts them together with
    `PostgresShape.compileChars_of_stages`, `CedarSchema.parseDocumentChars_of_stages` and
    `CedarSchema.elaborate_of_stages`. The intermediate results the command embeds are not trusted: a wrong one makes
    the kernel reject the stage that should return it. The split is only for memory: each theorem is checked on its
    own, and the peak measured with the split is about that of the largest stage.

    That the embedded characters are those of the file is this command's reading of the file and is not part of the
    theorem. The kernel's evaluation takes time and memory that grow with the schema text. -/
syntax "nyxis_postgres_shape " ident " from " str : command
elab_rules : command
  | `(nyxis_postgres_shape $id:ident from $path:str) => do
    let (file, contents) ← Nyxis.Build.readRelative path "PostgreSQL shape"
    let chars := contents.toList
    let fail {α : Type} (e : String) : CommandElabM α := throwErrorAt path "nyxis: {file}: {e}"
    let stage {α : Type} (value : Except CedarLex.Error α) : CommandElabM α :=
      match value with
      | .ok a => pure a
      | .error _ => fail "Invalid Cedar shape source"
    let shape ← match PostgresShape.compileChars chars with
      | .ok shape => pure shape
      | .error e => fail e
    let toks ← stage (CedarSchema.tokenizeChars chars)
    let doc ← stage (CedarLex.runToEnd CedarSchema.parseDocument toks (CedarLex.endPosChars chars) "document")
    let ctx ← stage (CedarSchema.collectTables doc)
    let actions ← stage (CedarSchema.collectActions doc ctx)
    let schema ← stage (CedarSchema.elaborateWith doc ctx actions)
    let shapeType := ToExpr.toTypeExpr (α := PostgresShape.Shape)
    Nyxis.Build.defineValue id shapeType (toExpr shape) s!"PostgreSQL shape compiled from {path.getString}."
    let declName := (← getCurrNamespace) ++ id.getId
    let charsE := toExpr chars
    let toksE := toExpr toks
    let docE := toExpr doc
    let ctxE ← match ctxExpr ctx with
      | .ok e => pure e
      | .error e => fail e
    let actionsE := toExpr actions
    let schemaE := toExpr schema
    let shapeE := mkConst declName
    let errorType := mkConst ``CedarLex.Error
    let stringType := mkConst ``String
    let toksType := ToExpr.toTypeExpr (α := List CedarLex.Tok)
    let docType := ToExpr.toTypeExpr (α := CedarSchema.Document)
    let ctxType := mkConst ``CedarSchema.Ctx
    let actionsType := ToExpr.toTypeExpr (α := List Authz.ActionDecl)
    let schemaType := mkConst ``Authz.Schema
    let unitType := mkConst ``Unit
    -- `lhs = Except.ok value` in `Except ε α`, proved by `Eq.refl`: the kernel evaluates `lhs`.
    let evaluated (suffix : Name) (ε α lhs value : Expr) : CommandElabM Expr := do
      let resultType := mkApp2 (mkConst ``Except [0, 0]) ε α
      let result := mkApp3 (mkConst ``Except.ok [0, 0]) ε α value
      let name := declName ++ suffix
      -- The kernel's recursion over the embedded list of characters is as deep as the list is long.
      liftCoreM <| withOptions (fun o => maxRecDepth.set o (max (maxRecDepth.get o) (2 * chars.length + 1000))) <|
        addDecl <| Declaration.thmDecl
          { name, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) resultType lhs result
            value := mkApp2 (mkConst ``Eq.refl [1]) resultType result }
      addDocStringCore name
        s!"One stage of the evaluation behind `{id.getId}.compiled`, checked by the kernel's evaluation."
      return mkConst name
    let hToks ← evaluated `compiled_tokens errorType toksType
      (mkApp (mkConst ``CedarSchema.tokenizeChars) charsE) toksE
    let hDoc ← evaluated `compiled_document errorType docType
      (mkApp5 (mkConst ``CedarLex.runToEnd) docType (mkConst ``CedarSchema.parseDocument) toksE
        (mkApp (mkConst ``CedarLex.endPosChars) charsE) (toExpr "document")) docE
    let hPlacement ← evaluated `compiled_placement errorType unitType
      (mkApp (mkConst ``CedarSchema.checkDefaultPlacement) docE) (mkConst ``Unit.unit)
    let hCtx ← evaluated `compiled_tables errorType ctxType (mkApp (mkConst ``CedarSchema.collectTables) docE) ctxE
    let hActions ← evaluated `compiled_actions errorType actionsType
      (mkApp2 (mkConst ``CedarSchema.collectActions) docE ctxE) actionsE
    let hSchema ← evaluated `compiled_schema errorType schemaType
      (mkApp3 (mkConst ``CedarSchema.elaborateWith) docE ctxE actionsE) schemaE
    let hShape ← evaluated `compiled_shape stringType shapeType
      (mkApp2 (mkConst ``PostgresShape.compileWith) docE schemaE) shapeE
    let resultType := mkApp2 (mkConst ``Except [0, 0]) stringType shapeType
    let theoremName := declName ++ `compiled
    liftCoreM <| withOptions (fun o => maxRecDepth.set o (max (maxRecDepth.get o) (2 * chars.length + 1000))) <|
      addDecl <| Declaration.thmDecl
        { name := theoremName
          levelParams := []
          type := mkApp3 (mkConst ``Eq [1]) resultType (mkApp (mkConst ``PostgresShape.compileChars) charsE)
            (mkApp3 (mkConst ``Except.ok [0, 0]) stringType shapeType shapeE)
          value := mkApp7 (mkConst ``PostgresShape.compileChars_of_stages) charsE docE schemaE shapeE
            (mkApp5 (mkConst ``CedarSchema.parseDocumentChars_of_stages) charsE toksE docE hToks hDoc)
            (mkApp8 (mkConst ``CedarSchema.elaborate_of_stages) docE ctxE actionsE schemaE hPlacement hCtx hActions
              hSchema)
            hShape }
    addDocStringCore theoremName
      s!"`{id.getId}` is what `PostgresShape.compileChars` returns for the embedded characters of {path.getString}."

end Nyxis.Internal.PostgresShapeBuild
