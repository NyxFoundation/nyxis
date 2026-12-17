import Nyxis.CedarSchema
import Nyxis.Internal.PostgresValue

/-! Row checks by the column types and required attributes derived from the approved sources (Assumption 1; what a
successful check says about the cells is proved after the checks).
The shape is a separate value from `Authz.Schema`; `validateSchema` requires its tables, column names and column types
to be those of the schema value and its type environment (`validateSchema_success`). Column
types correspond to scalars (`Bool` / `Long` / `String` / entity references / the extension types `decimal` / `datetime`
/ `duration`), sets of scalars `Set<…>`, and records with scalar attributes `{ … }`. Unsupported Cedar forms are
rejected (`compile_supported`): namespaces and common types anywhere in the document, and, for the entity declarations
that are laid out as tables, tags, enums, nested sets or records, `ipaddr`, and a name that is a built-in type name.
An entity declaration that carries `@external` is not a table and is passed over here: `CedarSchema.elaborate` refuses
it, if it names at least one type, when it is an enum or has tags, parents or attributes written in place
(`CedarSchema.elaborate_destinations`), and its
name is not compared with the built-in type names. Entity parents (`entity T in [P]` and `@parents`) do not change the
column storage format (ancestors are determined at decision time from the values of the columns pointing to parents),
so they are accepted, deferring to the check of the approved sources (`CedarSchema.elaborate`). No SQL is executed. The
PostgreSQL connection layer checks the fetched rows with `validateStore` before the decision and the proposed values
with `validateOperation` before the statements of the operations are issued (`PostgresRun.prepare`, `runStaged`;
`PostgresRun.StagedFailure.check`); a migration checks the existing rows of the tables of
`Migrate.checkedTables` with `validateRow`.
-/
namespace Nyxis.Internal.PostgresShape
open Nyxis Db Cedar.Spec

/-- The type of a scalar column. Also used for set elements and record attributes. -/
inductive ScalarType where
  | bool | int | string | decimal | datetime | duration | entity (ty : EntityType)
  deriving Repr, DecidableEq

/-- A column type: a scalar, a set of scalars, or a record with scalar attributes (name, whether optional, type). -/
inductive CellType where
  | scalar (ty : ScalarType)
  | set (elem : ScalarType)
  | record (fields : List (Column × Bool × ScalarType))
  deriving Repr, DecidableEq

structure Attribute where
  name : Column
  optional : Bool
  ty : CellType
  deriving Repr, DecidableEq

abbrev Shape := List (Table × List Attribute)
private def invalid : Except String α := .error "Unsupported PostgreSQL shape or invalid row"

/-- The Cedar extension types that can be stored as columns (may be qualified with `__cedar::`). -/
def extensionTypes : List (String × ScalarType) :=
  [("decimal", .decimal), ("datetime", .datetime), ("duration", .duration)]

/-- Built-in type names that cannot be used as names of the entity types laid out as tables (the name of a declaration
    that carries `@external` is not compared with them). -/
def builtinTypeNames : List String := ["Bool", "Long", "String", "decimal", "datetime", "duration", "ipaddr"]

private def scalarType (schema : Authz.Schema) (ty : CedarSchema.Ty) : Except String ScalarType :=
  match ty with
  | .path ["Bool"] => .ok .bool
  | .path ["Long"] => .ok .int
  | .path ["String"] => .ok .string
  | .path ["__cedar", name] =>
    match extensionTypes.lookup name with
    | some t => .ok t
    | none => invalid
  | .path [name] =>
    match extensionTypes.lookup name with
    | some t => .ok t
    | none =>
      let table : Table := ⟨name, []⟩
      if schema.tables.any (·.1 == table) then .ok (.entity table) else invalid
  | _ => invalid

private def cellType (schema : Authz.Schema) (ty : CedarSchema.Ty) : Except String CellType :=
  match ty with
  | .set elem => .set <$> scalarType schema elem
  | .record attrs _ => do
    let fields ← attrs.mapM fun (name, optional, t) => do
      if name.toList.contains '\x00' then invalid
      return (name, optional, ← scalarType schema t)
    unless (fields.map (·.1)).eraseDups == fields.map (·.1) do invalid
    return .record fields
  | ty => .scalar <$> scalarType schema ty

private def acceptsScalar (ty : ScalarType) (value : Value) : Bool :=
  match ty, value with
  | .bool, .prim (.bool _) => true
  | .int, .prim (.int _) => true
  | .string, .prim (.string _) => true
  | .decimal, .ext (.decimal _) => true
  | .datetime, .ext (.datetime _) => true
  | .duration, .ext (.duration _) => true
  | .entity expected, .prim (.entityUID uid) => uid.ty == expected
  | _, _ => false

/-- For a set, each element matches the element type. For a record, each supplied attribute matches the declared
attribute's type, and all non-optional attributes are present. -/
private def acceptsCell (ty : CellType) (value : Value) : Bool :=
  match ty, value with
  | .scalar t, v => acceptsScalar t v
  | .set elem, .set s => s.toList.all (acceptsScalar elem)
  | .record fields, .record m =>
    m.toList.all (fun (k, v) =>
      match fields.find? (·.1 == k) with
      | some (_, _, t) => acceptsScalar t v
      | none => false) &&
    fields.all (fun (k, optional, _) => optional || m.contains k)
  | _, _ => false

/-- Each supplied cell matches the declared column, type and storage format. Existence of referenced rows is not
checked. -/
private def validateCells (shape : Shape) (table : Table) (row : Row) : Except String (List Attribute) := do
  let [(_, attrs)] := shape.filter (·.1 == table) | invalid
  unless (attrs.map (·.name)).eraseDups == attrs.map (·.name) do invalid
  for (column, value) in row.toList do
    let some attr := attrs.find? (·.name == column) | invalid
    unless acceptsCell attr.ty value do invalid
    let _ ← PostgresValue.encode value
  return attrs

/-- A complete row: all non-optional attributes are present. Used for inserted rows and for rows after applying an
update. -/
def validateRow (shape : Shape) (table : Table) (row : Row) : Except String Unit := do
  let attrs ← validateCells shape table row
  unless attrs.all (fun a => a.optional || (row.find? a.name).isSome) do invalid

/-- An update patch: checks only the supplied columns. The caller separately checks the complete row after the update
with `validateRow`. -/
def validatePatch (shape : Shape) (table : Table) (changes : Row) : Except String Unit := do
  let _ ← validateCells shape table changes

/-- The cedar-lean type a scalar column type stands for. -/
def ScalarType.cedarType : ScalarType → Cedar.Validation.CedarType
  | .bool => .bool .anyBool
  | .int => .int
  | .string => .string
  | .decimal => .ext .decimal
  | .datetime => .ext .datetime
  | .duration => .ext .duration
  | .entity ty => .entity ty

/-- An attribute type with its optionality, as cedar-lean writes it. -/
def qualified (optional : Bool) (ty : Cedar.Validation.CedarType) :
    Cedar.Validation.Qualified Cedar.Validation.CedarType :=
  if optional then .optional ty else .required ty

/-- Whether a cedar-lean type is the one a scalar column type stands for. Written by cases (not with the decidable
equality of cedar-lean's types) so that the kernel can evaluate it when a deployment is declared. -/
def ScalarType.agrees : ScalarType → Cedar.Validation.CedarType → Bool
  | .bool, .bool .anyBool => true
  | .int, .int => true
  | .string, .string => true
  | .decimal, .ext .decimal => true
  | .datetime, .ext .datetime => true
  | .duration, .ext .duration => true
  | .entity a, .entity b => a == b
  | _, _ => false

/-- Whether a qualified cedar-lean type has the given optionality and a scalar type that agrees. -/
def qualifiedAgrees (optional : Bool) (ty : ScalarType) :
    Cedar.Validation.Qualified Cedar.Validation.CedarType → Bool
  | .optional c => optional && ty.agrees c
  | .required c => !optional && ty.agrees c

/-- Whether a cedar-lean type is the one a column type stands for. A record: every field is an attribute of the record
type with the same optionality and type, and the record type has no other attribute. -/
def CellType.agrees : CellType → Cedar.Validation.CedarType → Bool
  | .scalar ty, c => ty.agrees c
  | .set elem, .set c => elem.agrees c
  | .record fields, .record rty =>
    fields.all (fun f => match rty.find? f.1 with
      | some q => qualifiedAgrees f.2.1 f.2.2 q
      | none => false) &&
    rty.toList.all (fun kq => fields.any (·.1 == kq.1))
  | _, _ => false

/-- Whether an entity's attribute record type in the type environment is the one the attributes of a table stand for:
every attribute of the table is an attribute of the record type with the same optionality and a type that agrees, and
the record type has no other attribute. -/
def attributesAgree (attrs : List Attribute) (rty : Cedar.Validation.RecordType) : Bool :=
  attrs.all (fun a => match rty.find? a.name with
    | some (.optional c) => a.optional && a.ty.agrees c
    | some (.required c) => !a.optional && a.ty.agrees c
    | none => false) &&
  rty.toList.all (fun kq => attrs.any (·.name == kq.1))

/-- Whether the schema's declarations name tables only: every entity type with a non-empty membership-row declaration,
the target of every reference declaration, and the table of every action's effect is one of `schema.tables`. Looks at
the declarations only, not at rows. -/
def declaredOnTables (schema : Authz.Schema) : Bool :=
  schema.memberships.all (fun e => e.2.isEmpty || schema.tables.any (·.1 == e.1)) &&
  schema.constraints.references.all (fun r => schema.tables.any (·.1 == r.target)) &&
  schema.actions.all (fun d => schema.tables.any (·.1 == d.effect.table))

/-- Before using the metadata, requires the tables and columns of the model and the shape to match exactly, and the
attribute types of every table of the shape to be the attribute record type that the schema's type environment
(`Authz.Schema.types`, which the model's decisions use) has for that entity type. Also requires that the schema's
`cascade` declarations cannot be followed for all the steps a delete cascade may take (`Authz.cascadeBounded`), and that
its membership, reference and effect declarations name tables only (`declaredOnTables`). -/
def validateSchema (shape : Shape) (schema : Authz.Schema) : Except String Unit := do
  unless Authz.cascadeBounded schema do invalid
  unless declaredOnTables schema do invalid
  unless shape.map (fun (t, attrs) => (t, attrs.map (·.name))) == schema.tables do invalid
  unless (shape.map Prod.fst).eraseDups == shape.map Prod.fst do invalid
  for (table, attrs) in shape do
    unless (attrs.map (·.name)).eraseDups == attrs.map (·.name) do invalid
    unless (schema.types.ets.attrs? table).any (attributesAgree attrs) do invalid

/-- The tables and column types read off the parsed document, given the schema value elaborated from it. Only
record-shaped entities without a namespace whose attributes are scalars, sets of scalars or records of scalars are
supported (including entities with columns pointing to parents). The loop below skips the names for which
`CedarSchema.isReserved` holds (the reserved types `Anonymous` / `Service`, which are not tables). Common types (`type`
declarations) are rejected wherever they occur; tags, enums and nested composite attributes are rejected, rather than
silently dropping meaning the storage format cannot currently preserve, for the entity declarations that do not carry
`@external` (`compile_supported`); a declaration that carries `@external` is passed over. -/
private def layout (doc : CedarSchema.Document) (schema : Authz.Schema) : Except String Shape := do
  let mut shape : Shape := []
  for ns in doc do
    unless ns.path.isEmpty do invalid
    for decl in ns.decls do
      match decl with
      | .typeAlias _ => invalid
      | .action _ => pure ()
      | .entity entity =>
        -- A named destination (`@external`) is not a table, so it is not included in the shape.
        if entity.annotations.any (·.key == "external") then continue
        unless entity.tags.isNone && entity.enum.isNone do invalid
        if entity.names.any builtinTypeNames.contains then invalid
        let attrs ← match entity.shape with
          | none => pure []
          | some (.record attrs _) => pure attrs
          | _ => invalid
        let attributes ← attrs.mapM fun (name, optional, ty) => do
          return (⟨name, optional, ← cellType schema ty⟩ : Attribute)
        for name in entity.names do
          unless CedarSchema.isReserved [] name do
            shape := shape ++ [(⟨name, []⟩, attributes)]
  unless shape.map (fun (t, attrs) => (t, attrs.map (·.name))) == schema.tables do invalid
  return shape

/-- Reads the same approved Cedar sources as the model. There is no hand-written column mapping (`layout`). The shape
is returned only if it passes `validateSchema` against the schema value elaborated from the same document
(`compile_validated`), so every user of a compiled shape — a server, and a migration checking existing rows — works on
a shape whose tables, column names and column types are those of that schema value and its type environment.
Because the check is the whole of `validateSchema`, a schema whose `cascade` declarations are not bounded
(`Authz.cascadeBounded`) or whose declarations name a type that is not a table (`declaredOnTables`) is refused here
too. -/
def compileChars (source : List Char) : Except String Shape := do
  let doc ← (CedarSchema.parseDocumentChars source).mapError (fun _ => "Invalid Cedar shape source")
  let schema ← (CedarSchema.elaborate doc).mapError (fun _ => "Invalid Cedar shape source")
  let shape ← layout doc schema
  validateSchema shape schema
  return shape

/-- `compileChars` on the characters of a schema text. -/
def compile (source : String) : Except String Shape := compileChars source.toList

/-- The stages of `compileChars` after the schema value is elaborated: `layout`, then the check `validateSchema`.
    It names them so that `compileChars_of_stages` can refer to them; `compileChars` is not defined through it. -/
def compileWith (doc : CedarSchema.Document) (schema : Authz.Schema) : Except String Shape := do
  let shape ← layout doc schema
  validateSchema shape schema
  return shape

/-- If the actual `parseDocumentChars` returns `doc` for the characters, the actual `elaborate` returns `schema` for
    `doc`, and the remaining stages return `shape` for the two, then the actual `compileChars` returns `shape` for the
    characters. It only puts the results of the stages together and says nothing about what any stage returns. -/
theorem compileChars_of_stages (source : List Char) (doc : CedarSchema.Document) (schema : Authz.Schema)
    (shape : Shape) (hDoc : CedarSchema.parseDocumentChars source = .ok doc)
    (hSchema : CedarSchema.elaborate doc = .ok schema) (hShape : compileWith doc schema = .ok shape) :
    compileChars source = .ok shape := by
  unfold compileWith at hShape
  unfold compileChars
  simp only [hDoc, hSchema, Except.mapError, bind, Except.bind]
  exact hShape

/-- A shape the actual `compile` returns passed `validateSchema` against the schema value that `CedarSchema.parse`
    builds from the same text (the parse of the text and the elaboration of the parsed document both succeeded). What
    a passed check means is `validateSchema_success` and the theorems after it. Nothing is said about which tables and
    column types `layout` reads off the document beyond what that check requires. -/
theorem compile_validated (source : String) (shape : Shape) (h : compile source = .ok shape) :
    ∃ schema, CedarSchema.parse source = .ok schema ∧ validateSchema shape schema = .ok () := by
  unfold compile compileChars at h
  change (CedarSchema.parseDocumentString source).mapError _ >>= _ = _ at h
  cases hd : CedarSchema.parseDocumentString source with
  | error e => simp [hd, Except.mapError, bind, Except.bind] at h
  | ok doc =>
    cases he : CedarSchema.elaborate doc with
    | error e => simp [hd, he, Except.mapError, bind, Except.bind] at h
    | ok schema =>
      cases hl : layout doc schema with
      | error e => simp [hd, he, hl, Except.mapError, bind, Except.bind] at h
      | ok laid =>
        cases hv : validateSchema laid schema with
        | error e => simp [hd, he, hl, hv, Except.mapError, bind, Except.bind] at h
        | ok u =>
          simp [hd, he, hl, hv, Except.mapError, bind, Except.bind, pure, Except.pure] at h
          subst h
          exact ⟨schema, by simp [CedarSchema.parse, hd, he, bind, Except.bind], hv⟩

/-- Checks all decision materials before passing them to the model. -/
def validateStore (shape : Shape) (store : Store) : Except String Unit := do
  for (uid, row) in store.toList do
    validateRow shape uid.ty row

/-- Proposed values are checked even if the result is a conflict or a missing row. For an update, the complete row after
applying the changes is also checked, using the preceding model state. -/
def validateOperation (shape : Shape) (store : Store) (op : Operation) : Except String Unit := do
  match op with
  | .insert table _ row => validateRow shape table row
  | .update table key changes =>
    validatePatch shape table changes
    if let some row := store.find? table key then
      validateRow shape table (row.patch changes)
  | _ => pure ()

/-! ### What a successful validation says about the cells

The checks above are the actual functions the connection layer calls. The theorems below read a successful result back
as statements about the row: which declared attribute each supplied column is, that the cell's value has the form of
that attribute's type, that it has a stored encoding, and which attributes are present; and a successful
`validateSchema` as the agreement of the shape's attributes and types with the schema value's type environment. They say
nothing about `compile` (that a shape it returns passes `validateSchema` is `compile_validated` above; what an accepted
text looks like is `compile_supported` below), nor about what PostgreSQL stores. -/

/-- A value of a scalar column type: the value's constructor is the one of the type, and an entity reference has the
declared entity type. -/
inductive ScalarOf : ScalarType → Value → Prop where
  | bool (b : Bool) : ScalarOf .bool (.prim (.bool b))
  | int (i : Int64) : ScalarOf .int (.prim (.int i))
  | string (s : String) : ScalarOf .string (.prim (.string s))
  | decimal (d : Cedar.Spec.Ext.Decimal) : ScalarOf .decimal (.ext (.decimal d))
  | datetime (d : Cedar.Spec.Ext.Datetime) : ScalarOf .datetime (.ext (.datetime d))
  | duration (d : Cedar.Spec.Ext.Datetime.Duration) : ScalarOf .duration (.ext (.duration d))
  | entity (uid : EntityUID) : ScalarOf (.entity uid.ty) (.prim (.entityUID uid))

/-- A value of a column type. A set: every element is of the element type. A record: every attribute it has is a
declared field (the first with that name) and is of that field's type, and every non-optional field is present. -/
inductive CellOf : CellType → Value → Prop where
  | scalar {t : ScalarType} {v : Value} (h : ScalarOf t v) : CellOf (.scalar t) v
  | set {elem : ScalarType} {s : Cedar.Data.Set Value} (h : ∀ v ∈ s.toList, ScalarOf elem v) :
      CellOf (.set elem) (.set s)
  | record {fields : List (Column × Bool × ScalarType)} {m : Cedar.Data.Map Attr Value}
      (attrs : ∀ k v, (k, v) ∈ m.toList → ∃ f, fields.find? (·.1 == k) = some f ∧ ScalarOf f.2.2 v)
      (required : ∀ f ∈ fields, f.2.1 = false → m.contains f.1 = true) :
      CellOf (.record fields) (.record m)

private theorem acceptsScalar_iff (ty : ScalarType) (value : Value) :
    acceptsScalar ty value = true ↔ ScalarOf ty value := by
  constructor
  · intro h
    unfold acceptsScalar at h
    split at h
    · exact .bool _
    · exact .int _
    · exact .string _
    · exact .decimal _
    · exact .datetime _
    · exact .duration _
    · have := eq_of_beq h
      subst this
      exact .entity _
    · cases h
  · intro h
    cases h <;> simp [acceptsScalar]

private theorem acceptsCell_iff (ty : CellType) (value : Value) :
    acceptsCell ty value = true ↔ CellOf ty value := by
  constructor
  · intro h
    unfold acceptsCell at h
    split at h
    · exact .scalar ((acceptsScalar_iff _ _).mp h)
    · refine .set fun v hv => (acceptsScalar_iff _ _).mp ?_
      exact List.all_eq_true.mp h v hv
    · rw [Bool.and_eq_true] at h
      refine .record ?_ ?_
      · intro k v hkv
        have := List.all_eq_true.mp h.1 (k, v) hkv
        simp only at this
        split at this
        · next o t hf => exact ⟨_, hf, (acceptsScalar_iff _ _).mp this⟩
        · cases this
      · intro f hf hopt
        have := List.all_eq_true.mp h.2 f hf
        obtain ⟨k, optional, t⟩ := f
        simp only at hopt
        subst hopt
        simpa using this
    · cases h
  · intro h
    cases h with
    | scalar h => simpa [acceptsCell] using (acceptsScalar_iff _ _).mpr h
    | set h =>
      simp only [acceptsCell]
      exact List.all_eq_true.mpr fun v hv => (acceptsScalar_iff _ _).mpr (h v hv)
    | record attrs required =>
      simp only [acceptsCell, Bool.and_eq_true]
      refine ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
      · rintro ⟨k, v⟩ hkv
        obtain ⟨⟨k', o, t⟩, hf, hs⟩ := attrs k v hkv
        simp only [hf]
        exact (acceptsScalar_iff _ _).mpr hs
      · rintro ⟨k, optional, t⟩ hf
        cases optional with
        | true => rfl
        | false => simpa using required _ hf rfl

/-- A `for` loop over a list in `Except` whose body only ever continues: if the loop succeeds, the body succeeded on
every element. -/
private theorem forIn_ok {α : Type} (P : α → Prop) (f : α → PUnit → Except String (ForInStep PUnit))
    (hf : ∀ x s, f x PUnit.unit = .ok s → s = .yield PUnit.unit ∧ P x) :
    ∀ (l : List α) (r : PUnit), forIn l PUnit.unit f = .ok r → ∀ x ∈ l, P x := by
  intro l
  induction l with
  | nil => intro _ _ x hx; cases hx
  | cons a l ih =>
    intro r h x hx
    rw [List.forIn_cons] at h
    cases hfa : f a PUnit.unit with
    | error e => rw [hfa] at h; cases h
    | ok s =>
      obtain ⟨hs, hp⟩ := hf a s hfa
      subst hs
      rw [hfa] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact ih r h x hx

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- What one validated cell is: the first attribute of the table with the column's name, a value of that attribute's
type, with a stored encoding. -/
def CellChecked (attrs : List Attribute) (column : Column) (value : Value) : Prop :=
  ∃ attr, attrs.find? (·.name == column) = some attr ∧ CellOf attr.ty value ∧
    ∃ text, PostgresValue.encode value = .ok text

private theorem validateCells_success (shape : Shape) (table : Table) (row : Row) (attrs : List Attribute)
    (h : validateCells shape table row = .ok attrs) :
    shape.filter (·.1 == table) = [(table, attrs)] ∧
    (attrs.map (·.name)).eraseDups = attrs.map (·.name) ∧
    ∀ column value, (column, value) ∈ row.toList → CellChecked attrs column value := by
  unfold validateCells at h
  split at h
  next t attrs' hfilter =>
    dsimp only at h
    split at h
    next hd =>
      obtain ⟨r, hl, hp⟩ := bind_ok h
      cases hp
      have ht : t = table := by
        have hm : (t, attrs) ∈ shape.filter (·.1 == table) := by rw [hfilter]; exact List.mem_singleton.mpr rfl
        exact eq_of_beq (List.mem_filter.mp hm).2
      subst ht
      refine ⟨hfilter, eq_of_beq hd, fun column value hmem => ?_⟩
      refine forIn_ok (fun x => CellChecked attrs x.1 x.2) _ ?_ _ r hl (column, value) hmem
      rintro ⟨c, v⟩ s hs
      dsimp only at hs
      split at hs
      next attr hfind =>
        split at hs
        next ha =>
          obtain ⟨text, he, hp⟩ := bind_ok hs
          cases hp
          exact ⟨rfl, attr, hfind, (acceptsCell_iff _ _).mp ha, text, he⟩
        next => cases hs
      next => cases hs
    next => cases h
  next => cases h

/-- A row that passes `validateRow`: the shape has exactly one entry for the table, its attribute names are distinct,
every cell of the row is a declared attribute's value of that attribute's type with a stored encoding, and every
non-optional attribute is present in the row. -/
theorem validateRow_success (shape : Shape) (table : Table) (row : Row)
    (h : validateRow shape table row = .ok ()) :
    ∃ attrs, shape.filter (·.1 == table) = [(table, attrs)] ∧
      (attrs.map (·.name)).eraseDups = attrs.map (·.name) ∧
      (∀ column value, (column, value) ∈ row.toList → CellChecked attrs column value) ∧
      ∀ a ∈ attrs, a.optional = false → (row.find? a.name).isSome = true := by
  unfold validateRow at h
  obtain ⟨attrs, hc, hr⟩ := bind_ok h
  obtain ⟨hfilter, hd, hcells⟩ := validateCells_success shape table row attrs hc
  refine ⟨attrs, hfilter, hd, hcells, fun a ha hopt => ?_⟩
  split at hr
  next hall =>
    have := List.all_eq_true.mp hall a ha
    simpa [hopt] using this
  next => cases hr

/-- A patch that passes `validatePatch`: as `validateRow_success` for the supplied columns only (nothing about which
attributes are present). -/
theorem validatePatch_success (shape : Shape) (table : Table) (changes : Row)
    (h : validatePatch shape table changes = .ok ()) :
    ∃ attrs, shape.filter (·.1 == table) = [(table, attrs)] ∧
      (attrs.map (·.name)).eraseDups = attrs.map (·.name) ∧
      ∀ column value, (column, value) ∈ changes.toList → CellChecked attrs column value := by
  unfold validatePatch at h
  obtain ⟨attrs, hc, -⟩ := bind_ok h
  exact ⟨attrs, validateCells_success shape table changes attrs hc⟩

/-- A store that passes `validateStore`: every row of it passes `validateRow` for the table of its key. -/
theorem validateStore_success (shape : Shape) (store : Store) (h : validateStore shape store = .ok ()) :
    ∀ uid row, (uid, row) ∈ store.toList → validateRow shape uid.ty row = .ok () := by
  unfold validateStore at h
  intro uid row hmem
  obtain ⟨r, hl, -⟩ := bind_ok h
  refine forIn_ok (fun x => validateRow shape x.1.ty x.2 = .ok ()) _ ?_ _ r hl (uid, row) hmem
  rintro ⟨u, r⟩ s hs
  obtain ⟨⟨⟩, hv, hp⟩ := bind_ok hs
  cases hp
  exact ⟨rfl, hv⟩

/-- An operation that passes `validateOperation`: an inserted row passes `validateRow`; an update's changes pass
`validatePatch` and, when the store has the row, the row after the changes passes `validateRow`. Deletes and reads are
not checked. -/
theorem validateOperation_success (shape : Shape) (store : Store) (op : Operation)
    (h : validateOperation shape store op = .ok ()) :
    (∀ table key row, op = .insert table key row → validateRow shape table row = .ok ()) ∧
    (∀ table key changes, op = .update table key changes →
      validatePatch shape table changes = .ok () ∧
      ∀ row, store.find? table key = some row → validateRow shape table (row.patch changes) = .ok ()) := by
  refine ⟨?_, ?_⟩
  · rintro table key row rfl
    exact h
  · rintro table key changes rfl
    unfold validateOperation at h
    obtain ⟨⟨⟩, hp, hrest⟩ := bind_ok h
    refine ⟨hp, fun row hfind => ?_⟩
    simpa [hfind] using hrest

/-- A cedar-lean type is the type a column type stands for. A record type: every field of the column type is an
attribute of it with that field's optionality and scalar type, and it has no attribute that is not a field. -/
inductive TypeOf : CellType → Cedar.Validation.CedarType → Prop where
  | scalar (ty : ScalarType) : TypeOf (.scalar ty) ty.cedarType
  | set (elem : ScalarType) : TypeOf (.set elem) (.set elem.cedarType)
  | record {fields : List (Column × Bool × ScalarType)} {rty : Cedar.Validation.RecordType}
      (fields_typed : ∀ f ∈ fields, rty.find? f.1 = some (qualified f.2.1 f.2.2.cedarType))
      (no_other : ∀ k q, (k, q) ∈ rty.toList → ∃ f ∈ fields, f.1 = k) :
      TypeOf (.record fields) (.record rty)

/-- An entity's attribute record type is the one the attributes of a table stand for: every attribute of the table is
an attribute of the record type with the same optionality and the type its column type stands for, and the record type
has no attribute that is not an attribute of the table. -/
def AttributesOf (attrs : List Attribute) (rty : Cedar.Validation.RecordType) : Prop :=
  (∀ a ∈ attrs, ∃ c, rty.find? a.name = some (qualified a.optional c) ∧ TypeOf a.ty c) ∧
  ∀ k q, (k, q) ∈ rty.toList → ∃ a ∈ attrs, a.name = k

private theorem ScalarType.agrees_eq (ty : ScalarType) (c : Cedar.Validation.CedarType)
    (h : ty.agrees c = true) : c = ty.cedarType := by
  unfold ScalarType.agrees at h
  split at h <;> first
    | rfl
    | (have := eq_of_beq h; subst this; rfl)
    | cases h

private theorem qualifiedAgrees_eq (optional : Bool) (ty : ScalarType)
    (q : Cedar.Validation.Qualified Cedar.Validation.CedarType) (h : qualifiedAgrees optional ty q = true) :
    q = qualified optional ty.cedarType := by
  cases q with
  | optional c =>
    simp only [qualifiedAgrees, Bool.and_eq_true] at h
    rw [ScalarType.agrees_eq ty c h.2, h.1]; rfl
  | required c =>
    simp only [qualifiedAgrees, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [ScalarType.agrees_eq ty c h.2, h.1]; rfl

private theorem any_name {α : Type} (l : List α) (name : α → Column) (k : Column)
    (h : l.any (fun x => name x == k) = true) : ∃ x ∈ l, name x = k := by
  obtain ⟨x, hx, hk⟩ := List.any_eq_true.mp h
  exact ⟨x, hx, eq_of_beq hk⟩

private theorem CellType.agrees_typeOf (ty : CellType) (c : Cedar.Validation.CedarType)
    (h : ty.agrees c = true) : TypeOf ty c := by
  unfold CellType.agrees at h
  split at h
  · rw [ScalarType.agrees_eq _ _ h]; exact .scalar _
  · rw [ScalarType.agrees_eq _ _ h]; exact .set _
  · rw [Bool.and_eq_true] at h
    refine .record (fun f hf => ?_) (fun k q hkq => ?_)
    · have := List.all_eq_true.mp h.1 f hf
      split at this
      · next q hq => rw [hq, qualifiedAgrees_eq _ _ _ this]
      · cases this
    · exact any_name _ (fun (f : Column × Bool × ScalarType) => f.1) k (List.all_eq_true.mp h.2 (k, q) hkq)
  · cases h

private theorem attributesAgree_of (attrs : List Attribute) (rty : Cedar.Validation.RecordType)
    (h : attributesAgree attrs rty = true) : AttributesOf attrs rty := by
  unfold attributesAgree at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun a ha => ?_, fun k q hkq => ?_⟩
  · have := List.all_eq_true.mp h.1 a ha
    split at this
    · next c hq =>
      rw [Bool.and_eq_true] at this
      exact ⟨c, by rw [hq, this.1]; rfl, CellType.agrees_typeOf _ _ this.2⟩
    · next c hq =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact ⟨c, by rw [hq, this.1]; rfl, CellType.agrees_typeOf _ _ this.2⟩
    · cases this
  · exact any_name _ (fun (a : Attribute) => a.name) k (List.all_eq_true.mp h.2 (k, q) hkq)

/-- A shape that passes `validateSchema` for a schema value: its tables and column names are the schema's, no table and
no column name is repeated, and for every table the schema's type environment has that entity type with an attribute
record type that is the one the shape's attributes stand for (`AttributesOf`: the same attributes, optionality and
types). -/
theorem validateSchema_success (shape : Shape) (schema : Authz.Schema)
    (h : validateSchema shape schema = .ok ()) :
    shape.map (fun (t, attrs) => (t, attrs.map (·.name))) = schema.tables ∧
    (shape.map Prod.fst).eraseDups = shape.map Prod.fst ∧
    ∀ table attrs, (table, attrs) ∈ shape →
      (attrs.map (·.name)).eraseDups = attrs.map (·.name) ∧
      ∃ rty, schema.types.ets.attrs? table = some rty ∧ AttributesOf attrs rty := by
  unfold validateSchema at h
  dsimp only at h
  have hb : Authz.cascadeBounded schema = true := by
    by_cases c : Authz.cascadeBounded schema = true
    · exact c
    · simp [c, invalid, bind, Except.bind] at h
  simp only [hb, ite_true] at h
  have hdt : declaredOnTables schema = true := by
    by_cases c : declaredOnTables schema = true
    · exact c
    · simp [c, invalid, bind, Except.bind] at h
  simp only [hdt, ite_true] at h
  have ht : (shape.map (fun x => (x.1, x.2.map (·.name))) == schema.tables) = true := by
    by_cases c : (shape.map (fun x => (x.1, x.2.map (·.name))) == schema.tables) = true
    · exact c
    · simp [c, invalid, bind, Except.bind] at h
  have hd : ((shape.map Prod.fst).eraseDups == shape.map Prod.fst) = true := by
    by_cases c : ((shape.map Prod.fst).eraseDups == shape.map Prod.fst) = true
    · exact c
    · simp [ht, c, invalid, bind, Except.bind] at h
  simp only [ht, hd, ite_true] at h
  refine ⟨eq_of_beq ht, eq_of_beq hd, fun table attrs hmem => ?_⟩
  obtain ⟨r, hl, -⟩ := bind_ok h
  refine forIn_ok (fun x => (x.2.map (·.name)).eraseDups = x.2.map (·.name) ∧
    ∃ rty, schema.types.ets.attrs? x.1 = some rty ∧ AttributesOf x.2 rty) _ ?_ _ r hl (table, attrs) hmem
  rintro ⟨t, l⟩ s hs
  dsimp only at hs
  by_cases hn : ((l.map (·.name)).eraseDups == l.map (·.name)) = true
  · by_cases hty : ((schema.types.ets.attrs? t).any (attributesAgree l)) = true
    · simp only [hn, hty, ite_true] at hs
      cases hs
      refine ⟨rfl, eq_of_beq hn, ?_⟩
      cases hr : schema.types.ets.attrs? t with
      | none => rw [hr] at hty; cases hty
      | some rty =>
        rw [hr] at hty
        exact ⟨rty, rfl, attributesAgree_of l rty hty⟩
    · simp [hn, hty, invalid, bind, Except.bind] at hs
  · simp [hn, invalid, bind, Except.bind] at hs

/-- A schema value that passes `validateSchema` (with any shape) satisfies `Authz.cascadeBounded`: no referenced table
starts a run of `Authz.cascadeFuel` `cascade` declarations. -/
theorem validateSchema_cascadeBounded (shape : Shape) (schema : Authz.Schema)
    (h : validateSchema shape schema = .ok ()) : Authz.cascadeBounded schema = true := by
  unfold validateSchema at h
  dsimp only at h
  by_cases c : Authz.cascadeBounded schema = true
  · exact c
  · simp [c, invalid, bind, Except.bind] at h

/-- A schema value that passes `validateSchema` (with any shape) satisfies `declaredOnTables`. -/
theorem validateSchema_declaredOnTables (shape : Shape) (schema : Authz.Schema)
    (h : validateSchema shape schema = .ok ()) : declaredOnTables schema = true := by
  have hb := validateSchema_cascadeBounded shape schema h
  unfold validateSchema at h
  dsimp only at h
  simp only [hb, ite_true] at h
  by_cases c : declaredOnTables schema = true
  · exact c
  · simp [c, invalid, bind, Except.bind] at h

private theorem lookup_mem {α β : Type} [BEq α] (l : List (α × β)) (a : α) (b : β) (h : l.lookup a = some b) :
    ∃ k, (k, b) ∈ l ∧ (a == k) = true := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.lookup] at h
    split at h
    · next hk =>
      cases h
      exact ⟨k, List.mem_cons_self, hk⟩
    · obtain ⟨k', hm, hk⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ hm, hk⟩

/-- For a schema value that passes `declaredOnTables`, an entity type that is not a table has no membership-row
declaration. -/
theorem declaredOnTables_memberships (schema : Authz.Schema) (h : declaredOnTables schema = true) (ty : EntityType)
    (ht : schema.tables.any (·.1 == ty) = false) : (schema.memberships.lookup ty).getD [] = [] := by
  cases hl : schema.memberships.lookup ty with
  | none => rfl
  | some ms =>
    obtain ⟨k, hm, hk⟩ := lookup_mem _ _ _ hl
    have hk' : ty = k := eq_of_beq hk
    subst hk'
    simp only [declaredOnTables, Bool.and_eq_true, List.all_eq_true] at h
    have hms := h.1.1 _ hm
    simp only [Bool.or_eq_true, ht, Bool.false_eq_true, or_false, List.isEmpty_iff] at hms
    simp [hms]

/-- For a schema value that passes `declaredOnTables`, the target of every reference declaration is a table. -/
theorem declaredOnTables_reference (schema : Authz.Schema) (h : declaredOnTables schema = true)
    (r : Reference) (hr : r ∈ schema.constraints.references) : schema.tables.any (·.1 == r.target) = true := by
  simp only [declaredOnTables, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2 r hr

/-- For a schema value that passes `declaredOnTables`, the table of every declared action's effect is a table. -/
theorem declaredOnTables_effect (schema : Authz.Schema) (h : declaredOnTables schema = true)
    (action : EntityUID) (effect : Db.Effect) (he : schema.effectOf action = some effect) :
    schema.tables.any (·.1 == effect.table) = true := by
  unfold Authz.Schema.effectOf at he
  cases hf : schema.actions.find? (fun d => d.action == action) with
  | none => simp [hf] at he
  | some d =>
    rw [hf] at he
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    simp only [declaredOnTables, Bool.and_eq_true, List.all_eq_true] at h
    exact h.2 d (List.mem_of_find?_eq_some hf)

/-- For a schema value that passes `validateSchema`, the type environment declares every table. -/
theorem validateSchema_table_typed (shape : Shape) (schema : Authz.Schema)
    (h : validateSchema shape schema = .ok ()) (ty : EntityType)
    (ht : schema.tables.any (·.1 == ty) = true) : (schema.types.ets.find? ty).isSome = true := by
  obtain ⟨htab, -, hall⟩ := validateSchema_success shape schema h
  rw [← htab] at ht
  simp only [List.any_map, List.any_eq_true, Function.comp] at ht
  obtain ⟨⟨t, attrs⟩, hm, hbeq⟩ := ht
  have hty : t = ty := eq_of_beq hbeq
  subst hty
  obtain ⟨-, rty, hr, -⟩ := hall t attrs hm
  unfold Cedar.Validation.EntitySchema.attrs? at hr
  cases hf : schema.types.ets.find? t with
  | none => rw [hf] at hr; cases hr
  | some e => rfl

/-- A request-time corollary: for a shape that passed `validateSchema` and a cell that passed the row or patch check
(`validateRow_success` / `validatePatch_success`), the schema's type environment declares, for the cell's table, an
attribute with the cell's column name whose qualified type is that of some attribute `attr` — its
optionality and a type `c` that its column type stands for — and the cell's value has the form of that column type.
That `attr` is the attribute the check looked up is not stated. -/
theorem validated_cell_type (shape : Shape) (schema : Authz.Schema) (table : Table) (attrs : List Attribute)
    (column : Column) (value : Value)
    (hs : validateSchema shape schema = .ok ())
    (hf : shape.filter (·.1 == table) = [(table, attrs)])
    (hc : CellChecked attrs column value) :
    ∃ (rty : Cedar.Validation.RecordType) (attr : Attribute) (c : Cedar.Validation.CedarType),
      schema.types.ets.attrs? table = some rty ∧
      rty.find? column = some (qualified attr.optional c) ∧ TypeOf attr.ty c ∧ CellOf attr.ty value := by
  obtain ⟨attr, hfind, hcell, -⟩ := hc
  have hmem : (table, attrs) ∈ shape := by
    have : (table, attrs) ∈ shape.filter (·.1 == table) := by rw [hf]; exact List.mem_singleton.mpr rfl
    exact (List.mem_filter.mp this).1
  obtain ⟨rty, hrty, hattrs, -⟩ := ((validateSchema_success shape schema hs).2.2 table attrs hmem).2
  obtain ⟨c, hq, hty⟩ := hattrs attr (List.mem_of_find?_eq_some hfind)
  have hname : attr.name = column := by
    have := List.find?_some hfind
    exact eq_of_beq this
  exact ⟨rty, attr, c, hrty, hname ▸ hq, hty, hcell⟩

/-! ### A declared default in the compiled shape

`@default("…")` values are read from the schema text by `CedarSchema.defaults`, and the shape that rows are checked
against is read from the same text by `compile`. The theorem at the end of this section connects the two for the actual
functions: a declared default is a value of its own column in the compiled shape. The lemmas before it read `layout`'s
loops back (every entity declaration without `@external` has its attributes in the shape under each of its names that
is not reserved). A migration writes these values into existing rows (`Nyxis.Internal.Migrate.diff_default_checked`).
-/
/-- A `for` loop over a list in `Except` whose state is a list that only grows and whose body only ever continues: if
    the loop succeeds, the starting state is contained in the result and what each step established (and growth
    preserves) holds of the result. -/
private theorem forIn_ok_grow {α β : Type} (Q : α → List β → Prop)
    (hQ : ∀ a b r, (∀ x ∈ b, x ∈ r) → Q a b → Q a r)
    (f : α → List β → Except String (ForInStep (List β))) :
    ∀ (l : List α) (b r : List β),
      (∀ a ∈ l, ∀ b s, f a b = .ok s → ∃ r, s = .yield r ∧ (∀ x ∈ b, x ∈ r) ∧ Q a r) →
      forIn l b f = .ok r → (∀ x ∈ b, x ∈ r) ∧ ∀ a ∈ l, Q a r := by
  intro l
  induction l with
  | nil => intro b r _ h; cases h; exact ⟨fun _ hx => hx, fun _ ha => by cases ha⟩
  | cons a rest ih =>
    intro b r hf h
    rw [List.forIn_cons] at h
    cases hs : f a b with
    | error e => rw [hs] at h; cases h
    | ok s =>
      rw [hs] at h
      obtain ⟨b', rfl, hsub, hq⟩ := hf a List.mem_cons_self b s hs
      obtain ⟨hsub', hrest⟩ := ih b' r (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h
      refine ⟨fun x hx => hsub' x (hsub x hx), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hQ _ _ _ hsub' hq
      · exact hrest x hx

/-- The attribute `layout` builds from one attribute of an entity's record (the function it maps over them). -/
private def attributeOf (schema : Authz.Schema) : String × Bool × CedarSchema.Ty → Except String Attribute :=
  fun (name, optional, ty) => do return (⟨name, optional, ← cellType schema ty⟩ : Attribute)

/-- What `layout` did for one entity declaration: unless it carries `@external`, when its shape is a record written in
    place, the attributes built from that record are in the shape under every name of it that is not reserved. -/
private def Laid (schema : Authz.Schema) (shape : Shape) (e : CedarSchema.Entity) : Prop :=
  e.annotations.any (·.key == "external") = false → ∀ attrs dflts, e.shape = some (.record attrs dflts) →
    ∃ attributes, attrs.mapM (attributeOf schema) = .ok attributes ∧
      ∀ name ∈ e.names, CedarSchema.isReserved [] name = false → ((⟨name, []⟩ : Table), attributes) ∈ shape

private theorem layout_laid (doc : CedarSchema.Document) (schema : Authz.Schema) (shape : Shape)
    (h : layout doc schema = .ok shape) :
    ∀ ns ∈ doc, ns.path = [] ∧ ∀ e, CedarSchema.Decl.entity e ∈ ns.decls → Laid schema shape e := by
  unfold layout at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  have hmono : ∀ (e : CedarSchema.Entity) (b r : Shape), (∀ x ∈ b, x ∈ r) → Laid schema b e → Laid schema r e := by
    intro e b r hsub hl hext attrs dflts hshape
    obtain ⟨attributes, hm, hn⟩ := hl hext attrs dflts hshape
    exact ⟨attributes, hm, fun name hname hres => hsub _ (hn name hname hres)⟩
  have hshape : shape = r := by
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h
  subst hshape
  refine (forIn_ok_grow (fun (ns : CedarSchema.Namespace) shape => ns.path = [] ∧
    ∀ e, CedarSchema.Decl.entity e ∈ ns.decls → Laid schema shape e) ?_ _ doc _ _ ?_ hr).2
  · intro ns b r hsub hq
    exact ⟨hq.1, fun e he => hmono e b r hsub (hq.2 e he)⟩
  · intro ns _ b s hs
    dsimp only at hs
    by_cases hp : ns.path.isEmpty = true
    · simp only [hp, ↓reduceIte] at hs
      obtain ⟨r, hr, hs⟩ := bind_ok hs
      cases hs
      refine (fun hg => ?_) (forIn_ok_grow (fun (d : CedarSchema.Decl) shape =>
        ∀ e, d = .entity e → Laid schema shape e) (fun d b r hsub hq e he => hmono e b r hsub (hq e he))
        _ ns.decls b r ?_ hr)
      · exact ⟨r, rfl, hg.1, by simpa using hp, fun e he => hg.2 _ he e rfl⟩
      · intro d hdm b s hs
        split at hs
        · obtain ⟨_, hi, _⟩ := bind_ok hs
          cases hi
        · cases hs
          exact ⟨b, rfl, fun _ hx => hx, fun e he => by cases he⟩
        · rename_i entity
          split at hs
          · rename_i hext
            cases hs
            refine ⟨b, rfl, fun _ hx => hx, fun e he hne => ?_⟩
            cases he
            rw [hext] at hne
            cases hne
          · by_cases ht : (entity.tags.isNone && entity.enum.isNone) = true
            · by_cases hb : entity.names.any builtinTypeNames.contains = true
              · simp only [ht, hb, ↓reduceIte] at hs
                obtain ⟨_, hi, _⟩ := bind_ok hs
                cases hi
              · simp only [ht, hb, Bool.false_eq_true, ↓reduceIte] at hs
                have hnames : ∀ (attributes : List Attribute) (b r : Shape),
                    (forIn entity.names b fun name (s : Shape) =>
                      if CedarSchema.isReserved [] name = true then
                        (pure (ForInStep.yield s) : Except String (ForInStep Shape))
                      else pure (ForInStep.yield (s ++ [(({ id := name, path := [] } : Table), attributes)]))) =
                      .ok r →
                    (∀ x ∈ b, x ∈ r) ∧ ∀ name ∈ entity.names, CedarSchema.isReserved [] name = false →
                      ((⟨name, []⟩ : Table), attributes) ∈ r := by
                  intro attributes b r hr
                  refine forIn_ok_grow (fun (name : String) (shape : Shape) =>
                    CedarSchema.isReserved [] name = false → ((⟨name, []⟩ : Table), attributes) ∈ shape)
                    (fun a b r hsub hq hres => hsub _ (hq hres)) _ entity.names b r ?_ hr
                  intro name _ b s hs
                  split at hs
                  · rename_i hres
                    cases hs
                    exact ⟨b, rfl, fun _ hx => hx, fun hne => by rw [hres] at hne; cases hne⟩
                  · cases hs
                    exact ⟨_, rfl, fun x hx => List.mem_append_left _ hx,
                      fun _ => List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
                split at hs
                · rename_i hnone
                  obtain ⟨attrs0, ha, hs⟩ := bind_ok hs
                  obtain ⟨attributes, hattrs, hs⟩ := bind_ok hs
                  obtain ⟨r, hr, hs⟩ := bind_ok hs
                  cases hs
                  refine ⟨r, rfl, (hnames attributes b r hr).1, fun e he hext attrs dflts hshape => ?_⟩
                  cases he
                  rw [hnone] at hshape
                  cases hshape
                · rename_i attrs1 dflts1 hrec
                  obtain ⟨attrs0, ha, hs⟩ := bind_ok hs
                  cases ha
                  obtain ⟨attributes, hattrs, hs⟩ := bind_ok hs
                  obtain ⟨r, hr, hs⟩ := bind_ok hs
                  cases hs
                  refine ⟨r, rfl, (hnames attributes b r hr).1, fun e he hext attrs dflts hshape => ?_⟩
                  cases he
                  rw [hrec] at hshape
                  cases hshape
                  exact ⟨attributes, hattrs, (hnames attributes b r hr).2⟩
                · obtain ⟨_, hi, _⟩ := bind_ok hs
                  cases hi
            · simp only [ht] at hs
              obtain ⟨_, hi, _⟩ := bind_ok hs
              cases hi
    · simp only [hp] at hs
      obtain ⟨_, hi, _⟩ := bind_ok hs
      cases hi



private theorem mapM_attribute_find (schema : Authz.Schema) (c : Column) :
    ∀ (attrs : List (String × Bool × CedarSchema.Ty)) (attributes : List Attribute),
      attrs.mapM (attributeOf schema) = .ok attributes →
      ∀ n o ty, attrs.find? (·.1 == c) = some (n, o, ty) →
        ∃ ct, cellType schema ty = .ok ct ∧ attributes.find? (·.name == c) = some ⟨n, o, ct⟩ := by
  intro attrs
  induction attrs with
  | nil => intro _ _ n o ty hf; cases hf
  | cons a rest ih =>
    intro attributes hm n o ty hf
    rw [List.mapM_cons] at hm
    obtain ⟨b, hb, hm⟩ := bind_ok hm
    obtain ⟨bs, hbs, hm⟩ := bind_ok hm
    cases hm
    obtain ⟨n0, o0, ty0⟩ := a
    unfold attributeOf at hb
    obtain ⟨ct0, hct0, hb⟩ := bind_ok hb
    cases hb
    rw [List.find?_cons] at hf ⊢
    by_cases hc : (n0 == c) = true
    · simp only [hc] at hf ⊢
      cases hf
      exact ⟨ct0, hct0, rfl⟩
    · simp only [hc] at hf ⊢
      exact ih bs hbs n o ty hf


private theorem eraseDups_cons_fixed {α : Type} [BEq α] [LawfulBEq α] (a : α) (l : List α)
    (h : (a :: l).eraseDups = a :: l) : a ∉ l ∧ l.eraseDups = l := by
  rw [List.eraseDups_cons] at h
  have h' : (l.filter (fun b => !b == a)).eraseDups = l := List.tail_eq_of_cons_eq h
  have hn : a ∉ l := by
    intro ha
    have : a ∈ (l.filter (fun b => !b == a)).eraseDups := by rw [h']; exact ha
    have := (List.mem_filter.mp (List.mem_eraseDups.mp this)).2
    simp at this
  refine ⟨hn, ?_⟩
  have hf : l.filter (fun b => !b == a) = l := by
    refine List.filter_eq_self.mpr fun b hb => ?_
    have : b ≠ a := fun e => hn (e ▸ hb)
    simpa using this
  rw [hf] at h'
  exact h'

private theorem filter_single (table : Table) (attrs : List Attribute) :
    ∀ (shape : Shape), (shape.map Prod.fst).eraseDups = shape.map Prod.fst → (table, attrs) ∈ shape →
      shape.filter (·.1 == table) = [(table, attrs)] := by
  intro shape
  induction shape with
  | nil => intro _ hm; cases hm
  | cons x rest ih =>
    intro hd hm
    obtain ⟨t0, a0⟩ := x
    obtain ⟨hn, hrest⟩ := eraseDups_cons_fixed t0 (rest.map Prod.fst) hd
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      have : rest.filter (·.1 == table) = [] := by
        refine List.filter_eq_nil_iff.mpr fun y hy hyt => hn ?_
        have : y.1 = table := eq_of_beq hyt
        exact this ▸ List.mem_map.mpr ⟨y, hy, rfl⟩
      simp [this]
    · have hne : (t0 == table) = false := by
        refine beq_eq_false_iff_ne.mpr fun e => hn ?_
        exact e ▸ List.mem_map.mpr ⟨(table, attrs), hm, rfl⟩
      simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest hm

/-- A declared default is a value of its column in the shape the same text compiles to. For the actual `compile` and
    the actual `CedarSchema.defaults` on one schema text: if both return, then for every entry `(t, c, v)` of the
    defaults the shape has exactly one entry for `t`, the first attribute of it named `c` is required, `v` passes
    the cell check for that attribute (`CellChecked`: a value of the attribute's type with a stored encoding), and the
    actual `validatePatch` accepts the row that has only this cell. Nothing is said about the other cells of a row,
    about the text `PostgresValue.encode` writes, or about what PostgreSQL stores. -/
theorem compile_default_checked (source : String) (shape : Shape) (declared : List (Table × Column × Value))
    (h : compile source = .ok shape) (hd : CedarSchema.defaults source = .ok declared)
    (t : Table) (c : Column) (v : Value) (hm : (t, c, v) ∈ declared) :
    ∃ attrs attr, shape.filter (·.1 == t) = [(t, attrs)] ∧ attrs.find? (·.name == c) = some attr ∧
      attr.optional = false ∧ CellChecked attrs c v ∧
      validatePatch shape t (Cedar.Data.Map.make [(c, v)]) = .ok () := by
  obtain ⟨doc, hdoc, ns, hns, e, he, name, hname, rfl, hres, hext, ds, htd, hcv⟩ :=
    CedarSchema.defaults_mem source declared hd t c v hm
  obtain ⟨attrs0, dflts, n, ty, a, hshape, -, hfind, hdv⟩ := CedarSchema.tableDefaults_mem e ds htd c v hcv
  unfold compile compileChars at h
  change (CedarSchema.parseDocumentString source).mapError _ >>= _ = _ at h
  rw [hdoc] at h
  obtain ⟨doc', hdoc', h⟩ := bind_ok h
  cases hdoc'
  obtain ⟨schema, hschema, h⟩ := bind_ok h
  obtain ⟨laid, hlaid, h⟩ := bind_ok h
  obtain ⟨u, hval, h⟩ := bind_ok h
  cases h
  cases u
  obtain ⟨hpath, hl⟩ := layout_laid doc schema shape hlaid ns hns
  have hany : e.annotations.any (·.key == "external") = false := by
    rw [List.any_eq_false]
    intro a ha hk
    have : a ∈ e.annotations.filter (·.key == "external") := List.mem_filter.mpr ⟨ha, hk⟩
    rw [hext] at this
    cases this
  obtain ⟨attributes, hmap, hin⟩ := hl e he hany attrs0 dflts hshape
  rw [hpath] at hres ⊢
  have hmem := hin name hname hres
  obtain ⟨ct, hct, hattr⟩ := mapM_attribute_find schema c attrs0 attributes hmap n false ty hfind
  obtain ⟨-, hdups, hall⟩ := validateSchema_success shape schema hval
  have hfilter := filter_single _ attributes shape hdups hmem
  have hnames := (hall _ _ hmem).1
  have hcell : CellOf ct v ∧ ∃ text, PostgresValue.encode v = .ok text := by
    rcases CedarSchema.defaultValue_ok ty _ v hdv with ⟨rfl, b, rfl⟩ | ⟨rfl, i, rfl⟩ | ⟨rfl, s, rfl, hs⟩
    · cases hct
      exact ⟨.scalar (.bool b), (PostgresValue.encode_ok_iff _).mpr trivial⟩
    · cases hct
      exact ⟨.scalar (.int i), (PostgresValue.encode_ok_iff _).mpr trivial⟩
    · cases hct
      exact ⟨.scalar (.string s), (PostgresValue.encode_ok_iff _).mpr hs⟩
  refine ⟨attributes, _, hfilter, hattr, rfl, ⟨_, hattr, hcell.1, hcell.2⟩, ?_⟩
  obtain ⟨stored, hstored⟩ := hcell.2
  have hacc : acceptsCell ct v = true := (acceptsCell_iff _ _).mpr hcell.1
  have hrow : (Cedar.Data.Map.make [(c, v)] : Row).toList = [(c, v)] := rfl
  unfold validatePatch validateCells
  simp [hfilter, hnames, hrow, hattr, hacc, hstored, bind, Except.bind, pure, Except.pure]

/-! ## What an accepted schema text looks like

`compile` refuses the Cedar forms the storage format cannot hold. The theorems above say what a returned shape passed;
`compile_supported` below says what the document of an accepted text is: no namespace, no common type, and for every
entity declaration that does not carry `@external` no tags, no enum, no name of a built-in type, and attributes that
are written as scalars, sets of scalars or records of scalars. An entity declaration that carries `@external` is not a
table and `layout` passes over it; what such a declaration may hold, if it names at least one type, is
checked by `CedarSchema.elaborate` (`CedarSchema.elaborate_destinations`), and `compile_supported` states that as
well. -/

/-- The written type of a scalar: one of the six built-in names, an extension type qualified with `__cedar`, or the
    unqualified name of one of the tables `tables`. -/
inductive ScalarSource (tables : List Table) : CedarSchema.Ty → Prop where
  | builtin (name : String) (h : name ∈ ["Bool", "Long", "String", "decimal", "datetime", "duration"]) :
      ScalarSource tables (.path [name])
  | qualified (name : String) (h : name ∈ ["decimal", "datetime", "duration"]) :
      ScalarSource tables (.path ["__cedar", name])
  | entity (name : String) (h : (⟨name, []⟩ : Table) ∈ tables) : ScalarSource tables (.path [name])

/-- The written type of a column: a scalar, a set whose element is a scalar, or a record whose attributes are all
    scalars. -/
inductive CellSource (tables : List Table) : CedarSchema.Ty → Prop where
  | scalar (ty : CedarSchema.Ty) (h : ScalarSource tables ty) : CellSource tables ty
  | set (elem : CedarSchema.Ty) (h : ScalarSource tables elem) : CellSource tables (.set elem)
  | record (attrs : List (String × Bool × CedarSchema.Ty)) (defaults : List (String × CedarSchema.Annotation))
      (h : ∀ a ∈ attrs, ScalarSource tables a.2.2) : CellSource tables (.record attrs defaults)

/-- A declaration `layout` accepts, given the tables `tables`: not a common type; an action (of which `layout` reads
    nothing); or an entity declaration that, unless it carries `@external`, has no tags, is not an enum, has no name
    of a built-in type, and whose shape is absent or a record written in place whose attribute types are all
    `CellSource`. -/
def SupportedDecl (tables : List Table) : CedarSchema.Decl → Prop
  | .typeAlias _ => False
  | .action _ => True
  | .entity e => e.annotations.any (·.key == "external") = false →
      e.tags = none ∧ e.enum = none ∧ e.names.any builtinTypeNames.contains = false ∧
      (e.shape = none ∨ ∃ attrs dflts, e.shape = some (.record attrs dflts) ∧ ∀ a ∈ attrs, CellSource tables a.2.2)

private theorem extension_name (name : String) (t : ScalarType) (h : extensionTypes.lookup name = some t) :
    name ∈ ["decimal", "datetime", "duration"] := by
  obtain ⟨k, hm, hk⟩ := lookup_mem _ _ _ h
  have hk' : name = k := eq_of_beq hk
  subst hk'
  simp only [extensionTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

private theorem scalarType_source (schema : Authz.Schema) (ty : CedarSchema.Ty) (t : ScalarType)
    (h : scalarType schema ty = .ok t) : ScalarSource (schema.tables.map Prod.fst) ty := by
  unfold scalarType at h
  split at h
  · exact .builtin _ (by simp)
  · exact .builtin _ (by simp)
  · exact .builtin _ (by simp)
  · split at h
    · rename_i hl
      exact .qualified _ (extension_name _ _ hl)
    · cases h
  · split at h
    · rename_i hl
      have := extension_name _ _ hl
      refine .builtin _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rcases this with h | h | h <;> simp [h]
    · dsimp only at h
      split at h
      · rename_i hany
        obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hany
        refine .entity _ (List.mem_map.mpr ⟨x, hx, ?_⟩)
        exact eq_of_beq hxe
      · cases h
  · cases h

private theorem mapM_ok_all {α β : Type} (f : α → Except String β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ x ∈ l, ∃ y, f x = .ok y := by
  intro l
  induction l with
  | nil => intro _ _ x hx; cases hx
  | cons a rest ih =>
    intro r h x hx
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hbs, _⟩ := bind_ok h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb⟩
    · exact ih bs hbs x hx

private theorem cellType_source (schema : Authz.Schema) (ty : CedarSchema.Ty) (c : CellType)
    (h : cellType schema ty = .ok c) : CellSource (schema.tables.map Prod.fst) ty := by
  unfold cellType at h
  split at h
  · rename_i elem
    cases hs : scalarType schema elem with
    | error e => simp [hs, Functor.map, Except.map] at h
    | ok t => exact .set _ (scalarType_source _ _ _ hs)
  · obtain ⟨fields, hf, _⟩ := bind_ok h
    refine .record _ _ (fun a ha => ?_)
    obtain ⟨y, hy⟩ := mapM_ok_all _ _ _ hf a ha
    obtain ⟨n, o, t⟩ := a
    cases hs : scalarType schema t with
    | error e =>
      exfalso
      simp only [hs, bind, Except.bind] at hy
      split at hy <;> cases hy
    | ok s => exact scalarType_source _ _ _ hs
  · cases hs : scalarType schema ty with
    | error e => simp [hs, Functor.map, Except.map] at h
    | ok t => exact .scalar _ (scalarType_source _ _ _ hs)

/-- `layout` returned: every namespace of the document has the empty path, and every declaration is one `layout`
    accepts, with the scalar entity types among the tables of the schema value. -/
private theorem layout_supported (doc : CedarSchema.Document) (schema : Authz.Schema) (shape : Shape)
    (h : layout doc schema = .ok shape) :
    ∀ ns ∈ doc, ns.path = [] ∧ ∀ d ∈ ns.decls, SupportedDecl (schema.tables.map Prod.fst) d := by
  unfold layout at h
  obtain ⟨r, hr, -⟩ := bind_ok h
  refine (forIn_ok_grow (fun (ns : CedarSchema.Namespace) (_ : Shape) => ns.path = [] ∧
    ∀ d ∈ ns.decls, SupportedDecl (schema.tables.map Prod.fst) d) (fun _ _ _ _ hq => hq) _ doc _ _ ?_ hr).2
  intro ns _ b s hs
  dsimp only at hs
  by_cases hp : ns.path.isEmpty = true
  · simp only [hp, ↓reduceIte] at hs
    obtain ⟨r, hr, hs⟩ := bind_ok hs
    cases hs
    refine (fun hg => ?_) (forIn_ok_grow (fun (d : CedarSchema.Decl) (_ : Shape) =>
      SupportedDecl (schema.tables.map Prod.fst) d) (fun _ _ _ _ hq => hq) _ ns.decls b r ?_ hr)
    · exact ⟨r, rfl, hg.1, by simpa using hp, hg.2⟩
    · intro d hdm b s hs
      split at hs
      · obtain ⟨_, hi, _⟩ := bind_ok hs
        cases hi
      · cases hs
        exact ⟨b, rfl, fun _ hx => hx, trivial⟩
      · rename_i entity
        split at hs
        · rename_i hext
          cases hs
          refine ⟨b, rfl, fun _ hx => hx, fun hne => ?_⟩
          rw [hext] at hne
          cases hne
        · by_cases ht : (entity.tags.isNone && entity.enum.isNone) = true
          · by_cases hb : entity.names.any builtinTypeNames.contains = true
            · simp only [ht, hb, ↓reduceIte] at hs
              obtain ⟨_, hi, _⟩ := bind_ok hs
              cases hi
            · simp only [ht, hb, Bool.false_eq_true, ↓reduceIte] at hs
              have ht' : entity.tags = none ∧ entity.enum = none := by
                simpa [Option.isNone_iff_eq_none] using ht
              have hb' : entity.names.any builtinTypeNames.contains = false := (Bool.not_eq_true _).mp hb
              have hnames : ∀ (attributes : List Attribute) (b r : Shape),
                  (forIn entity.names b fun name (s : Shape) =>
                    if CedarSchema.isReserved [] name = true then
                      (pure (ForInStep.yield s) : Except String (ForInStep Shape))
                    else pure (ForInStep.yield (s ++ [(({ id := name, path := [] } : Table), attributes)]))) =
                    .ok r → ∀ x ∈ b, x ∈ r := by
                intro attributes b r hr
                refine (forIn_ok_grow (fun (_ : String) (_ : Shape) => True)
                  (fun _ _ _ _ _ => trivial) _ entity.names b r ?_ hr).1
                intro name _ b s hs
                split at hs
                · cases hs
                  exact ⟨b, rfl, fun _ hx => hx, trivial⟩
                · cases hs
                  exact ⟨_, rfl, fun x hx => List.mem_append_left _ hx, trivial⟩
              split at hs
              · rename_i hnone
                obtain ⟨attrs0, ha, hs⟩ := bind_ok hs
                obtain ⟨attributes, hattrs, hs⟩ := bind_ok hs
                obtain ⟨r, hr, hs⟩ := bind_ok hs
                cases hs
                exact ⟨r, rfl, hnames attributes b r hr, fun _ => ⟨ht'.1, ht'.2, hb', .inl hnone⟩⟩
              · rename_i attrs1 dflts1 hrec
                obtain ⟨attrs0, ha, hs⟩ := bind_ok hs
                cases ha
                obtain ⟨attributes, hattrs, hs⟩ := bind_ok hs
                obtain ⟨r, hr, hs⟩ := bind_ok hs
                cases hs
                refine ⟨r, rfl, hnames attributes b r hr, fun _ =>
                  ⟨ht'.1, ht'.2, hb', .inr ⟨attrs1, dflts1, hrec, fun a ha => ?_⟩⟩⟩
                obtain ⟨y, hy⟩ := mapM_ok_all _ _ _ hattrs a ha
                obtain ⟨n, o, t⟩ := a
                cases hc : cellType schema t with
                | error e => simp [hc, bind, Except.bind] at hy
                | ok c => exact cellType_source _ _ _ hc
              · obtain ⟨_, hi, _⟩ := bind_ok hs
                cases hi
          · simp only [ht] at hs
            obtain ⟨_, hi, _⟩ := bind_ok hs
            cases hi
  · simp only [hp] at hs
    obtain ⟨_, hi, _⟩ := bind_ok hs
    cases hi

/-- A `for` loop over a list in `Except` whose body only ever continues: a property of the state that every step
    keeps (for the elements of the list) holds of the result. -/
private theorem forIn_ok_keep {α β : Type} (P : β → Prop) (f : α → β → Except String (ForInStep β)) :
    ∀ (l : List α) (b r : β), (∀ a ∈ l, ∀ b s, P b → f a b = .ok s → ∃ r, s = .yield r ∧ P r) → P b →
      forIn l b f = .ok r → P r := by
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
      obtain ⟨b', rfl, hb'⟩ := hf a List.mem_cons_self b s hb hs
      exact ih b' r (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hb' h

/-- `layout` returned: every table of the shape has the empty path and a name that is not a built-in type name. -/
private theorem layout_tables (doc : CedarSchema.Document) (schema : Authz.Schema) (shape : Shape)
    (h : layout doc schema = .ok shape) :
    ∀ x ∈ shape, x.1.path = [] ∧ builtinTypeNames.contains x.1.id = false := by
  unfold layout at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  have hshape : shape = r := by
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h
  subst hshape
  let P : Shape → Prop := fun shape => ∀ x ∈ shape, x.1.path = [] ∧ builtinTypeNames.contains x.1.id = false
  refine forIn_ok_keep P _ doc _ _ ?_ (fun _ hx => by cases hx) hr
  intro ns _ b s hb hs
  dsimp only at hs
  by_cases hp : ns.path.isEmpty = true
  · simp only [hp, ↓reduceIte] at hs
    obtain ⟨r, hr, hs⟩ := bind_ok hs
    cases hs
    refine ⟨r, rfl, forIn_ok_keep P _ ns.decls b r ?_ hb hr⟩
    intro d hdm b s hb hs
    split at hs
    · obtain ⟨_, hi, _⟩ := bind_ok hs
      cases hi
    · cases hs
      exact ⟨b, rfl, hb⟩
    · rename_i entity
      split at hs
      · cases hs
        exact ⟨b, rfl, hb⟩
      · by_cases ht : (entity.tags.isNone && entity.enum.isNone) = true
        · by_cases hbn : entity.names.any builtinTypeNames.contains = true
          · simp only [ht, hbn, ↓reduceIte] at hs
            obtain ⟨_, hi, _⟩ := bind_ok hs
            cases hi
          · simp only [ht, hbn, Bool.false_eq_true, ↓reduceIte] at hs
            have hnames : ∀ (attributes : List Attribute) (b r : Shape), P b →
                (forIn entity.names b fun name (s : Shape) =>
                  if CedarSchema.isReserved [] name = true then
                    (pure (ForInStep.yield s) : Except String (ForInStep Shape))
                  else pure (ForInStep.yield (s ++ [(({ id := name, path := [] } : Table), attributes)]))) =
                  .ok r → P r := by
              intro attributes b r hb hr
              refine forIn_ok_keep P _ entity.names b r ?_ hb hr
              intro name hname b s hb hs
              split at hs
              · cases hs
                exact ⟨b, rfl, hb⟩
              · cases hs
                refine ⟨_, rfl, fun x hx => ?_⟩
                rcases List.mem_append.mp hx with hx | hx
                · exact hb x hx
                · obtain rfl := List.mem_singleton.mp hx
                  refine ⟨rfl, ?_⟩
                  cases hc : builtinTypeNames.contains name with
                  | false => rfl
                  | true => exact absurd (List.any_eq_true.mpr ⟨name, hname, hc⟩) hbn
            split at hs
            · obtain ⟨attrs0, ha, hs⟩ := bind_ok hs
              obtain ⟨attributes, hattrs, hs⟩ := bind_ok hs
              obtain ⟨r, hr, hs⟩ := bind_ok hs
              cases hs
              exact ⟨r, rfl, hnames attributes b r hb hr⟩
            · obtain ⟨attrs0, ha, hs⟩ := bind_ok hs
              obtain ⟨attributes, hattrs, hs⟩ := bind_ok hs
              obtain ⟨r, hr, hs⟩ := bind_ok hs
              cases hs
              exact ⟨r, rfl, hnames attributes b r hb hr⟩
            · obtain ⟨_, hi, _⟩ := bind_ok hs
              cases hi
        · simp only [ht] at hs
          obtain ⟨_, hi, _⟩ := bind_ok hs
          cases hi
  · simp only [hp] at hs
    obtain ⟨_, hi, _⟩ := bind_ok hs
    cases hi

/-- A schema text the actual `compile` accepts. The text parses to a document in which every namespace has the empty
    path (no namespace path) and every declaration is a `SupportedDecl` for the tables of the returned shape: no
    common type; and every entity declaration that does not carry `@external` has no tags, is not an enum, has no
    name of a built-in type, and its attributes are written as scalars, sets of scalars or records of scalars
    (`CellSource`), where a scalar is one of the six built-in names, a `__cedar`-qualified extension type, or the
    name of a table of the shape. Every table of the shape has the empty path and a name that is not a built-in type
    name; `ipaddr` is one of those names and is none of the six, so no attribute of an entity declaration that does not
    carry `@external` is written `ipaddr`. An entity declaration that carries `@external` and names at least one type is a
    `CedarSchema.DestinationDecl`: not an enum, no tags, no parents, and no attribute in a record written in place.
    The only premise is that the actual function returned. Nothing is said about the name of a declaration that
    carries `@external` (it is not compared with the built-in type names), about a shape of it written as a name, or
    about a text that is refused. -/
theorem compile_supported (source : String) (shape : Shape) (h : compile source = .ok shape) :
    ∃ doc, CedarSchema.parseDocumentString source = .ok doc ∧
      (∀ ns ∈ doc, ns.path = [] ∧ ∀ d ∈ ns.decls, SupportedDecl (shape.map Prod.fst) d) ∧
      (∀ t ∈ shape.map Prod.fst, t.path = [] ∧ t.id ∉ builtinTypeNames) ∧
      ∀ ns ∈ doc, ∀ e, CedarSchema.Decl.entity e ∈ ns.decls → e.annotations.any (·.key == "external") = true →
        e.names ≠ [] → CedarSchema.DestinationDecl e := by
  unfold compile compileChars at h
  change (CedarSchema.parseDocumentString source).mapError _ >>= _ = _ at h
  cases hd : CedarSchema.parseDocumentString source with
  | error e => simp [hd, Except.mapError, bind, Except.bind] at h
  | ok doc =>
    rw [hd] at h
    obtain ⟨doc', hdoc', h⟩ := bind_ok h
    cases hdoc'
    obtain ⟨schema, hschema, h⟩ := bind_ok h
    obtain ⟨laid, hlaid, h⟩ := bind_ok h
    obtain ⟨u, hval, h⟩ := bind_ok h
    cases h
    have htables : schema.tables.map Prod.fst = shape.map Prod.fst := by
      rw [← (validateSchema_success shape schema hval).1, List.map_map]
      rfl
    have hel : CedarSchema.elaborate doc = .ok schema := by
      cases hx : CedarSchema.elaborate doc with
      | error e => simp [hx, Except.mapError] at hschema
      | ok s =>
        simp only [hx, Except.mapError] at hschema
        cases hschema
        rfl
    refine ⟨doc, rfl, ?_, ?_, ?_⟩
    · rw [← htables]
      exact layout_supported doc schema shape hlaid
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hpath, hname⟩ := layout_tables doc schema shape hlaid x hx
      refine ⟨hpath, fun hmem => ?_⟩
      have hc : builtinTypeNames.contains x.1.id = true := by simpa using hmem
      rw [hname] at hc
      cases hc
    · intro ns hns e he hany hnames
      refine CedarSchema.elaborate_destinations doc schema hel ns hns e he ?_ hnames
      obtain ⟨a, ha, hk⟩ := List.any_eq_true.mp hany
      intro hnil
      have hm : a ∈ e.annotations.filter (·.key == "external") := List.mem_filter.mpr ⟨ha, hk⟩
      rw [hnil] at hm
      cases hm

end Nyxis.Internal.PostgresShape
