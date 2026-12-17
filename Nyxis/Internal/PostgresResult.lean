import Nyxis.Internal.Postgres
import Nyxis.Internal.PostgresSnapshot
import Nyxis.Internal.IOTrace

/-! Internal extraction of libpq SELECT results (Assumption 1; the conditions for normal termination in Lean, and where a
failed extraction stopped, are proved below).
There is no handler API and no SQL execution here. Assumed of the callers (not a theorem): the caller owns the result
exclusively during extraction and runs its extractions inside one transaction (for the callers,
`PostgresLoad.withSnapshot_success` and `PostgresRun.handleStaged_success`).
-/
namespace Nyxis.Internal.PostgresResult
open LeanPq.Extern Nyxis
open Nyxis.Internal.IOTrace (bind_ok bind_error MapSuccess mapM_success mapM_error)

private def invalid : IO α := throw (IO.userError "Invalid PostgreSQL SELECT result")

/-- An injectable view of a PGresult. `extract` reads only at row and column indices below the counts it read and checked
    (`extract_cells`, for a normal return); other callers are not covered by this. -/
structure Reader where
  status : IO ExecStatus
  rowCount : IO Int
  columnCount : IO Int
  name : Int → IO String
  format : Int → IO Int
  typeOid : Int → IO LeanPq.Oid
  isNull : Int → Int → IO Int
  value : Int → Int → IO String
  byteLength : Int → Int → IO Int

private def native (action : EIO LeanPq.Error α) : IO α :=
  Internal.native "Invalid PostgreSQL SELECT result" action

/-- The pinned upstream lean-pq FFI. Failures do not reveal the result content or server diagnostics. -/
def reader (result : PGresult) : Reader where
  status := native (PqResultStatus result)
  rowCount := native (PqNtuples result)
  columnCount := native (PqNfields result)
  name := fun c => native (PqFname result c)
  format := fun c => native (PqFformat result c)
  typeOid := fun c => native (PqFtype result c)
  isNull := fun r c => native (PqGetisnull result r c)
  value := fun r c => native (PqGetvalue result r c)
  byteLength := fun r c => native (PqGetlength result r c)

/-! Each field of the production `reader` is one libpq call on that result with its failure replaced by the fixed
message (`Internal.Wraps`): it returns exactly what the call returned and ends with the fixed error exactly when the
call failed. What libpq returned for the result is not stated. -/

theorem reader_status (result : PGresult) :
    Internal.Wraps "Invalid PostgreSQL SELECT result" (PqResultStatus result) (reader result).status :=
  Internal.native_wraps _ _

theorem reader_rowCount (result : PGresult) :
    Internal.Wraps "Invalid PostgreSQL SELECT result" (PqNtuples result) (reader result).rowCount :=
  Internal.native_wraps _ _

theorem reader_columnCount (result : PGresult) :
    Internal.Wraps "Invalid PostgreSQL SELECT result" (PqNfields result) (reader result).columnCount :=
  Internal.native_wraps _ _

theorem reader_name (result : PGresult) (c : Int) :
    Internal.Wraps "Invalid PostgreSQL SELECT result" (PqFname result c) ((reader result).name c) :=
  Internal.native_wraps _ _

theorem reader_format (result : PGresult) (c : Int) :
    Internal.Wraps "Invalid PostgreSQL SELECT result" (PqFformat result c) ((reader result).format c) :=
  Internal.native_wraps _ _

theorem reader_typeOid (result : PGresult) (c : Int) :
    Internal.Wraps "Invalid PostgreSQL SELECT result" (PqFtype result c) ((reader result).typeOid c) :=
  Internal.native_wraps _ _

theorem reader_isNull (result : PGresult) (r c : Int) :
    Internal.Wraps "Invalid PostgreSQL SELECT result" (PqGetisnull result r c) ((reader result).isNull r c) :=
  Internal.native_wraps _ _

theorem reader_value (result : PGresult) (r c : Int) :
    Internal.Wraps "Invalid PostgreSQL SELECT result" (PqGetvalue result r c) ((reader result).value r c) :=
  Internal.native_wraps _ _

theorem reader_byteLength (result : PGresult) (r c : Int) :
    Internal.Wraps "Invalid PostgreSQL SELECT result" (PqGetlength result r c) ((reader result).byteLength r c) :=
  Internal.native_wraps _ _

/-- Accepts only the projection of the primary key (OID text) and the table's declared columns in schema order (OID
JSONB), all in text format — the columns `selectTable` lists for the table (that the two lists coincide is read from
the definitions, not stated). Metadata is validated even for an
empty result. NULL is checked before reading a value: libpq returns the empty string both for NULL and for empty text.
The byte length catches C-string truncation. No partial snapshot leaks on failure. Invalid primary keys, cells and
duplicates are also checked.
-/
def extract (schema : Authz.Schema) (table : Db.Table) (r : Reader) :
    IO PostgresSnapshot.Result := do
  let .ok _ := PostgresSql.selectTable schema table | invalid
  let some (_, columns) := schema.tables.find? (fun entry => entry.1 == table) | invalid
  let names := "_nyxis_id" :: columns
  unless (← r.status) == .tuplesOk do invalid
  let rows ← r.rowCount
  let fields ← r.columnCount
  if rows < 0 || fields != Int.ofNat names.length then invalid
  for (name, i) in names.zipIdx do
    let c := Int.ofNat i
    unless (← r.name c) == name && (← r.format c) == 0 &&
        (← r.typeOid c) == (if i == 0 then 25 else 3802) do invalid
  let values ← (List.range rows.toNat).mapM fun i =>
    (List.range names.length).mapM fun j => do
      let row := Int.ofNat i
      let col := Int.ofNat j
      match ← r.isNull row col with
      | 1 => pure none
      | 0 =>
        let text ← r.value row col
        unless (← r.byteLength row col) == Int.ofNat text.utf8ByteSize do invalid
        return some text
      | _ => invalid
  let result : PostgresSnapshot.Result := ⟨names, values⟩
  let .ok _ := PostgresSnapshot.tableRows schema table result | invalid
  return result

/-- If the real extract terminates normally, SELECT generation and the table lookup succeeded, and fetching the status,
row count and column count, the metadata check of all projected columns, and fetching all cells succeeded in this order
in consecutive IO states. The status is tuplesOk, the row count is non-negative, the column count is the number of the
primary key plus the declared columns, the returned result's columns are in that projection order, and the rows are
exactly the fetched values. tableRows restoration of the same returned result also succeeds. The correspondence between
the individual checks inside the loop and the fetched values, and agreement between FFI return values and the external
DB's actual state, are not claimed by this theorem. -/
theorem extract_success (schema : Authz.Schema) (table : Db.Table) (r : Reader)
    (result : PostgresSnapshot.Result) (w w' : Void IO.RealWorld)
    (h : extract schema table r w = .ok result w') :
    ∃ command columns rows decoded w1 w2 w3 w4,
      PostgresSql.selectTable schema table = .ok command ∧
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧
      r.status w = .ok .tuplesOk w1 ∧
      r.rowCount w1 = .ok rows w2 ∧
      r.columnCount w2 = .ok (Int.ofNat ("_nyxis_id" :: columns).length) w3 ∧
      0 ≤ rows ∧
      (forIn ("_nyxis_id" :: columns).zipIdx () fun (name, i) _ => do
        let c := Int.ofNat i
        unless (← r.name c) == name && (← r.format c) == 0 &&
            (← r.typeOid c) == (if i == 0 then 25 else 3802) do invalid
        pure (ForInStep.yield ())) w3 = .ok () w4 ∧
      ((List.range rows.toNat).mapM fun i =>
        (List.range ("_nyxis_id" :: columns).length).mapM fun j => do
          let row := Int.ofNat i
          let col := Int.ofNat j
          match ← r.isNull row col with
          | 1 => pure none
          | 0 =>
            let text ← r.value row col
            unless (← r.byteLength row col) == Int.ofNat text.utf8ByteSize do invalid
            return some text
          | _ => invalid) w4 = .ok result.rows w' ∧
      result.columns = "_nyxis_id" :: columns ∧
      PostgresSnapshot.tableRows schema table result = .ok decoded := by
  unfold extract at h
  cases hc : PostgresSql.selectTable schema table with
  | error e => simp only [hc] at h; cases h
  | ok command =>
    simp only [hc] at h
    cases hf : schema.tables.find? (fun entry => entry.1 == table) with
    | none => simp only [hf] at h; cases h
    | some entry =>
      rcases entry with ⟨found, columns⟩
      simp only [hf] at h
      have hfound : found = table := by
        have := List.find?_some hf
        simpa using this
      subst found
      replace h := (bind_ok _ _ _ _ _).mp h
      rcases h with ⟨status, w1, hs, h⟩
      split at h
      · rename_i ht
        have hs' : status = .tuplesOk := by
          cases status <;> first | rfl | cases ht
        subst status
        replace h := (bind_ok _ _ _ _ _).mp h
        rcases h with ⟨rows, w2, hr, h⟩
        replace h := (bind_ok _ _ _ _ _).mp h
        rcases h with ⟨fields, w3, hn, h⟩
        split at h
        · cases h
        · rename_i hd
          have hd' : 0 ≤ rows ∧ fields = Int.ofNat ("_nyxis_id" :: columns).length := by
            simpa [Bool.or_eq_false_iff] using hd
          obtain ⟨hrows, rfl⟩ := hd'
          replace h := (bind_ok _ _ _ _ _).mp h
          rcases h with ⟨done, w4, hm, h⟩
          cases done
          replace h := (bind_ok _ _ _ _ _).mp h
          rcases h with ⟨values, w5, hv, h⟩
          cases hd : PostgresSnapshot.tableRows schema table ⟨"_nyxis_id" :: columns, values⟩ with
          | error e => simp only [hd] at h; cases h
          | ok decoded =>
            simp only [hd] at h
            change EST.Out.ok _ w5 = EST.Out.ok result w' at h
            cases h
            exact ⟨command, columns, rows, decoded, w1, w2, w3, w4,
              rfl, rfl, hs, hr, hn, hrows, hm, hv, rfl, hd⟩
      · obtain ⟨_, _, he, _⟩ := (bind_ok _ _ _ _ _).mp h
        cases he

/-- Successful metadata reads in projection order, with consecutive IO states. The OID is PostgreSQL text for the
primary key and JSONB for declared attributes. -/
inductive Metadata (r : Reader) :
    List (String × Nat) → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : Metadata r [] w w
  | cons {name i rest w w1 w2 w3 w'} :
      r.name (Int.ofNat i) w = .ok name w1 →
      r.format (Int.ofNat i) w1 = .ok 0 w2 →
      r.typeOid (Int.ofNat i) w2 = .ok (if i == 0 then 25 else 3802) w3 →
      Metadata r rest w3 w' → Metadata r ((name, i) :: rest) w w'

private def metadataStep (r : Reader) (entry : String × Nat) (_ : PUnit) :
    IO (ForInStep PUnit) := do
  let (name, i) := entry
  let c := Int.ofNat i
  unless (← r.name c) == name && (← r.format c) == 0 &&
      (← r.typeOid c) == (if i == 0 then 25 else 3802) do invalid
  pure (.yield ())

private theorem metadataStep_success (r : Reader) (name : String) (i : Nat)
    (w w' : Void IO.RealWorld) (step : ForInStep PUnit)
    (h : metadataStep r (name, i) () w = .ok step w') :
    step = .yield () ∧ ∃ w1 w2,
      r.name (Int.ofNat i) w = .ok name w1 ∧
      r.format (Int.ofNat i) w1 = .ok 0 w2 ∧
      r.typeOid (Int.ofNat i) w2 = .ok (if i == 0 then 25 else 3802) w' := by
  unfold metadataStep at h
  obtain ⟨actualName, w1, hn, h⟩ := (bind_ok _ _ _ _ _).mp h
  obtain ⟨format, w2, hf, h⟩ := (bind_ok _ _ _ _ _).mp h
  obtain ⟨oid, w3, ho, h⟩ := (bind_ok _ _ _ _ _).mp h
  generalize he : (if i == 0 then (25 : LeanPq.Oid) else 3802) = expected at h ⊢
  split at h
  · rename_i hm
    have hm' : actualName = name ∧ format = 0 ∧ oid = expected := by
      simpa [Bool.and_eq_true, and_assoc] using hm
    obtain ⟨hname, hformat, hoid⟩ := hm'
    change EST.Out.ok (ForInStep.yield ()) w3 = EST.Out.ok step w' at h
    cases h
    exact ⟨rfl, w1, w2, hname ▸ hn, hformat ▸ hf, hoid ▸ ho⟩
  · obtain ⟨_, _, he, _⟩ := (bind_ok _ _ _ _ _).mp h
    cases he

/-- If the same metadata loop as in SELECT extraction terminates normally, then in projection order it fetched each
column's name, text format 0, and OID (text for the primary key, JSONB for attributes) and checked them against the
expected values. Each fetch and the next column share consecutive IO states, and an empty projection does not change the
state. This is a proof about the Reader's return values; agreement between the FFI and the external DB is not included.
-/
theorem metadata_success (r : Reader) (entries : List (String × Nat))
    (w w' : Void IO.RealWorld)
    (h : (forIn entries () fun (name, i) _ => do
      let c := Int.ofNat i
      unless (← r.name c) == name && (← r.format c) == 0 &&
          (← r.typeOid c) == (if i == 0 then 25 else 3802) do invalid
      pure (ForInStep.yield ())) w = .ok () w') :
    Metadata r entries w w' := by
  change forIn entries () (metadataStep r) w = .ok () w' at h
  induction entries generalizing w with
  | nil =>
    change EST.Out.ok () w = EST.Out.ok () w' at h
    cases h
    exact .nil _
  | cons entry rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, wm, hs, h⟩ := (bind_ok _ _ _ _ _).mp h
    obtain ⟨he, w1, w2, hn, hf, ho⟩ := metadataStep_success r entry.1 entry.2 w wm step hs
    subst step
    exact .cons hn hf ho (ih wm h)

/-- From normal termination of the real extract, extracts the metadata check of all projected columns that follows
fetching the status, row count and column count. The checked columns are exactly the returned result's columns, and each
name, format and OID matches, from the primary key onward in declaration order. Cell fetching and beyond are handled by
extract_success. -/
theorem extract_metadata (schema : Authz.Schema) (table : Db.Table) (r : Reader)
    (result : PostgresSnapshot.Result) (w w' : Void IO.RealWorld)
    (h : extract schema table r w = .ok result w') :
    ∃ columns rows w1 w2 w3 w4,
      result.columns = "_nyxis_id" :: columns ∧
      r.status w = .ok .tuplesOk w1 ∧
      r.rowCount w1 = .ok rows w2 ∧
      r.columnCount w2 = .ok (Int.ofNat result.columns.length) w3 ∧
      Metadata r result.columns.zipIdx w3 w4 := by
  obtain ⟨command, columns, rows, decoded, w1, w2, w3, w4,
    hc, hf, hs, hr, hn, hrows, hm, hv, hcols, hd⟩ :=
    extract_success schema table r result w w' h
  refine ⟨columns, rows, w1, w2, w3, w4, hcols, hs, hr, ?_, ?_⟩
  · simpa only [hcols] using hn
  · rw [hcols]
    exact metadata_success r _ w3 w4 hm

/-- A successful read of one cell. For NULL, the value and length reads are skipped. For text, the byte length is
checked. -/
inductive Cell (r : Reader) (i j : Nat) :
    Option String → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | null {w w'} : r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok 1 w' →
      Cell r i j none w w'
  | text {text w w1 w2 w'} :
      r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok 0 w1 →
      r.value (Int.ofNat i) (Int.ofNat j) w1 = .ok text w2 →
      r.byteLength (Int.ofNat i) (Int.ofNat j) w2 = .ok (Int.ofNat text.utf8ByteSize) w' →
      Cell r i j (some text) w w'

/-- Reads of one row's cells in column order, with consecutive IO states. -/
inductive Cells (r : Reader) (i : Nat) :
    List Nat → List (Option String) → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : Cells r i [] [] w w
  | cons {j js v vs w wm w'} : Cell r i j v w wm → Cells r i js vs wm w' →
      Cells r i (j :: js) (v :: vs) w w'

/-- Rows in input order. Each row reads the same columns in order. -/
inductive Rows (r : Reader) (columns : List Nat) :
    List Nat → List (List (Option String)) → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : Rows r columns [] [] w w
  | cons {i is row rows w wm w'} : Cells r i columns row w wm →
      Rows r columns is rows wm w' → Rows r columns (i :: is) (row :: rows) w w'

private def cellRead (r : Reader) (i j : Nat) : IO (Option String) := do
  let row := Int.ofNat i
  let col := Int.ofNat j
  match ← r.isNull row col with
  | 1 => pure none
  | 0 =>
    let text ← r.value row col
    unless (← r.byteLength row col) == Int.ofNat text.utf8ByteSize do invalid
    return some text
  | _ => invalid

private theorem cellRead_success (r : Reader) (i j : Nat) (v : Option String)
    (w w' : Void IO.RealWorld) (h : cellRead r i j w = .ok v w') :
    Cell r i j v w w' := by
  unfold cellRead at h
  obtain ⟨flag, w1, hn, h⟩ := (bind_ok _ _ _ _ _).mp h
  split at h
  · change EST.Out.ok none w1 = EST.Out.ok v w' at h
    cases h
    exact .null hn
  · obtain ⟨text, w2, hv, h⟩ := (bind_ok _ _ _ _ _).mp h
    obtain ⟨length, w3, hl, h⟩ := (bind_ok _ _ _ _ _).mp h
    split at h
    · rename_i he
      have he' : length = Int.ofNat text.utf8ByteSize := by simpa using he
      change EST.Out.ok (some text) w3 = EST.Out.ok v w' at h
      cases h
      exact .text hn hv (he' ▸ hl)
    · obtain ⟨_, _, he, _⟩ := (bind_ok _ _ _ _ _).mp h
      cases he
  · cases h

private theorem cells_of_map (r : Reader) (i : Nat) (js values)
    (w w' : Void IO.RealWorld)
    (h : MapSuccess (cellRead r i) js values w w') : Cells r i js values w w' := by
  induction h with
  | nil => exact .nil _
  | cons hs ht ih => exact .cons (cellRead_success _ _ _ _ _ _ hs) ih

private theorem rows_of_map (r : Reader) (columns : List Nat) (indices values)
    (w w' : Void IO.RealWorld)
    (h : MapSuccess (fun i => columns.mapM (cellRead r i)) indices values w w') :
    Rows r columns indices values w w' := by
  induction h with
  | nil => exact .nil _
  | cons hs ht ih => exact .cons (cells_of_map _ _ _ _ _ _ (mapM_success _ _ _ _ _ hs)) ih

/-- If the nested mapM fetches all cells normally, the NULL check succeeds in the input row and column order, and for
non-NULL cells fetching the value and checking the UTF-8 byte length also succeed. Each fetch shares consecutive IO
states, and a returned cell is none for NULL and otherwise the fetched string. This is a claim about the Reader's return
values; agreement with the external DB's actual state is not included. -/
theorem cells_success (r : Reader) (indices columns : List Nat) (values)
    (w w' : Void IO.RealWorld)
    (h : (indices.mapM fun i => columns.mapM fun j => do
      let row := Int.ofNat i
      let col := Int.ofNat j
      match ← r.isNull row col with
      | 1 => pure none
      | 0 =>
        let text ← r.value row col
        unless (← r.byteLength row col) == Int.ofNat text.utf8ByteSize do invalid
        return some text
      | _ => invalid) w = .ok values w') :
    Rows r columns indices values w w' :=
  rows_of_map r columns indices values w w' (mapM_success _ _ _ _ _ h)

private theorem cells_length (r : Reader) (i js values w w')
    (h : Cells r i js values w w') : values.length = js.length := by
  induction h with
  | nil => rfl
  | cons hs ht ih => simp only [List.length_cons, ih]

/-- A successful sequence of cell fetches preserves the row count, and every returned row's column count equals the
number of input columns. This includes the empty matrix. A NULL cell also counts as one column. -/
theorem rows_dimensions (r : Reader) (columns indices values w w')
    (h : Rows r columns indices values w w') :
    values.length = indices.length ∧ ∀ row ∈ values, row.length = columns.length := by
  induction h with
  | nil => simp
  | cons hs ht ih =>
    exact ⟨congrArg Nat.succ ih.1, by
      intro row hm
      rcases List.mem_cons.mp hm with he | hm
      · subst row; exact cells_length _ _ _ _ _ _ hs
      · exact ih.2 row hm⟩

/-- From normal termination of the real extract, extracts the correspondence between every cell's NULL/value/byte length
and the returned value, in consecutive IO states in row and column order. The returned row count matches the Reader's
non-negative row count, and each returned row's column count matches the number of returned projected columns. Nothing
is claimed about cell decoding or the external DB's actual state. -/
theorem extract_cells (schema : Authz.Schema) (table : Db.Table) (r : Reader)
    (result : PostgresSnapshot.Result) (w w' : Void IO.RealWorld)
    (h : extract schema table r w = .ok result w') :
    ∃ rows w1 w2 w3 wm,
      r.status w = .ok .tuplesOk w1 ∧
      r.rowCount w1 = .ok rows w2 ∧
      r.columnCount w2 = .ok (Int.ofNat result.columns.length) w3 ∧
      0 ≤ rows ∧ Metadata r result.columns.zipIdx w3 wm ∧
      Rows r (List.range result.columns.length) (List.range rows.toNat) result.rows wm w' ∧
      result.rows.length = rows.toNat ∧
      (∀ row ∈ result.rows, row.length = result.columns.length) := by
  obtain ⟨command, columns, rows, decoded, w1, w2, w3, w4,
    hc, hf, hs, hr, hn, hrows, hm, hv, hcols, hd⟩ :=
    extract_success schema table r result w w' h
  have ht := cells_success r (List.range rows.toNat)
    (List.range ("_nyxis_id" :: columns).length) result.rows w4 w' hv
  rw [← hcols] at ht
  obtain ⟨hlen, hwidth⟩ := rows_dimensions _ _ _ _ _ _ ht
  exact ⟨rows, w1, w2, w3, w4, hs, hr, by simpa only [hcols] using hn, hrows,
    by rw [hcols]; exact metadata_success r _ w3 w4 hm,
    ht, by simpa using hlen, by simpa using hwidth⟩

private theorem invalid_error {α : Type} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : (invalid : IO α) w = .error e w') :
    e = IO.userError "Invalid PostgreSQL SELECT result" ∧ w' = w := by
  change EST.Out.error _ _ = EST.Out.error _ _ at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem invalid_bind_error {α β : Type} {f : α → IO β} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ((invalid : IO α) >>= f) w = .error e w') :
    e = IO.userError "Invalid PostgreSQL SELECT result" ∧ w' = w := by
  rcases (bind_error _ _ _ _ _).mp h with hf | ⟨_, _, hf, _⟩
  · exact invalid_error hf
  · change EST.Out.error _ _ = EST.Out.ok _ _ at hf
    cases hf

/-- Where the metadata check of the projected column `i` (expected name `name`) that ended with the error `e` stopped,
    from the state `w` to the state `w'`. One of the three Reader calls failed with that error (`nameFailed`,
    `formatFailed`, `oidFailed`), the calls before it having returned in consecutive IO states in the order name →
    format → OID; or all three returned and the check refused what they returned with the fixed error and without any
    further IO (`mismatch`): the name is not the expected one, the format is not text (0), or the OID is not text for
    the primary key / JSONB for an attribute. -/
inductive MetadataFailed (r : Reader) (name : String) (i : Nat) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop where
  | nameFailed : r.name (Int.ofNat i) w = .error e w' → MetadataFailed r name i w e w'
  | formatFailed (actual w1) :
      r.name (Int.ofNat i) w = .ok actual w1 → r.format (Int.ofNat i) w1 = .error e w' →
      MetadataFailed r name i w e w'
  | oidFailed (actual format w1 w2) :
      r.name (Int.ofNat i) w = .ok actual w1 → r.format (Int.ofNat i) w1 = .ok format w2 →
      r.typeOid (Int.ofNat i) w2 = .error e w' → MetadataFailed r name i w e w'
  | mismatch (actual format oid w1 w2) :
      r.name (Int.ofNat i) w = .ok actual w1 → r.format (Int.ofNat i) w1 = .ok format w2 →
      r.typeOid (Int.ofNat i) w2 = .ok oid w' →
      ¬(actual = name ∧ format = 0 ∧ oid = (if i == 0 then 25 else 3802)) →
      e = IO.userError "Invalid PostgreSQL SELECT result" → MetadataFailed r name i w e w'

private theorem metadataStep_error (r : Reader) (name : String) (i : Nat)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : metadataStep r (name, i) () w = .error e w') : MetadataFailed r name i w e w' := by
  unfold metadataStep at h
  rcases (bind_error _ _ _ _ _).mp h with hn | ⟨actual, w1, hn, h1⟩
  · exact .nameFailed hn
  · rcases (bind_error _ _ _ _ _).mp h1 with hf | ⟨format, w2, hf, h2⟩
    · exact .formatFailed actual w1 hn hf
    · rcases (bind_error _ _ _ _ _).mp h2 with ho | ⟨oid, w3, ho, h3⟩
      · exact .oidFailed actual format w1 w2 hn hf ho
      · generalize he : (if i == 0 then (25 : LeanPq.Oid) else 3802) = expected at h3
        split at h3
        · change EST.Out.ok _ _ = EST.Out.error _ _ at h3
          cases h3
        · rename_i hm
          obtain ⟨hfix, hw⟩ := invalid_bind_error h3
          rw [hw]
          refine .mismatch actual format oid w1 w2 hn hf ho ?_ hfix
          rintro ⟨ha, hb, hc⟩
          rw [he] at hc
          apply hm
          simp [ha, hb, hc]

/-- If the same metadata loop as in SELECT extraction ends with an error, it stopped at exactly one projected column:
    the columns before it were fetched and checked in projection order in consecutive IO states (`Metadata`), the check
    of that column failed from the state they left (`MetadataFailed`: one Reader call failed, or the fixed refusal of
    what the three calls returned), and no Reader call was made for the columns after it. A claim about the Reader's
    return values; what the FFI behind the Reader does is not included. -/
theorem metadata_error (r : Reader) (entries : List (String × Nat))
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : (forIn entries () fun (name, i) _ => do
      let c := Int.ofNat i
      unless (← r.name c) == name && (← r.format c) == 0 &&
          (← r.typeOid c) == (if i == 0 then 25 else 3802) do invalid
      pure (ForInStep.yield ())) w = .error e w') :
    ∃ before name i after wm,
      entries = before ++ (name, i) :: after ∧ Metadata r before w wm ∧ MetadataFailed r name i wm e w' := by
  change forIn entries () (metadataStep r) w = .error e w' at h
  induction entries generalizing w with
  | nil =>
    change EST.Out.ok () w = EST.Out.error e w' at h
    cases h
  | cons entry rest ih =>
    rw [List.forIn_cons] at h
    rcases (bind_error _ _ _ _ _).mp h with hs | ⟨step, wm, hs, h1⟩
    · exact ⟨[], entry.1, entry.2, rest, w, rfl, .nil _, metadataStep_error r entry.1 entry.2 w w' e hs⟩
    · obtain ⟨hstep, w1, w2, hn, hf, ho⟩ := metadataStep_success r entry.1 entry.2 w wm step hs
      rw [hstep] at h1
      obtain ⟨before, name, i, after, wk, hxs, hb, hfail⟩ := ih wm h1
      exact ⟨entry :: before, name, i, after, wk, by rw [hxs]; rfl, .cons hn hf ho hb, hfail⟩

/-- Where the read of the cell in row `i`, column `j` that ended with the error `e` stopped, from the state `w` to the
    state `w'`. One of the Reader calls failed with that error (`nullFailed`, `valueFailed`, `lengthFailed`), the calls
    before it having returned in consecutive IO states in the order NULL flag → value → byte length; or a check refused
    what the calls returned with the fixed error and without any further IO: the NULL flag is neither 1 nor 0 (`flag`;
    the value was not read), or the byte length differs from the UTF-8 size of the value read (`length`). -/
inductive CellFailed (r : Reader) (i j : Nat) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop where
  | nullFailed : r.isNull (Int.ofNat i) (Int.ofNat j) w = .error e w' → CellFailed r i j w e w'
  | flag (flag) :
      r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok flag w' → flag ≠ 1 → flag ≠ 0 →
      e = IO.userError "Invalid PostgreSQL SELECT result" → CellFailed r i j w e w'
  | valueFailed (w1) :
      r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok 0 w1 →
      r.value (Int.ofNat i) (Int.ofNat j) w1 = .error e w' → CellFailed r i j w e w'
  | lengthFailed (text w1 w2) :
      r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok 0 w1 →
      r.value (Int.ofNat i) (Int.ofNat j) w1 = .ok text w2 →
      r.byteLength (Int.ofNat i) (Int.ofNat j) w2 = .error e w' → CellFailed r i j w e w'
  | length (text length w1 w2) :
      r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok 0 w1 →
      r.value (Int.ofNat i) (Int.ofNat j) w1 = .ok text w2 →
      r.byteLength (Int.ofNat i) (Int.ofNat j) w2 = .ok length w' →
      length ≠ Int.ofNat text.utf8ByteSize →
      e = IO.userError "Invalid PostgreSQL SELECT result" → CellFailed r i j w e w'

private theorem cellRead_error (r : Reader) (i j : Nat) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : cellRead r i j w = .error e w') : CellFailed r i j w e w' := by
  unfold cellRead at h
  rcases (bind_error _ _ _ _ _).mp h with hn | ⟨flag, w1, hn, h1⟩
  · exact .nullFailed hn
  · split at h1
    · change EST.Out.ok _ _ = EST.Out.error _ _ at h1
      cases h1
    · rcases (bind_error _ _ _ _ _).mp h1 with hv | ⟨text, w2, hv, h2⟩
      · exact .valueFailed w1 hn hv
      · rcases (bind_error _ _ _ _ _).mp h2 with hl | ⟨length, w3, hl, h3⟩
        · exact .lengthFailed text w1 w2 hn hv hl
        · split at h3
          · change EST.Out.ok _ _ = EST.Out.error _ _ at h3
            cases h3
          · rename_i hne
            obtain ⟨hfix, hw⟩ := invalid_bind_error h3
            rw [hw]
            exact .length text length w1 w2 hn hv hl (by intro heq; exact hne (by simp [heq])) hfix
    · rename_i hx1 hx0
      obtain ⟨hfix, hw⟩ := invalid_error h1
      rw [hw]
      exact .flag flag hn (fun hh => hx1 hh) (fun hh => hx0 hh) hfix

/-- If the nested mapM that fetches all cells ends with an error, it stopped at exactly one cell: the rows before its
    row were read completely in input order (`Rows`), the cells before it in its row were read in column order from the
    state those rows left (`Cells`), the read of that cell failed from the state they left (`CellFailed`: one Reader
    call failed, or one fixed refusal), and no Reader call was made for the cells and rows after it. A claim about the
    Reader's return values; what the FFI behind the Reader does is not included. -/
theorem cells_error (r : Reader) (indices columns : List Nat)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : (indices.mapM fun i => columns.mapM fun j => do
      let row := Int.ofNat i
      let col := Int.ofNat j
      match ← r.isNull row col with
      | 1 => pure none
      | 0 =>
        let text ← r.value row col
        unless (← r.byteLength row col) == Int.ofNat text.utf8ByteSize do invalid
        return some text
      | _ => invalid) w = .error e w') :
    ∃ rowsBefore i rowsAfter values wm colsBefore j colsAfter cells wk,
      indices = rowsBefore ++ i :: rowsAfter ∧ Rows r columns rowsBefore values w wm ∧
      columns = colsBefore ++ j :: colsAfter ∧ Cells r i colsBefore cells wm wk ∧
      CellFailed r i j wk e w' := by
  obtain ⟨rb, i, ra, values, wm, hi, hrows, hrow⟩ :=
    mapM_error (fun i => columns.mapM (cellRead r i)) indices w w' e h
  obtain ⟨cb, j, ca, cells, wk, hj, hcells, hcell⟩ := mapM_error (cellRead r i) columns wm w' e hrow
  exact ⟨rb, i, ra, values, wm, cb, j, ca, cells, wk, hi, rows_of_map _ _ _ _ _ _ hrows, hj,
    cells_of_map _ _ _ _ _ _ hcells, cellRead_error _ _ _ _ _ _ hcell⟩

/-- The three counts every later step of `extract` depends on were read in consecutive IO states from `w` to `w3`: the
    status is tuplesOk, the row count is `rows` and is non-negative, and the column count is the number of the primary
    key plus the declared `columns`. -/
def Counted (r : Reader) (columns : List String) (rows : Int) (w w3 : Void IO.RealWorld) : Prop :=
  ∃ w1 w2, r.status w = .ok .tuplesOk w1 ∧ r.rowCount w1 = .ok rows w2 ∧
    r.columnCount w2 = .ok (Int.ofNat ("_nyxis_id" :: columns).length) w3 ∧ 0 ≤ rows

/-- Where an `extract` that ended with the error `e` stopped, from the state `w` to the state `w'`. Before any Reader
    call, SELECT generation for the table failed (`select`) or the table is not in the schema (`table`): the fixed
    error, the IO state unchanged. Otherwise the table's declared `columns` were found and one of these holds (the constructors are not stated to
    exclude one another, `ExtractFailed.not_determined`; the named form `ExtractFailed.At` is unique).
    A Reader call for the status, the row count or the column count failed with that error (`statusFailed`,
    `rowsFailed`, `columnsFailed`). A check refused what those calls returned, with the fixed error and no further IO:
    the status is not tuplesOk (`status`), or the row count is negative or the column count is not the number of
    projected columns (`shape`). The metadata check stopped at exactly one projected column after the columns before
    it passed (`metadata`). The cell reads stopped at exactly one cell after all metadata passed and the rows and
    cells before it were read (`cell`). Or every Reader call returned and every check passed, and the fetched result
    does not restore to rows of the table (`PostgresSnapshot.tableRows`), refused with the fixed error and no further
    IO (`decode`). In every case the steps before the stopping point succeeded in consecutive IO states in the order
    status → row count → column count → metadata → cells, and no Reader call was made after it. -/
inductive ExtractFailed (schema : Authz.Schema) (table : Db.Table) (r : Reader) (w : Void IO.RealWorld)
    (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | select (err) :
      PostgresSql.selectTable schema table = .error err →
      e = IO.userError "Invalid PostgreSQL SELECT result" → w' = w → ExtractFailed schema table r w e w'
  | table :
      schema.tables.find? (fun entry => entry.1 == table) = none →
      e = IO.userError "Invalid PostgreSQL SELECT result" → w' = w → ExtractFailed schema table r w e w'
  | statusFailed (columns) :
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) →
      r.status w = .error e w' → ExtractFailed schema table r w e w'
  | status (columns status) :
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) →
      r.status w = .ok status w' → status ≠ .tuplesOk →
      e = IO.userError "Invalid PostgreSQL SELECT result" → ExtractFailed schema table r w e w'
  | rowsFailed (columns w1) :
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) →
      r.status w = .ok .tuplesOk w1 → r.rowCount w1 = .error e w' → ExtractFailed schema table r w e w'
  | columnsFailed (columns rows w1 w2) :
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) →
      r.status w = .ok .tuplesOk w1 → r.rowCount w1 = .ok rows w2 → r.columnCount w2 = .error e w' →
      ExtractFailed schema table r w e w'
  | shape (columns rows fields w1 w2) :
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) →
      r.status w = .ok .tuplesOk w1 → r.rowCount w1 = .ok rows w2 → r.columnCount w2 = .ok fields w' →
      ¬(0 ≤ rows ∧ fields = Int.ofNat ("_nyxis_id" :: columns).length) →
      e = IO.userError "Invalid PostgreSQL SELECT result" → ExtractFailed schema table r w e w'
  | metadata (columns rows w3 before name i after wm) :
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) →
      Counted r columns rows w w3 →
      ("_nyxis_id" :: columns).zipIdx = before ++ (name, i) :: after →
      Metadata r before w3 wm → MetadataFailed r name i wm e w' → ExtractFailed schema table r w e w'
  | cell (columns rows w3 w4 rowsBefore i rowsAfter values wm colsBefore j colsAfter cells wk) :
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) →
      Counted r columns rows w w3 →
      Metadata r ("_nyxis_id" :: columns).zipIdx w3 w4 →
      List.range rows.toNat = rowsBefore ++ i :: rowsAfter →
      Rows r (List.range ("_nyxis_id" :: columns).length) rowsBefore values w4 wm →
      List.range ("_nyxis_id" :: columns).length = colsBefore ++ j :: colsAfter →
      Cells r i colsBefore cells wm wk → CellFailed r i j wk e w' → ExtractFailed schema table r w e w'
  | decode (columns rows w3 w4 values err) :
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) →
      Counted r columns rows w w3 →
      Metadata r ("_nyxis_id" :: columns).zipIdx w3 w4 →
      Rows r (List.range ("_nyxis_id" :: columns).length) (List.range rows.toNat) values w4 w' →
      PostgresSnapshot.tableRows schema table ⟨"_nyxis_id" :: columns, values⟩ = .error err →
      e = IO.userError "Invalid PostgreSQL SELECT result" → ExtractFailed schema table r w e w'

/-- If the real extract ends with an error, it stopped at a place of `ExtractFailed`: a refusal before any
    Reader call, one failed Reader call, or one fixed refusal of what the calls before it returned. The error is that
    Reader call's error or the fixed error, and the final state is the one the stopping point left. That the place is
    the only one is `extract_error_unique` below. What the FFI behind the Reader does (so also whether the external
    DB's state is what was read) is not stated. -/
theorem extract_error (schema : Authz.Schema) (table : Db.Table) (r : Reader)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : extract schema table r w = .error e w') : ExtractFailed schema table r w e w' := by
  unfold extract at h
  cases hc : PostgresSql.selectTable schema table with
  | error err =>
    simp only [hc] at h
    obtain ⟨hfix, hw⟩ := invalid_error h
    exact .select err hc hfix hw
  | ok command =>
    simp only [hc] at h
    cases hf : schema.tables.find? (fun entry => entry.1 == table) with
    | none =>
      simp only [hf] at h
      obtain ⟨hfix, hw⟩ := invalid_error h
      exact .table hf hfix hw
    | some entry =>
      rcases entry with ⟨found, columns⟩
      simp only [hf] at h
      have hfound : found = table := by
        have := List.find?_some hf
        simpa using this
      subst found
      rcases (bind_error _ _ _ _ _).mp h with hs | ⟨status, w1, hs, h1⟩
      · exact .statusFailed columns hf hs
      · split at h1
        · rename_i ht
          have hs' : status = .tuplesOk := by
            cases status <;> first | rfl | cases ht
          rw [hs'] at hs
          rcases (bind_error _ _ _ _ _).mp h1 with hr | ⟨rows, w2, hr, h2⟩
          · exact .rowsFailed columns w1 hf hs hr
          · rcases (bind_error _ _ _ _ _).mp h2 with hn | ⟨fields, w3, hn, h3⟩
            · exact .columnsFailed columns rows w1 w2 hf hs hr hn
            · split at h3
              · rename_i hd
                obtain ⟨hfix, hw⟩ := invalid_bind_error h3
                rw [hw]
                refine .shape columns rows fields w1 w2 hf hs hr hn ?_ hfix
                rintro ⟨h0, hfe⟩
                simp [Int.not_lt.mpr h0, hfe] at hd
              · rename_i hd
                have hd' : 0 ≤ rows ∧ fields = Int.ofNat ("_nyxis_id" :: columns).length := by
                  simpa [Bool.or_eq_false_iff] using hd
                obtain ⟨hrows, hfields⟩ := hd'
                rw [hfields] at hn
                have hcount : Counted r columns rows w w3 := ⟨w1, w2, hs, hr, hn, hrows⟩
                rcases (bind_error _ _ _ _ _).mp h3 with hm | ⟨done, w4, hm, h4⟩
                · obtain ⟨before, name, i, after, wm, hxs, hb, hfail⟩ := metadata_error r _ w3 w' e hm
                  exact .metadata columns rows w3 before name i after wm hf hcount hxs hb hfail
                · have hmeta := metadata_success r _ w3 w4 hm
                  rcases (bind_error _ _ _ _ _).mp h4 with hv | ⟨values, w5, hv, h5⟩
                  · obtain ⟨rb, i, ra, vs, wm, cb, j, ca, cells, wk, hi, hrowsB, hj, hcells, hcell⟩ :=
                      cells_error r _ _ w4 w' e hv
                    exact .cell columns rows w3 w4 rb i ra vs wm cb j ca cells wk hf hcount hmeta
                      hi hrowsB hj hcells hcell
                  · have hall := cells_success r _ _ values w4 w5 hv
                    cases hd2 : PostgresSnapshot.tableRows schema table ⟨"_nyxis_id" :: columns, values⟩ with
                    | error err =>
                      simp only [hd2] at h5
                      obtain ⟨hfix, hw⟩ := invalid_error h5
                      rw [hw]
                      exact .decode columns rows w3 w4 values err hf hcount hmeta hall hd2 hfix
                    | ok decoded =>
                      simp only [hd2] at h5
                      change EST.Out.ok _ _ = EST.Out.error _ _ at h5
                      cases h5
        · obtain ⟨hfix, hw⟩ := invalid_bind_error h1
          rename_i ht
          rw [hw]
          exact .status columns status hf hs (by intro heq; exact ht (by rw [heq]; rfl)) hfix


/-! ## The failure cases are exclusive, and the stopping place is unique

Every Reader call is a function of the IO state it starts from, so from one starting state a failed check stops at one
place only. The predicates above say where a failure stopped; the statements below name the place (`…Stop`, `….At`)
and say that it, the error and the final state are determined by the starting state. -/

/-- The places at which the metadata check of one projected column can stop: a failed Reader call for the name, the
    format or the OID, or the fixed refusal of what the three calls returned. -/
inductive MetadataStop where
  | name | format | oid | mismatch
  deriving DecidableEq, Repr

/-- `MetadataFailed` with the place named: what holds when the check of column `i` stopped at the given place. The four
    cases are the four constructors of `MetadataFailed` (`MetadataFailed.iff_at`). -/
def MetadataFailed.At (r : Reader) (name : String) (i : Nat) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : MetadataStop → Prop
  | .name => r.name (Int.ofNat i) w = .error e w'
  | .format => ∃ actual w1, r.name (Int.ofNat i) w = .ok actual w1 ∧ r.format (Int.ofNat i) w1 = .error e w'
  | .oid => ∃ actual format w1 w2, r.name (Int.ofNat i) w = .ok actual w1 ∧
      r.format (Int.ofNat i) w1 = .ok format w2 ∧ r.typeOid (Int.ofNat i) w2 = .error e w'
  | .mismatch => ∃ actual format oid w1 w2, r.name (Int.ofNat i) w = .ok actual w1 ∧
      r.format (Int.ofNat i) w1 = .ok format w2 ∧ r.typeOid (Int.ofNat i) w2 = .ok oid w' ∧
      ¬(actual = name ∧ format = 0 ∧ oid = (if i == 0 then 25 else 3802)) ∧
      e = IO.userError "Invalid PostgreSQL SELECT result"

/-- `MetadataFailed` is exactly: stopped at one of the four places. -/
theorem MetadataFailed.iff_at {r : Reader} {name : String} {i : Nat} {w w' : Void IO.RealWorld} {e : IO.Error} :
    MetadataFailed r name i w e w' ↔ ∃ stop, MetadataFailed.At r name i w e w' stop := by
  constructor
  · intro h
    cases h with
    | nameFailed h => exact ⟨.name, h⟩
    | formatFailed a w1 hn hf => exact ⟨.format, a, w1, hn, hf⟩
    | oidFailed a f w1 w2 hn hf ho => exact ⟨.oid, a, f, w1, w2, hn, hf, ho⟩
    | mismatch a f o w1 w2 hn hf ho hm he => exact ⟨.mismatch, a, f, o, w1, w2, hn, hf, ho, hm, he⟩
  · rintro ⟨stop, h⟩
    cases stop with
    | name => exact .nameFailed h
    | format => obtain ⟨a, w1, hn, hf⟩ := h; exact .formatFailed a w1 hn hf
    | oid => obtain ⟨a, f, w1, w2, hn, hf, ho⟩ := h; exact .oidFailed a f w1 w2 hn hf ho
    | mismatch => obtain ⟨a, f, o, w1, w2, hn, hf, ho, hm, he⟩ := h; exact .mismatch a f o w1 w2 hn hf ho hm he

/-- The four cases of `MetadataFailed` are exclusive: from one starting state the check of one column stops at one
    place only, with one error and one final state. -/
theorem MetadataFailed.At.unique {r : Reader} {name : String} {i : Nat} {w w' w₂ : Void IO.RealWorld}
    {e e₂ : IO.Error} {stop stop₂ : MetadataStop}
    (h : MetadataFailed.At r name i w e w' stop) (h₂ : MetadataFailed.At r name i w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop <;> cases stop₂ <;> simp only [MetadataFailed.At] at h h₂ <;> grind

/-- A column whose three reads returned the expected values did not fail its check. -/
theorem MetadataFailed.not_passed {r : Reader} {name : String} {i : Nat} {w w1 w2 w3 w' : Void IO.RealWorld}
    {e : IO.Error} (hn : r.name (Int.ofNat i) w = .ok name w1) (hf : r.format (Int.ofNat i) w1 = .ok 0 w2)
    (ho : r.typeOid (Int.ofNat i) w2 = .ok (if i == 0 then 25 else 3802) w3) :
    ¬MetadataFailed r name i w e w' := by
  intro h
  cases h <;> grind

/-- The state a passed metadata check leaves is determined by the state it starts from. -/
theorem Metadata.unique {r : Reader} {entries : List (String × Nat)} {w w1 w2 : Void IO.RealWorld}
    (h : Metadata r entries w w1) (h₂ : Metadata r entries w w2) : w1 = w2 := by
  induction h with
  | nil => cases h₂; rfl
  | cons hn hf ho _ ih =>
    cases h₂ with
    | cons hn₂ hf₂ ho₂ hr₂ =>
      rw [hn] at hn₂; cases hn₂
      rw [hf] at hf₂; cases hf₂
      rw [ho] at ho₂; cases ho₂
      exact ih hr₂

/-- A metadata check that passed all its columns did not fail at any of them. -/
theorem Metadata.not_failed {r : Reader} {before after : List (String × Nat)} {name : String} {i : Nat}
    {w w4 wm w' : Void IO.RealWorld} {e : IO.Error}
    (hall : Metadata r (before ++ (name, i) :: after) w w4) (hb : Metadata r before w wm) :
    ¬MetadataFailed r name i wm e w' := by
  induction hb generalizing w4 with
  | nil => cases hall with | cons hn hf ho _ => exact MetadataFailed.not_passed hn hf ho
  | cons hn hf ho _ ih =>
    cases hall with
    | cons hn₂ hf₂ ho₂ hr₂ =>
      rw [hn] at hn₂; cases hn₂
      rw [hf] at hf₂; cases hf₂
      rw [ho] at ho₂; cases ho₂
      exact ih hr₂

/-- The column at which a failed metadata loop stopped is unique (the split `metadata_error` gives): two splits of the
    same entries, each with the columns before it passed from the same starting state and the check of its column
    failed, are the same split, with the same error and final state. -/
theorem Metadata.stop_unique {r : Reader} {before before₂ after after₂ : List (String × Nat)}
    {name name₂ : String} {i i₂ : Nat} {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hs : before ++ (name, i) :: after = before₂ ++ (name₂, i₂) :: after₂)
    (hb : Metadata r before w wm) (hf : MetadataFailed r name i wm e w')
    (hb₂ : Metadata r before₂ w wm₂) (hf₂ : MetadataFailed r name₂ i₂ wm₂ e₂ w₂) :
    before = before₂ ∧ name = name₂ ∧ i = i₂ ∧ after = after₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ := by
  induction hb generalizing before₂ with
  | nil =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      obtain ⟨s, hs⟩ := MetadataFailed.iff_at.mp hf
      obtain ⟨s₂, hs₂⟩ := MetadataFailed.iff_at.mp hf₂
      obtain ⟨-, he, hw⟩ := hs.unique hs₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, he, hw⟩
    | cons hn hfm ho _ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hs
      exact absurd hf (MetadataFailed.not_passed hn hfm ho)
  | cons hn hfm ho _ ih =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hs
      exact absurd hf₂ (MetadataFailed.not_passed hn hfm ho)
    | cons hn₂ hfm₂ ho₂ hr₂ =>
      simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, hs⟩ := hs
      rw [hn] at hn₂; cases hn₂
      rw [hfm] at hfm₂; cases hfm₂
      rw [ho] at ho₂; cases ho₂
      obtain ⟨rfl, h⟩ := ih hs hf hr₂
      exact ⟨rfl, h⟩

/-- The places at which the read of one cell can stop: a failed Reader call for the NULL flag, the value or the byte
    length, or one of the two fixed refusals. -/
inductive CellStop where
  | nullFailed | flag | valueFailed | lengthFailed | length
  deriving DecidableEq, Repr

/-- `CellFailed` with the place named. The five cases are the five constructors of `CellFailed`
    (`CellFailed.iff_at`). -/
def CellFailed.At (r : Reader) (i j : Nat) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) :
    CellStop → Prop
  | .nullFailed => r.isNull (Int.ofNat i) (Int.ofNat j) w = .error e w'
  | .flag => ∃ flag, r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok flag w' ∧ flag ≠ 1 ∧ flag ≠ 0 ∧
      e = IO.userError "Invalid PostgreSQL SELECT result"
  | .valueFailed => ∃ w1, r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok 0 w1 ∧
      r.value (Int.ofNat i) (Int.ofNat j) w1 = .error e w'
  | .lengthFailed => ∃ text w1 w2, r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok 0 w1 ∧
      r.value (Int.ofNat i) (Int.ofNat j) w1 = .ok text w2 ∧
      r.byteLength (Int.ofNat i) (Int.ofNat j) w2 = .error e w'
  | .length => ∃ text length w1 w2, r.isNull (Int.ofNat i) (Int.ofNat j) w = .ok 0 w1 ∧
      r.value (Int.ofNat i) (Int.ofNat j) w1 = .ok text w2 ∧
      r.byteLength (Int.ofNat i) (Int.ofNat j) w2 = .ok length w' ∧
      length ≠ Int.ofNat text.utf8ByteSize ∧ e = IO.userError "Invalid PostgreSQL SELECT result"

/-- `CellFailed` is exactly: stopped at one of the five places. -/
theorem CellFailed.iff_at {r : Reader} {i j : Nat} {w w' : Void IO.RealWorld} {e : IO.Error} :
    CellFailed r i j w e w' ↔ ∃ stop, CellFailed.At r i j w e w' stop := by
  constructor
  · intro h
    cases h with
    | nullFailed h => exact ⟨.nullFailed, h⟩
    | flag f hn h1 h0 he => exact ⟨.flag, f, hn, h1, h0, he⟩
    | valueFailed w1 hn hv => exact ⟨.valueFailed, w1, hn, hv⟩
    | lengthFailed t w1 w2 hn hv hl => exact ⟨.lengthFailed, t, w1, w2, hn, hv, hl⟩
    | length t l w1 w2 hn hv hl hne he => exact ⟨.length, t, l, w1, w2, hn, hv, hl, hne, he⟩
  · rintro ⟨stop, h⟩
    cases stop with
    | nullFailed => exact .nullFailed h
    | flag => obtain ⟨f, hn, h1, h0, he⟩ := h; exact .flag f hn h1 h0 he
    | valueFailed => obtain ⟨w1, hn, hv⟩ := h; exact .valueFailed w1 hn hv
    | lengthFailed => obtain ⟨t, w1, w2, hn, hv, hl⟩ := h; exact .lengthFailed t w1 w2 hn hv hl
    | length => obtain ⟨t, l, w1, w2, hn, hv, hl, hne, he⟩ := h; exact .length t l w1 w2 hn hv hl hne he

/-- The five cases of `CellFailed` are exclusive: from one starting state the read of one cell stops at one place only,
    with one error and one final state. -/
theorem CellFailed.At.unique {r : Reader} {i j : Nat} {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    {stop stop₂ : CellStop}
    (h : CellFailed.At r i j w e w' stop) (h₂ : CellFailed.At r i j w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop <;> cases stop₂ <;> simp only [CellFailed.At] at h h₂ <;> grind

/-- The value of a cell that was read, and the state the read leaves, are determined by the state it starts from. -/
theorem Cell.unique {r : Reader} {i j : Nat} {v v₂ : Option String} {w w1 w2 : Void IO.RealWorld}
    (h : Cell r i j v w w1) (h₂ : Cell r i j v₂ w w2) : v = v₂ ∧ w1 = w2 := by
  cases h <;> cases h₂ <;> grind

/-- A cell that was read did not fail. -/
theorem CellFailed.not_read {r : Reader} {i j : Nat} {v : Option String} {w w1 w' : Void IO.RealWorld}
    {e : IO.Error} (h : Cell r i j v w w1) : ¬CellFailed r i j w e w' := by
  intro hf
  cases h <;> cases hf <;> grind

/-- The values of a row's cells that were read, and the state the reads leave, are determined by the starting state. -/
theorem Cells.unique {r : Reader} {i : Nat} {js : List Nat} {vs vs₂ : List (Option String)}
    {w w1 w2 : Void IO.RealWorld} (h : Cells r i js vs w w1) (h₂ : Cells r i js vs₂ w w2) :
    vs = vs₂ ∧ w1 = w2 := by
  induction h generalizing vs₂ with
  | nil => cases h₂; exact ⟨rfl, rfl⟩
  | cons hc _ ih =>
    cases h₂ with
    | cons hc₂ hr₂ =>
      obtain ⟨rfl, rfl⟩ := hc.unique hc₂
      obtain ⟨rfl, rfl⟩ := ih hr₂
      exact ⟨rfl, rfl⟩

/-- A row whose cells were all read did not fail at any of them. -/
theorem Cells.not_failed {r : Reader} {i j : Nat} {before after : List Nat} {row cells : List (Option String)}
    {w w1 wk w' : Void IO.RealWorld} {e : IO.Error}
    (hall : Cells r i (before ++ j :: after) row w w1) (hb : Cells r i before cells w wk) :
    ¬CellFailed r i j wk e w' := by
  induction hb generalizing row with
  | nil => cases hall with | cons hc _ => exact CellFailed.not_read hc
  | cons hc _ ih =>
    cases hall with
    | cons hc₂ hr₂ =>
      obtain ⟨rfl, rfl⟩ := hc.unique hc₂
      exact ih hr₂

/-- Within one row, the cell at which the reads stopped is unique. -/
theorem Cells.stop_unique {r : Reader} {i j j₂ : Nat} {before before₂ after after₂ : List Nat}
    {cells cells₂ : List (Option String)} {w wk wk₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hs : before ++ j :: after = before₂ ++ j₂ :: after₂)
    (hb : Cells r i before cells w wk) (hf : CellFailed r i j wk e w')
    (hb₂ : Cells r i before₂ cells₂ w wk₂) (hf₂ : CellFailed r i j₂ wk₂ e₂ w₂) :
    before = before₂ ∧ j = j₂ ∧ after = after₂ ∧ cells = cells₂ ∧ wk = wk₂ ∧ e = e₂ ∧ w' = w₂ := by
  induction hb generalizing before₂ cells₂ with
  | nil =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨s, hs⟩ := CellFailed.iff_at.mp hf
      obtain ⟨s₂, hs₂⟩ := CellFailed.iff_at.mp hf₂
      obtain ⟨-, he, hw⟩ := hs.unique hs₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, he, hw⟩
    | cons hc _ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, -⟩ := hs
      exact absurd hf (CellFailed.not_read hc)
  | cons hc _ ih =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, -⟩ := hs
      exact absurd hf₂ (CellFailed.not_read hc)
    | cons hc₂ hr₂ =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      obtain ⟨rfl, rfl⟩ := hc.unique hc₂
      obtain ⟨rfl, rfl, rfl, rfl, h⟩ := ih hs hf hr₂
      exact ⟨rfl, rfl, rfl, rfl, h⟩

/-- The values of the rows that were read, and the state the reads leave, are determined by the starting state. -/
theorem Rows.unique {r : Reader} {columns indices : List Nat} {values values₂ : List (List (Option String))}
    {w w1 w2 : Void IO.RealWorld} (h : Rows r columns indices values w w1)
    (h₂ : Rows r columns indices values₂ w w2) : values = values₂ ∧ w1 = w2 := by
  induction h generalizing values₂ with
  | nil => cases h₂; exact ⟨rfl, rfl⟩
  | cons hc _ ih =>
    cases h₂ with
    | cons hc₂ hr₂ =>
      obtain ⟨rfl, rfl⟩ := hc.unique hc₂
      obtain ⟨rfl, rfl⟩ := ih hr₂
      exact ⟨rfl, rfl⟩

/-- Rows that were all read did not fail at any cell. -/
theorem Rows.not_failed {r : Reader} {columns rowsBefore rowsAfter colsBefore colsAfter : List Nat} {i j : Nat}
    {all values : List (List (Option String))} {cells : List (Option String)}
    {w w1 wm wk w' : Void IO.RealWorld} {e : IO.Error}
    (hall : Rows r columns (rowsBefore ++ i :: rowsAfter) all w w1)
    (hb : Rows r columns rowsBefore values w wm) (hcols : columns = colsBefore ++ j :: colsAfter)
    (hc : Cells r i colsBefore cells wm wk) : ¬CellFailed r i j wk e w' := by
  induction hb generalizing all with
  | nil =>
    cases hall with
    | cons hrow _ => subst hcols; exact Cells.not_failed hrow hc
  | cons hrow _ ih =>
    cases hall with
    | cons hrow₂ hr₂ =>
      obtain ⟨rfl, rfl⟩ := hrow.unique hrow₂
      exact ih hr₂ hc

/-- The cell at which a failed fetch of all cells stopped is unique (the two splits `cells_error` gives): the row, the
    column, the values read before it, the error and the final state are determined by the starting state. -/
theorem Rows.stop_unique {r : Reader} {columns rowsBefore rowsBefore₂ rowsAfter rowsAfter₂ : List Nat}
    {colsBefore colsBefore₂ colsAfter colsAfter₂ : List Nat} {i i₂ j j₂ : Nat}
    {values values₂ : List (List (Option String))} {cells cells₂ : List (Option String)}
    {w wm wm₂ wk wk₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hs : rowsBefore ++ i :: rowsAfter = rowsBefore₂ ++ i₂ :: rowsAfter₂)
    (hb : Rows r columns rowsBefore values w wm) (hcols : columns = colsBefore ++ j :: colsAfter)
    (hc : Cells r i colsBefore cells wm wk) (hf : CellFailed r i j wk e w')
    (hb₂ : Rows r columns rowsBefore₂ values₂ w wm₂) (hcols₂ : columns = colsBefore₂ ++ j₂ :: colsAfter₂)
    (hc₂ : Cells r i₂ colsBefore₂ cells₂ wm₂ wk₂) (hf₂ : CellFailed r i₂ j₂ wk₂ e₂ w₂) :
    rowsBefore = rowsBefore₂ ∧ i = i₂ ∧ rowsAfter = rowsAfter₂ ∧ values = values₂ ∧
      colsBefore = colsBefore₂ ∧ j = j₂ ∧ colsAfter = colsAfter₂ ∧ cells = cells₂ ∧ e = e₂ ∧ w' = w₂ := by
  induction hb generalizing rowsBefore₂ values₂ with
  | nil =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨rfl, rfl, rfl, rfl, -, he, hw⟩ := Cells.stop_unique (hcols.symm.trans hcols₂) hc hf hc₂ hf₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, he, hw⟩
    | cons hrow _ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, -⟩ := hs
      subst hcols
      exact absurd hf (Cells.not_failed hrow hc)
  | cons hrow _ ih =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, -⟩ := hs
      subst hcols₂
      exact absurd hf₂ (Cells.not_failed hrow hc₂)
    | cons hrow₂ hr₂ =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      obtain ⟨rfl, rfl⟩ := hrow.unique hrow₂
      obtain ⟨rfl, rfl, rfl, rfl, h⟩ := ih hs hc hr₂
      exact ⟨rfl, rfl, rfl, rfl, h⟩

/-- The places at which `extract` can stop, in the order of `ExtractFailed`'s constructors. -/
inductive ExtractStop where
  | select | table | statusFailed | status | rowsFailed | columnsFailed | shape | metadata | cell | decode
  deriving DecidableEq, Repr

/-- `ExtractFailed` with the place named, and with what the actual `extract` has established when it reaches each
    place after the first: SELECT generation for the table succeeded. (The constructors of `ExtractFailed` other than
    `select` do not hold that fact, so nothing in `ExtractFailed` itself excludes `select` together with a later case.
    With the fact recorded, the cases are exclusive: `ExtractFailed.At.unique`.) -/
def ExtractFailed.At (schema : Authz.Schema) (table : Db.Table) (r : Reader) (w : Void IO.RealWorld)
    (e : IO.Error) (w' : Void IO.RealWorld) : ExtractStop → Prop
  | .select => ∃ err, PostgresSql.selectTable schema table = .error err ∧
      e = IO.userError "Invalid PostgreSQL SELECT result" ∧ w' = w
  | .table => (∃ command, PostgresSql.selectTable schema table = .ok command) ∧
      schema.tables.find? (fun entry => entry.1 == table) = none ∧
      e = IO.userError "Invalid PostgreSQL SELECT result" ∧ w' = w
  | .statusFailed => (∃ command, PostgresSql.selectTable schema table = .ok command) ∧ ∃ columns,
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧ r.status w = .error e w'
  | .status => (∃ command, PostgresSql.selectTable schema table = .ok command) ∧ ∃ columns status,
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧
      r.status w = .ok status w' ∧ status ≠ .tuplesOk ∧ e = IO.userError "Invalid PostgreSQL SELECT result"
  | .rowsFailed => (∃ command, PostgresSql.selectTable schema table = .ok command) ∧ ∃ columns w1,
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧
      r.status w = .ok .tuplesOk w1 ∧ r.rowCount w1 = .error e w'
  | .columnsFailed => (∃ command, PostgresSql.selectTable schema table = .ok command) ∧ ∃ columns rows w1 w2,
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧
      r.status w = .ok .tuplesOk w1 ∧ r.rowCount w1 = .ok rows w2 ∧ r.columnCount w2 = .error e w'
  | .shape => (∃ command, PostgresSql.selectTable schema table = .ok command) ∧ ∃ columns rows fields w1 w2,
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧
      r.status w = .ok .tuplesOk w1 ∧ r.rowCount w1 = .ok rows w2 ∧ r.columnCount w2 = .ok fields w' ∧
      ¬(0 ≤ rows ∧ fields = Int.ofNat ("_nyxis_id" :: columns).length) ∧
      e = IO.userError "Invalid PostgreSQL SELECT result"
  | .metadata => (∃ command, PostgresSql.selectTable schema table = .ok command) ∧
      ∃ columns rows w3 before name i after wm,
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧
      Counted r columns rows w w3 ∧ ("_nyxis_id" :: columns).zipIdx = before ++ (name, i) :: after ∧
      Metadata r before w3 wm ∧ MetadataFailed r name i wm e w'
  | .cell => (∃ command, PostgresSql.selectTable schema table = .ok command) ∧
      ∃ columns rows w3 w4 rowsBefore i rowsAfter values wm colsBefore j colsAfter cells wk,
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧
      Counted r columns rows w w3 ∧ Metadata r ("_nyxis_id" :: columns).zipIdx w3 w4 ∧
      List.range rows.toNat = rowsBefore ++ i :: rowsAfter ∧
      Rows r (List.range ("_nyxis_id" :: columns).length) rowsBefore values w4 wm ∧
      List.range ("_nyxis_id" :: columns).length = colsBefore ++ j :: colsAfter ∧
      Cells r i colsBefore cells wm wk ∧ CellFailed r i j wk e w'
  | .decode => (∃ command, PostgresSql.selectTable schema table = .ok command) ∧
      ∃ columns rows w3 w4 values err,
      schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧
      Counted r columns rows w w3 ∧ Metadata r ("_nyxis_id" :: columns).zipIdx w3 w4 ∧
      Rows r (List.range ("_nyxis_id" :: columns).length) (List.range rows.toNat) values w4 w' ∧
      PostgresSnapshot.tableRows schema table ⟨"_nyxis_id" :: columns, values⟩ = .error err ∧
      e = IO.userError "Invalid PostgreSQL SELECT result"

/-- Each named place gives the case of `ExtractFailed` of the same name. -/
theorem ExtractFailed.of_at {schema : Authz.Schema} {table : Db.Table} {r : Reader} {w w' : Void IO.RealWorld}
    {e : IO.Error} {stop : ExtractStop} (h : ExtractFailed.At schema table r w e w' stop) :
    ExtractFailed schema table r w e w' := by
  cases stop with
  | select => obtain ⟨err, hc, he, hw⟩ := h; exact .select err hc he hw
  | table => obtain ⟨-, hf, he, hw⟩ := h; exact .table hf he hw
  | statusFailed => obtain ⟨-, c, hf, hs⟩ := h; exact .statusFailed c hf hs
  | status => obtain ⟨-, c, s, hf, hs, hne, he⟩ := h; exact .status c s hf hs hne he
  | rowsFailed => obtain ⟨-, c, w1, hf, hs, hr⟩ := h; exact .rowsFailed c w1 hf hs hr
  | columnsFailed => obtain ⟨-, c, rows, w1, w2, hf, hs, hr, hn⟩ := h; exact .columnsFailed c rows w1 w2 hf hs hr hn
  | shape => obtain ⟨-, c, rows, f, w1, w2, hf, hs, hr, hn, hd, he⟩ := h; exact .shape c rows f w1 w2 hf hs hr hn hd he
  | metadata =>
    obtain ⟨-, c, rows, w3, b, n, i, a, wm, hf, hcnt, hxs, hb, hfail⟩ := h
    exact .metadata c rows w3 b n i a wm hf hcnt hxs hb hfail
  | cell =>
    obtain ⟨-, c, rows, w3, w4, rb, i, ra, vs, wm, cb, j, ca, cells, wk, hf, hcnt, hm, hi, hr, hj, hc, hfail⟩ := h
    exact .cell c rows w3 w4 rb i ra vs wm cb j ca cells wk hf hcnt hm hi hr hj hc hfail
  | decode =>
    obtain ⟨-, c, rows, w3, w4, vs, err, hf, hcnt, hm, hr, hd, he⟩ := h
    exact .decode c rows w3 w4 vs err hf hcnt hm hr hd he

/-- If the real extract ends with an error, it stopped at one of the named places: `extract_error` with the place
    named and with the success of SELECT generation recorded for every place after the first. -/
theorem extract_error_at (schema : Authz.Schema) (table : Db.Table) (r : Reader)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : extract schema table r w = .error e w') : ∃ stop, ExtractFailed.At schema table r w e w' stop := by
  have hfail := extract_error schema table r w w' e h
  cases hc : PostgresSql.selectTable schema table with
  | error err =>
    unfold extract at h
    simp only [hc] at h
    obtain ⟨hfix, hw⟩ := invalid_error h
    exact ⟨.select, err, hc, hfix, hw⟩
  | ok command =>
    have hsel : ∃ command, PostgresSql.selectTable schema table = .ok command := ⟨command, hc⟩
    cases hfail with
    | select err hc₂ => rw [hc] at hc₂; cases hc₂
    | table hf he hw => exact ⟨.table, hsel, hf, he, hw⟩
    | statusFailed c hf hs => exact ⟨.statusFailed, hsel, c, hf, hs⟩
    | status c s hf hs hne he => exact ⟨.status, hsel, c, s, hf, hs, hne, he⟩
    | rowsFailed c w1 hf hs hr => exact ⟨.rowsFailed, hsel, c, w1, hf, hs, hr⟩
    | columnsFailed c rows w1 w2 hf hs hr hn => exact ⟨.columnsFailed, hsel, c, rows, w1, w2, hf, hs, hr, hn⟩
    | shape c rows f w1 w2 hf hs hr hn hd he => exact ⟨.shape, hsel, c, rows, f, w1, w2, hf, hs, hr, hn, hd, he⟩
    | metadata c rows w3 b n i a wm hf hcnt hxs hb hfail =>
      exact ⟨.metadata, hsel, c, rows, w3, b, n, i, a, wm, hf, hcnt, hxs, hb, hfail⟩
    | cell c rows w3 w4 rb i ra vs wm cb j ca cells wk hf hcnt hm hi hr hj hcl hfail =>
      exact ⟨.cell, hsel, c, rows, w3, w4, rb, i, ra, vs, wm, cb, j, ca, cells, wk, hf, hcnt, hm, hi, hr, hj, hcl,
        hfail⟩
    | decode c rows w3 w4 vs err hf hcnt hm hr hd he =>
      exact ⟨.decode, hsel, c, rows, w3, w4, vs, err, hf, hcnt, hm, hr, hd, he⟩

/-- The three counts and the state they leave are determined by the starting state. -/
theorem Counted.unique {r : Reader} {columns : List String} {rows rows₂ : Int} {w w3 w3₂ : Void IO.RealWorld}
    (h : Counted r columns rows w w3) (h₂ : Counted r columns rows₂ w w3₂) : rows = rows₂ ∧ w3 = w3₂ := by
  obtain ⟨w1, w2, hs, hr, hn, -⟩ := h
  obtain ⟨w1₂, w2₂, hs₂, hr₂, hn₂, -⟩ := h₂
  rw [hs] at hs₂; cases hs₂
  rw [hr] at hr₂; cases hr₂
  rw [hn] at hn₂; cases hn₂
  exact ⟨rfl, rfl⟩

/-- The named places of a failed `extract` are exclusive: for one schema, table, Reader and starting state there is one
    place only, with one error and one final state. -/
theorem ExtractFailed.At.unique {schema : Authz.Schema} {table : Db.Table} {r : Reader}
    {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} {stop stop₂ : ExtractStop}
    (h : ExtractFailed.At schema table r w e w' stop) (h₂ : ExtractFailed.At schema table r w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop <;> cases stop₂ <;> simp only [ExtractFailed.At] at h h₂
  case metadata.metadata =>
    obtain ⟨-, c, rows, w3, b, n, i, a, wm, hf, hcnt, hxs, hb, hfail⟩ := h
    obtain ⟨-, c₂, rows₂, w3₂, b₂, n₂, i₂, a₂, wm₂, hf₂, hcnt₂, hxs₂, hb₂, hfail₂⟩ := h₂
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    obtain ⟨-, -, -, -, -, he, hw⟩ := Metadata.stop_unique (hxs.symm.trans hxs₂) hb hfail hb₂ hfail₂
    exact ⟨rfl, he, hw⟩
  case metadata.cell =>
    obtain ⟨-, c, rows, w3, b, n, i, a, wm, hf, hcnt, hxs, hb, hfail⟩ := h
    obtain ⟨-, c₂, rows₂, w3₂, w4₂, rb₂, i₂, ra₂, vs₂, wm₂, cb₂, j₂, ca₂, cells₂, wk₂, hf₂, hcnt₂, hm₂, -⟩ := h₂
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    rw [hxs] at hm₂
    exact absurd hfail (Metadata.not_failed hm₂ hb)
  case metadata.decode =>
    obtain ⟨-, c, rows, w3, b, n, i, a, wm, hf, hcnt, hxs, hb, hfail⟩ := h
    obtain ⟨-, c₂, rows₂, w3₂, w4₂, vs₂, err₂, hf₂, hcnt₂, hm₂, -⟩ := h₂
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    rw [hxs] at hm₂
    exact absurd hfail (Metadata.not_failed hm₂ hb)
  case cell.metadata =>
    obtain ⟨-, c, rows, w3, w4, rb, i, ra, vs, wm, cb, j, ca, cells, wk, hf, hcnt, hm, -⟩ := h
    obtain ⟨-, c₂, rows₂, w3₂, b₂, n₂, i₂, a₂, wm₂, hf₂, hcnt₂, hxs₂, hb₂, hfail₂⟩ := h₂
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    rw [hxs₂] at hm
    exact absurd hfail₂ (Metadata.not_failed hm hb₂)
  case decode.metadata =>
    obtain ⟨-, c, rows, w3, w4, vs, err, hf, hcnt, hm, -⟩ := h
    obtain ⟨-, c₂, rows₂, w3₂, b₂, n₂, i₂, a₂, wm₂, hf₂, hcnt₂, hxs₂, hb₂, hfail₂⟩ := h₂
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    rw [hxs₂] at hm
    exact absurd hfail₂ (Metadata.not_failed hm hb₂)
  case cell.cell =>
    obtain ⟨-, c, rows, w3, w4, rb, i, ra, vs, wm, cb, j, ca, cells, wk, hf, hcnt, hm, hi, hr, hj, hcl, hfail⟩ := h
    obtain ⟨-, c₂, rows₂, w3₂, w4₂, rb₂, i₂, ra₂, vs₂, wm₂, cb₂, j₂, ca₂, cells₂, wk₂, hf₂, hcnt₂, hm₂, hi₂, hr₂,
      hj₂, hcl₂, hfail₂⟩ := h₂
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    obtain rfl := hm.unique hm₂
    obtain ⟨-, -, -, -, -, -, -, -, he, hw⟩ :=
      Rows.stop_unique (hi.symm.trans hi₂) hr hj hcl hfail hr₂ hj₂ hcl₂ hfail₂
    exact ⟨rfl, he, hw⟩
  case cell.decode =>
    obtain ⟨-, c, rows, w3, w4, rb, i, ra, vs, wm, cb, j, ca, cells, wk, hf, hcnt, hm, hi, hr, hj, hcl, hfail⟩ := h
    obtain ⟨-, c₂, rows₂, w3₂, w4₂, vs₂, err₂, hf₂, hcnt₂, hm₂, hr₂, -⟩ := h₂
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    obtain rfl := hm.unique hm₂
    rw [hi] at hr₂
    exact absurd hfail (Rows.not_failed hr₂ hr hj hcl)
  case decode.cell =>
    obtain ⟨-, c, rows, w3, w4, vs, err, hf, hcnt, hm, hr, -⟩ := h
    obtain ⟨-, c₂, rows₂, w3₂, w4₂, rb₂, i₂, ra₂, vs₂, wm₂, cb₂, j₂, ca₂, cells₂, wk₂, hf₂, hcnt₂, hm₂, hi₂, hr₂,
      hj₂, hcl₂, hfail₂⟩ := h₂
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    obtain rfl := hm.unique hm₂
    rw [hi₂] at hr
    exact absurd hfail₂ (Rows.not_failed hr hr₂ hj₂ hcl₂)
  case decode.decode =>
    obtain ⟨-, c, rows, w3, w4, vs, err, hf, hcnt, hm, hr, -, he⟩ := h
    obtain ⟨-, c₂, rows₂, w3₂, w4₂, vs₂, err₂, hf₂, hcnt₂, hm₂, hr₂, -, he₂⟩ := h₂
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    obtain rfl := hm.unique hm₂
    obtain ⟨-, hw⟩ := hr.unique hr₂
    exact ⟨rfl, he.trans he₂.symm, hw⟩
  all_goals grind [Counted]

/-- The place at which a failed `extract` stopped is unique: `extract_error_at` gives one, and no other holds for the
    same schema, table, Reader and starting state. -/
theorem extract_error_unique (schema : Authz.Schema) (table : Db.Table) (r : Reader)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : extract schema table r w = .error e w') :
    ∃ stop, ExtractFailed.At schema table r w e w' stop ∧
      ∀ stop₂ e₂ w₂, ExtractFailed.At schema table r w e₂ w₂ stop₂ → stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hs⟩ := extract_error_at schema table r w w' e h
  refine ⟨stop, hs, fun stop₂ e₂ w₂ h₂ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := hs.unique h₂
  exact ⟨rfl, rfl, rfl⟩

/-! ## The converses: `extract` ends exactly as the named forms say

`extract_success` and `extract_error_at` go from the actual `extract` to statements about the Reader's calls. The
statements below go back: a Reader that answers as a named form says makes the actual `extract` end that way. They are
relative to the Reader like everything above; what the FFI behind it does is not stated. -/

/-- The conclusion of `extract_success` with the three counts, the metadata check and the cell reads written with the
    predicates `Counted`, `Metadata` and `Rows`: SELECT generation and the table lookup succeeded, the counts were read
    and accepted, every projected column passed its check, every cell was read, in consecutive IO states from `w` to
    `w'`, and `result` holds the projected columns and the values read and restores to rows of the table. -/
def Extracted (schema : Authz.Schema) (table : Db.Table) (r : Reader) (result : PostgresSnapshot.Result)
    (w w' : Void IO.RealWorld) : Prop :=
  ∃ command columns rows decoded w3 w4,
    PostgresSql.selectTable schema table = .ok command ∧
    schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) ∧
    Counted r columns rows w w3 ∧
    Metadata r ("_nyxis_id" :: columns).zipIdx w3 w4 ∧
    Rows r (List.range ("_nyxis_id" :: columns).length) (List.range rows.toNat) result.rows w4 w' ∧
    result.columns = "_nyxis_id" :: columns ∧
    PostgresSnapshot.tableRows schema table result = .ok decoded

/-- If the real extract terminates normally, `Extracted` holds of what it returned (`extract_success`, with
    `metadata_success` and `cells_success` applied to its two loops). -/
theorem extract_extracted (schema : Authz.Schema) (table : Db.Table) (r : Reader)
    (result : PostgresSnapshot.Result) (w w' : Void IO.RealWorld)
    (h : extract schema table r w = .ok result w') : Extracted schema table r result w w' := by
  obtain ⟨command, columns, rows, decoded, w1, w2, w3, w4, hc, hf, hs, hr, hn, hrows, hm, hv, hcols, hd⟩ :=
    extract_success schema table r result w w' h
  exact ⟨command, columns, rows, decoded, w3, w4, hc, hf, ⟨w1, w2, hs, hr, hn, hrows⟩,
    metadata_success r _ w3 w4 hm, cells_success r _ _ result.rows w4 w' hv, hcols, hd⟩

/-- The result and the final state of `Extracted` are determined by the schema, the table, the Reader and the starting
    state. -/
theorem Extracted.unique {schema : Authz.Schema} {table : Db.Table} {r : Reader}
    {result result₂ : PostgresSnapshot.Result} {w w' w₂ : Void IO.RealWorld}
    (h : Extracted schema table r result w w') (h₂ : Extracted schema table r result₂ w w₂) :
    result = result₂ ∧ w' = w₂ := by
  obtain ⟨-, c, rows, -, w3, w4, -, hf, hcnt, hm, hr, hcols, -⟩ := h
  obtain ⟨-, c₂, rows₂, -, w3₂, w4₂, -, hf₂, hcnt₂, hm₂, hr₂, hcols₂, -⟩ := h₂
  rw [hf] at hf₂; cases hf₂
  obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
  obtain rfl := hm.unique hm₂
  obtain ⟨hv, hw⟩ := hr.unique hr₂
  refine ⟨?_, hw⟩
  obtain ⟨cols, rws⟩ := result
  obtain ⟨cols₂, rws₂⟩ := result₂
  simp only at hcols hcols₂ hv
  rw [hcols, hcols₂, hv]

/-- No named place of a failed `extract` holds together with `Extracted` from the same starting state. -/
theorem ExtractFailed.At.not_extracted {schema : Authz.Schema} {table : Db.Table} {r : Reader}
    {result : PostgresSnapshot.Result} {w w' w₂ : Void IO.RealWorld} {e : IO.Error} {stop : ExtractStop}
    (h : ExtractFailed.At schema table r w e w' stop) : ¬Extracted schema table r result w w₂ := by
  rintro ⟨command₂, c₂, rows₂, dec₂, w3₂, w4₂, hc₂, hf₂, hcnt₂, hm₂, hr₂, hcols₂, hd₂⟩
  cases stop <;> simp only [ExtractFailed.At] at h
  case metadata =>
    obtain ⟨-, c, rows, w3, b, n, i, a, wm, hf, hcnt, hxs, hb, hfail⟩ := h
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    rw [hxs] at hm₂
    exact absurd hfail (Metadata.not_failed hm₂ hb)
  case cell =>
    obtain ⟨-, c, rows, w3, w4, rb, i, ra, vs, wm, cb, j, ca, cells, wk, hf, hcnt, hm, hi, hr, hj, hcl, hfail⟩ := h
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    obtain rfl := hm.unique hm₂
    rw [hi] at hr₂
    exact absurd hfail (Rows.not_failed hr₂ hr hj hcl)
  case decode =>
    obtain ⟨-, c, rows, w3, w4, vs, err, hf, hcnt, hm, hr, hd, -⟩ := h
    rw [hf] at hf₂; cases hf₂
    obtain ⟨rfl, rfl⟩ := hcnt.unique hcnt₂
    obtain rfl := hm.unique hm₂
    obtain ⟨hv, -⟩ := hr.unique hr₂
    obtain ⟨cols, rws⟩ := result
    simp only at hcols₂ hv
    rw [hcols₂, ← hv, hd] at hd₂
    cases hd₂
  all_goals grind [Counted]

/-- The converse of `extract_error_at`: if a named place of a failed `extract` holds, the real extract ends with that
    error in that final state. -/
theorem ExtractFailed.At.extract_fails {schema : Authz.Schema} {table : Db.Table} {r : Reader}
    {w w' : Void IO.RealWorld} {e : IO.Error} {stop : ExtractStop}
    (h : ExtractFailed.At schema table r w e w' stop) : extract schema table r w = .error e w' := by
  cases hx : extract schema table r w with
  | ok result w₂ => exact absurd (extract_extracted schema table r result w w₂ hx) h.not_extracted
  | error e₂ w₂ =>
    obtain ⟨stop₂, h₂⟩ := extract_error_at schema table r w w₂ e₂ hx
    obtain ⟨-, rfl, rfl⟩ := h.unique h₂
    rfl

/-- The real extract ends with an error exactly when one of the named places holds (`extract_error_at` and its
    converse). -/
theorem extract_error_iff (schema : Authz.Schema) (table : Db.Table) (r : Reader)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    extract schema table r w = .error e w' ↔ ∃ stop, ExtractFailed.At schema table r w e w' stop :=
  ⟨extract_error_at schema table r w w' e, fun ⟨_, h⟩ => h.extract_fails⟩

/-- The converse of `extract_extracted`: if `Extracted` holds, the real extract returns that result in that final
    state. -/
theorem Extracted.extract_ok {schema : Authz.Schema} {table : Db.Table} {r : Reader}
    {result : PostgresSnapshot.Result} {w w' : Void IO.RealWorld}
    (h : Extracted schema table r result w w') : extract schema table r w = .ok result w' := by
  cases hx : extract schema table r w with
  | ok result₂ w₂ =>
    obtain ⟨rfl, rfl⟩ := h.unique (extract_extracted schema table r result₂ w w₂ hx)
    rfl
  | error e₂ w₂ =>
    obtain ⟨stop₂, h₂⟩ := extract_error_at schema table r w w₂ e₂ hx
    exact absurd h h₂.not_extracted

/-- The real extract terminates normally exactly when `Extracted` holds of the result and the final state. -/
theorem extract_ok_iff (schema : Authz.Schema) (table : Db.Table) (r : Reader)
    (result : PostgresSnapshot.Result) (w w' : Void IO.RealWorld) :
    extract schema table r w = .ok result w' ↔ Extracted schema table r result w w' :=
  ⟨extract_extracted schema table r result w w', fun h => h.extract_ok⟩

/-! ## From the description of a failed extraction back to the actual `extract`

`ExtractFailed` alone need not lead back to the failure of the actual `extract`: its cases after `select` do not hold
that SELECT generation succeeded, so for a schema value and table whose SELECT cannot be generated although the table
is declared, the case `statusFailed` holds with the Reader's error while the actual `extract` stopped before any Reader
call with the fixed error (`ExtractFailed.not_determined`). With the success of SELECT generation as a premise it does
lead back (`ExtractFailed.extract_fails`), and every place that holds `ExtractFailed` (the fetch of one table and
the point read of `PostgresMaterials`, and `PostgresLoad.CollectFailed.extract`) has that premise, because each
generated a SELECT of the
same table first (`PostgresSql.selectTable_ok_of_selectFiltered`, `PostgresSql.selectTable_ok_of_read`). -/

/-- With SELECT generation for the table known to succeed, a case of `ExtractFailed` is one of the named places. -/
theorem ExtractFailed.at_of_select {schema : Authz.Schema} {table : Db.Table} {r : Reader}
    {w w' : Void IO.RealWorld} {e : IO.Error} {command : PostgresSql.Command}
    (hc : PostgresSql.selectTable schema table = .ok command) (h : ExtractFailed schema table r w e w') :
    ∃ stop, ExtractFailed.At schema table r w e w' stop := by
  have hs : ∃ command, PostgresSql.selectTable schema table = .ok command := ⟨command, hc⟩
  cases h with
  | select err herr => rw [hc] at herr; cases herr
  | table hf he hw => exact ⟨.table, hs, hf, he, hw⟩
  | statusFailed c hf h1 => exact ⟨.statusFailed, hs, c, hf, h1⟩
  | status c st hf h1 hne he => exact ⟨.status, hs, c, st, hf, h1, hne, he⟩
  | rowsFailed c w1 hf h1 h2 => exact ⟨.rowsFailed, hs, c, w1, hf, h1, h2⟩
  | columnsFailed c rows w1 w2 hf h1 h2 h3 => exact ⟨.columnsFailed, hs, c, rows, w1, w2, hf, h1, h2, h3⟩
  | shape c rows fields w1 w2 hf h1 h2 h3 hn he => exact ⟨.shape, hs, c, rows, fields, w1, w2, hf, h1, h2, h3, hn, he⟩
  | metadata c rows w3 before name i after wm hf hcnt hz hm hfail =>
    exact ⟨.metadata, hs, c, rows, w3, before, name, i, after, wm, hf, hcnt, hz, hm, hfail⟩
  | cell c rows w3 w4 rb i ra vs wm cb j ca cells wk hf hcnt hm hr hrows hcs hcells hfail =>
    exact ⟨.cell, hs, c, rows, w3, w4, rb, i, ra, vs, wm, cb, j, ca, cells, wk, hf, hcnt, hm, hr, hrows, hcs,
      hcells, hfail⟩
  | decode c rows w3 w4 vs err hf hcnt hm hr hd he => exact ⟨.decode, hs, c, rows, w3, w4, vs, err, hf, hcnt, hm, hr, hd, he⟩

/-- With SELECT generation for the table known to succeed, `ExtractFailed` leads back to the actual function: the
    actual `extract` ends with that error in that state. So under that premise the cases of `ExtractFailed` exclude
    one another, and the error and the final state are determined (`ExtractFailed.At.unique`). -/
theorem ExtractFailed.extract_fails {schema : Authz.Schema} {table : Db.Table} {r : Reader}
    {w w' : Void IO.RealWorld} {e : IO.Error} {command : PostgresSql.Command}
    (hc : PostgresSql.selectTable schema table = .ok command) (h : ExtractFailed schema table r w e w') :
    extract schema table r w = .error e w' := by
  obtain ⟨stop, hat⟩ := ExtractFailed.at_of_select hc h
  exact hat.extract_fails

/-- Without that premise `ExtractFailed` need not agree with the outcome of the actual `extract`. If SELECT
    generation for a declared table fails and the Reader's status call fails, then `ExtractFailed` holds with the
    Reader's error and final state (its case `statusFailed`), while the actual `extract` made no Reader call: it ended
    with the fixed error in the starting state. The two differ whenever the Reader's error is not that fixed error or
    its final state is not the starting state (not part of the statement). A conditional statement: that some schema
    value satisfies the first two premises is not stated here. -/
theorem ExtractFailed.not_determined {schema : Authz.Schema} {table : Db.Table} {r : Reader}
    {w w' : Void IO.RealWorld} {e : IO.Error} {err : String} {columns : List String}
    (hc : PostgresSql.selectTable schema table = .error err)
    (hf : schema.tables.find? (fun entry => entry.1 == table) = some (table, columns))
    (hs : r.status w = .error e w') :
    ExtractFailed schema table r w e w' ∧
      extract schema table r w = .error (IO.userError "Invalid PostgreSQL SELECT result") w :=
  ⟨.statusFailed columns hf hs,
    (ExtractFailed.At.extract_fails (stop := .select) ⟨err, hc, rfl, rfl⟩)⟩

end Nyxis.Internal.PostgresResult
