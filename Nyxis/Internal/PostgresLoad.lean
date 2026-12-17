import Nyxis.Internal.PostgresResult
import Nyxis.Internal.IOTrace

/-! Internal fetching of decision materials (Assumption 1). This unfiltered Store must never be exposed to handlers. All
SELECTs and the authorized processing after them share one SERIALIZABLE transaction, and results are exposed only after
a checked COMMIT. The theorems below state, for the actual functions, what a successful fetch did and where a failed
fetch stopped, that the stopping place is unique, the converses (`collect_ok_iff`, `collect_error_iff`,
`withSnapshot_ok_iff`, `withSnapshot_error_iff`), and that `collect` depends on its driver only through core-generated
whole-table SELECTs (`collect_agree`, `collect_confined`); agreement between the fetched rows and the external DB's
state is unproved. The last sections add the same dependence as a statement about one run (`collect_consults`,
`collect_consults_readUnreserved`), the reading of the SELECT texts (`Selected.readUnreserved`,
`collect_readUnreserved`, `compiled_readUnreserved`) and the descriptions written over a relation (`Selects.listed`,
`Collected.selected`, `CollectFailed.At.selected`, `withSnapshot_ok_iff_listed`, `withSnapshot_error_iff_listed`).
-/
namespace Nyxis.Internal.PostgresLoad
open Nyxis
open Nyxis.Internal.IOTrace (MapSuccess mapM_success mapM_error)

private def invalid : IO α := throw (IO.userError "Invalid PostgreSQL snapshot acquisition")

/-- Only core-generated commands reach this injectable execution boundary. -/
structure Driver where
  select : PostgresSql.Command → IO PostgresResult.Reader

/-- Checks the whole schema up front before issuing any SQL. Extraction and restoration are all-or-nothing, including
empty tables. A partially fetched Store is never returned. The caller must already be inside the transaction used for
the subsequent model/SQL processing.
-/
def collect (schema : Authz.Schema) (driver : Driver) : IO Db.Store := do
  let tables := schema.tables.map Prod.fst
  unless tables.eraseDups == tables do invalid
  let commands ← tables.mapM fun table => do
    let .ok command := PostgresSql.selectTable schema table | invalid
    return (table, command)
  let results ← commands.mapM fun (table, command) => do
    let reader ← driver.select command
    return (table, ← PostgresResult.extract schema table reader)
  let .ok store := PostgresSnapshot.restore schema results | invalid
  return store

/-- The successful SELECT/extraction pairs in command order, sharing adjacent IO states. This is a statement about Lean
return values and claims nothing about the meaning of the external SQL. -/
inductive Selects (schema : Authz.Schema) (driver : Driver) :
    List (Db.Table × PostgresSql.Command) → List (Db.Table × PostgresSnapshot.Result) →
      Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : Selects schema driver [] [] w w
  | cons {table command commands result results reader w wm wn w'} :
      driver.select command w = .ok reader wm →
      PostgresResult.extract schema table reader wm = .ok result wn →
      Selects schema driver commands results wn w' →
      Selects schema driver ((table, command) :: commands) ((table, result) :: results) w w'

private theorem selects_of_map (schema : Authz.Schema) (driver : Driver)
    (commands : List (Db.Table × PostgresSql.Command)) (results)
    (w w' : Void IO.RealWorld)
    (h : MapSuccess (fun (table, command) => do
      let reader ← driver.select command
      return (table, ← PostgresResult.extract schema table reader)) commands results w w') :
    Selects schema driver commands results w w' := by
  induction h with
  | nil => exact .nil _
  | @cons entry entries value values w wm w' hs ht ih =>
    rcases entry with ⟨table, command⟩
    change EST.bind (driver.select command) _ w = .ok value wm at hs
    unfold EST.bind at hs
    split at hs
    · rename_i reader wr hr
      change EST.bind (PostgresResult.extract schema table reader) (fun result => EST.pure (table, result)) wr = .ok value wm at hs
      unfold EST.bind at hs
      split at hs
      · rename_i result we he
        change EST.Out.ok (table, result) we = EST.Out.ok value wm at hs
        cases hs
        exact .cons hr he ih
      · cases hs
    · cases hs

private theorem compiled_of_map (schema : Authz.Schema) (tables : List Db.Table) (commands)
    (w w' : Void IO.RealWorld)
    (h : MapSuccess (fun table => do
      let .ok command := PostgresSql.selectTable schema table | invalid
      return (table, command)) tables commands w w') :
    w' = w ∧ List.Forall₂ (fun table entry => entry.1 = table ∧
      PostgresSql.selectTable schema table = .ok entry.2) tables commands := by
  induction h with
  | nil => exact ⟨rfl, .nil⟩
  | @cons table tables entry entries w wm w' hs ht ih =>
    cases hc : PostgresSql.selectTable schema table with
    | error e => simp only [hc] at hs; cases hs
    | ok command =>
      simp only [hc] at hs
      change EST.Out.ok (table, command) w = EST.Out.ok entry wm at hs
      cases hs
      exact ⟨ih.1, .cons ⟨rfl, hc⟩ ih.2⟩

/-- If the real collect terminates normally, the duplicate table-name check and the up-front generation of all SELECTs
succeeded, and restore rebuilt the returned Store from the results of each SELECT and result extraction succeeding in
the same order. The IO states of the stages are shared, and a partial fetch never terminates normally. Nothing is
claimed about agreement between the external DB's actual state and the extracted results, or about SQL semantics. -/
theorem collect_success (schema : Authz.Schema) (driver : Driver)
    (w w' : Void IO.RealWorld) (store : Db.Store)
    (h : collect schema driver w = .ok store w') :
    let tables := schema.tables.map Prod.fst
    tables.eraseDups = tables ∧
      ∃ commands results,
        List.Forall₂ (fun table entry => entry.1 = table ∧
          PostgresSql.selectTable schema table = .ok entry.2) tables commands ∧
        Selects schema driver commands results w w' ∧
        PostgresSnapshot.restore schema results = .ok store := by
  unfold collect at h
  split at h
  · rename_i hd
    refine ⟨by simpa using hd, ?_⟩
    change EST.bind _ _ w = .ok store w' at h
    unfold EST.bind at h
    split at h
    · rename_i commands wm hc
      change EST.bind _ _ wm = .ok store w' at h
      unfold EST.bind at h
      split at h
      · rename_i results wn hr
        cases hs : PostgresSnapshot.restore schema results with
        | error e => simp only [hs] at h; cases h
        | ok restored =>
          simp only [hs] at h
          change EST.Out.ok restored wn = EST.Out.ok store w' at h
          cases h
          obtain ⟨hw, hcompiled⟩ := compiled_of_map schema _ _ w wm (mapM_success _ _ w wm commands hc)
          subst wm
          exact ⟨commands, results, hcompiled,
            selects_of_map schema driver _ _ w w' (mapM_success _ _ w w' results hr), hs⟩
      · cases h
    · cases h
  · change EST.Out.error _ _ = EST.Out.ok _ _ at h
    cases h

/-- If the real collect terminates normally, table names are not duplicated, and the up-front generation of all SELECTs
and the SELECT/extraction in input order succeed in consecutive IO states. restore succeeds on those extraction results,
and every table, row and attribute satisfies the per-tag JSON decoding relation ValueRow/ValueCell. Map.make over the
decoded rows concatenated in result order is exactly the returned Store. NULL attributes are absent, and non-NULL
attributes have a successful JSON parse and the Decoded relation. Preservation of integer values is obtained from
Decoded.int_value. Map lookup, SQL semantics, and agreement with the external DB's actual state or FFI behavior are
not included (which texts parse as which JSON is `Json.parse_ok_iff`). -/
theorem collect_values (schema : Authz.Schema) (driver : Driver)
    (w w' : Void IO.RealWorld) (store : Db.Store)
    (h : collect schema driver w = .ok store w') :
    let tables := schema.tables.map Prod.fst
    tables.eraseDups = tables ∧
      ∃ commands results rows,
        List.Forall₂ (fun table entry => entry.1 = table ∧
          PostgresSql.selectTable schema table = .ok entry.2) tables commands ∧
        Selects schema driver commands results w w' ∧
        PostgresSnapshot.restore schema results = .ok store ∧
        List.Forall₂ (fun entry decoded => ∃ columns,
          (schema.tables.find? (fun table => table.1 == entry.1)).map Prod.snd = some columns ∧
          entry.2.columns = "_nyxis_id" :: columns ∧
          List.Forall₂ (PostgresSnapshot.ValueRow entry.1 columns) entry.2.rows decoded)
          results rows ∧
        store = Cedar.Data.Map.make rows.flatten := by
  obtain ⟨distinct, commands, results, compiled, selected, restored⟩ :=
    collect_success schema driver w w' store h
  obtain ⟨rows, related, constructed⟩ :=
    PostgresSnapshot.restore_values schema results store restored
  exact ⟨distinct, commands, results, rows, compiled, selected, restored, related, constructed⟩

/-- Successful SELECT/extraction plus the sequence of the actual Reader's metadata and cell fetches. Every state is
shared with the corresponding SELECT and the next table. -/
inductive SelectCells (schema : Authz.Schema) (driver : Driver) :
    List (Db.Table × PostgresSql.Command) → List (Db.Table × PostgresSnapshot.Result) →
      Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : SelectCells schema driver [] [] w w
  | cons {table command commands result results reader w wm wn w' count w1 w2 w3 wc} :
      driver.select command w = .ok reader wm →
      PostgresResult.extract schema table reader wm = .ok result wn →
      reader.status wm = .ok .tuplesOk w1 →
      reader.rowCount w1 = .ok count w2 →
      reader.columnCount w2 = .ok (Int.ofNat result.columns.length) w3 →
      0 ≤ count →
      PostgresResult.Metadata reader result.columns.zipIdx w3 wc →
      PostgresResult.Rows reader (List.range result.columns.length)
        (List.range count.toNat) result.rows wc wn →
      result.rows.length = count.toNat →
      (∀ row ∈ result.rows, row.length = result.columns.length) →
      SelectCells schema driver commands results wn w' →
      SelectCells schema driver ((table, command) :: commands) ((table, result) :: results) w w'

/-- For every element of the list of successful SELECT/extractions, extracts the real Reader's status, row and column
counts, metadata in projection order, and NULL/value/byte-length fetches in row-column order. The IO state is shared
between a SELECT and the next table, and the returned row and column counts are preserved. -/
theorem Selects.cells (schema : Authz.Schema) (driver : Driver)
    (commands results w w') (h : Selects schema driver commands results w w') :
    SelectCells schema driver commands results w w' := by
  induction h with
  | nil => exact .nil _
  | cons hs he ht ih =>
    obtain ⟨count, w1, w2, w3, wc, status, rows, columns, nonneg, metadata,
      cells, height, width⟩ := PostgresResult.extract_cells _ _ _ _ _ _ he
    exact .cons hs he status rows columns nonneg metadata cells height width ih

/-- From normal termination of the real collect, ties into a single chain of evidence the up-front generation of all
SELECTs, the consecutive IO states of each SELECT and the real Reader's metadata and NULL/value/byte-length fetches, and
the per-tag JSON decoding of every table, row and attribute of the same extraction results together with the Map.make
construction of the returned Store. NULL attributes are absent, and non-NULL attributes have a successful JSON parse and
the Decoded relation. Map lookup, SQL semantics, and agreement with the external DB's actual state/FFI are not
included (which texts parse as which JSON is `Json.parse_ok_iff`). -/
theorem collect_cells_values (schema : Authz.Schema) (driver : Driver)
    (w w' : Void IO.RealWorld) (store : Db.Store)
    (h : collect schema driver w = .ok store w') :
    let tables := schema.tables.map Prod.fst
    tables.eraseDups = tables ∧
      ∃ commands results rows,
        List.Forall₂ (fun table entry => entry.1 = table ∧
          PostgresSql.selectTable schema table = .ok entry.2) tables commands ∧
        SelectCells schema driver commands results w w' ∧
        PostgresSnapshot.restore schema results = .ok store ∧
        List.Forall₂ (fun entry decoded => ∃ columns,
          (schema.tables.find? (fun table => table.1 == entry.1)).map Prod.snd = some columns ∧
          entry.2.columns = "_nyxis_id" :: columns ∧
          List.Forall₂ (PostgresSnapshot.ValueRow entry.1 columns) entry.2.rows decoded)
          results rows ∧
        store = Cedar.Data.Map.make rows.flatten := by
  obtain ⟨distinct, commands, results, rows, compiled, selected, restored, related, constructed⟩ :=
    collect_values schema driver w w' store h
  exact ⟨distinct, commands, results, rows, compiled, selected.cells schema driver,
    restored, related, constructed⟩

/-- Where a failed collect stopped, from the state `w` to the state `w'` with the error `e`. Before any SQL:
    `duplicate` (the schema's table names repeat) and `compile` (the SELECT of one table, the first whose generation was
    refused, could not be generated; those of the tables before it were), both a fixed refusal that leaves the IO
    state unchanged. After the
    SELECTs of all tables were generated: `select` (the SELECT of exactly one table failed) and `extract` (that SELECT
    returned a Reader and the extraction of its result stopped at one place, `PostgresResult.ExtractFailed`); in both
    the SELECT and extraction of every table before it succeeded in order in consecutive IO states (`Selects`), and no
    SELECT was issued for a table after it. `restore`: every SELECT and extraction succeeded and the results did not
    restore to a Store, a fixed refusal. -/
inductive CollectFailed (schema : Authz.Schema) (driver : Driver) (w : Void IO.RealWorld)
    (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | duplicate :
      (schema.tables.map Prod.fst).eraseDups ≠ schema.tables.map Prod.fst →
      e = IO.userError "Invalid PostgreSQL snapshot acquisition" → w' = w → CollectFailed schema driver w e w'
  | compile (before table after) (compiled : List (Db.Table × PostgresSql.Command)) (err) :
      (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst →
      schema.tables.map Prod.fst = before ++ table :: after →
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) before compiled →
      PostgresSql.selectTable schema table = .error err →
      e = IO.userError "Invalid PostgreSQL snapshot acquisition" → w' = w → CollectFailed schema driver w e w'
  | select (commands before table command after results wm) :
      (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst →
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands →
      commands = before ++ (table, command) :: after →
      Selects schema driver before results w wm →
      driver.select command wm = .error e w' → CollectFailed schema driver w e w'
  | extract (commands before table command after results wm reader wr) :
      (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst →
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands →
      commands = before ++ (table, command) :: after →
      Selects schema driver before results w wm →
      driver.select command wm = .ok reader wr →
      PostgresResult.ExtractFailed schema table reader wr e w' → CollectFailed schema driver w e w'
  | restore (commands results err) :
      (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst →
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands →
      Selects schema driver commands results w w' →
      PostgresSnapshot.restore schema results = .error err →
      e = IO.userError "Invalid PostgreSQL snapshot acquisition" → CollectFailed schema driver w e w'

/-- If the real collect ends with an error, it stopped at one place of `CollectFailed`: a fixed refusal before
    any SQL, the SELECT of one table, the extraction of one table's result, or the fixed refusal of results that do not
    restore to a Store. The error is that of the SELECT, that of the extraction (`PostgresResult.extract_error`), or
    the fixed error, and the final state is the one the stopping point left; no Store was returned. This covers any
    injected driver. That the place is one only is `collect_error_unique`, for the named form
    `CollectFailed.At`. Why `restore` refused and what the
    external DB did are not stated. -/
theorem collect_error (schema : Authz.Schema) (driver : Driver)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : collect schema driver w = .error e w') : CollectFailed schema driver w e w' := by
  unfold collect at h
  split at h
  · rename_i hd
    have hdist : (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst := by simpa using hd
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨commands, wm, hc, h2⟩
    · obtain ⟨before, table, after, compiled, wk, hxs, hbefore, hfail⟩ := mapM_error _ _ w w' e h1
      obtain ⟨hw, hcompiled⟩ := compiled_of_map schema _ _ w wk hbefore
      cases hsel : PostgresSql.selectTable schema table with
      | ok command =>
        simp only [hsel] at hfail
        change EST.Out.ok _ _ = EST.Out.error _ _ at hfail
        cases hfail
      | error err =>
        simp only [hsel] at hfail
        change EST.Out.error _ wk = EST.Out.error e w' at hfail
        cases hfail
        exact .compile before table after compiled err hdist hxs hcompiled hsel rfl hw
    · obtain ⟨hw, hcompiled⟩ := compiled_of_map schema _ _ w wm (mapM_success _ _ w wm commands hc)
      rw [hw] at h2
      change EST.bind _ _ w = .error e w' at h2
      rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with h3 | ⟨results, wn, hr, h4⟩
      · obtain ⟨before, entry, after, values, wk, hxs, hbefore, hfail⟩ := mapM_error _ _ w w' e h3
        rcases entry with ⟨table, command⟩
        have hsel := selects_of_map schema driver _ _ w wk hbefore
        change EST.bind (driver.select command) _ wk = .error e w' at hfail
        rcases (IOTrace.bind_error _ _ _ _ _).mp hfail with hs | ⟨reader, wr, hs, hx⟩
        · exact .select commands before table command after values wk hdist hcompiled hxs hsel hs
        · change EST.bind (PostgresResult.extract schema table reader) _ wr = .error e w' at hx
          rcases (IOTrace.bind_error _ _ _ _ _).mp hx with he | ⟨result, we, _, hp⟩
          · exact .extract commands before table command after values wk reader wr hdist hcompiled hxs hsel hs
              (PostgresResult.extract_error schema table reader wr w' e he)
          · change EST.Out.ok _ _ = EST.Out.error _ _ at hp
            cases hp
      · have hsel := selects_of_map schema driver _ _ w wn (mapM_success _ _ w wn results hr)
        cases hs : PostgresSnapshot.restore schema results with
        | ok restored =>
          simp only [hs] at h4
          change EST.Out.ok _ _ = EST.Out.error _ _ at h4
          cases h4
        | error err =>
          simp only [hs] at h4
          change EST.Out.error _ wn = EST.Out.error e w' at h4
          cases h4
          exact .restore commands results err hdist hcompiled hsel hs rfl
  · rename_i hd
    change EST.Out.error _ w = EST.Out.error e w' at h
    cases h
    exact .duplicate (by simpa using hd) rfl rfl

/-- A failed collect followed by a continuation: either collect itself stopped (`CollectFailed`; the continuation did
    not run), or collect returned a Store and the continuation given that Store failed from the state collect left.
    The error and the final state are those of the side that failed. -/
theorem collect_bind_error (schema : Authz.Schema) (driver : Driver) (body : Db.Store → IO α)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : (collect schema driver >>= body) w = .error e w') :
    CollectFailed schema driver w e w' ∨
    ∃ store wm, collect schema driver w = .ok store wm ∧ body store wm = .error e w' := by
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hc | hb
  · exact .inl (collect_error schema driver w w' e hc)
  · exact .inr hb

/-! ## The failure cases of `collect` are exclusive, and the stopping place is unique

`CollectFailed` says where a failed `collect` stopped. The statements below name the five places, and state for the
actual `collect` that exactly one of them holds, with one error and one final state, and that the table at which it
stopped is one only. -/

/-- The five places at which `collect` can stop, in the order `collect` reaches them. -/
inductive CollectStop where
  | duplicate | compile | select | extract | restore
  deriving DecidableEq, Repr

/-- `CollectFailed` with the place named. Each branch holds the premises of the constructor of the same name, except
    `extract`, which holds the failure of the actual `PostgresResult.extract` on the Reader the SELECT returned
    (`PostgresResult.extract_error` turns it into `PostgresResult.ExtractFailed`, and
    `PostgresResult.extract_error_unique` names the one place inside the extraction). -/
def CollectFailed.At (schema : Authz.Schema) (driver : Driver) (w : Void IO.RealWorld)
    (e : IO.Error) (w' : Void IO.RealWorld) : CollectStop → Prop
  | .duplicate => (schema.tables.map Prod.fst).eraseDups ≠ schema.tables.map Prod.fst ∧
      e = IO.userError "Invalid PostgreSQL snapshot acquisition" ∧ w' = w
  | .compile => (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
      ∃ before table after, ∃ compiled : List (Db.Table × PostgresSql.Command), ∃ err,
      schema.tables.map Prod.fst = before ++ table :: after ∧
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) before compiled ∧
      PostgresSql.selectTable schema table = .error err ∧
      e = IO.userError "Invalid PostgreSQL snapshot acquisition" ∧ w' = w
  | .select => (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
      ∃ commands before table command after results wm,
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands ∧
      commands = before ++ (table, command) :: after ∧
      Selects schema driver before results w wm ∧
      driver.select command wm = .error e w'
  | .extract => (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
      ∃ commands before table command after results wm reader wr,
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands ∧
      commands = before ++ (table, command) :: after ∧
      Selects schema driver before results w wm ∧
      driver.select command wm = .ok reader wr ∧
      PostgresResult.extract schema table reader wr = .error e w'
  | .restore => (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
      ∃ commands results err,
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands ∧
      Selects schema driver commands results w w' ∧
      PostgresSnapshot.restore schema results = .error err ∧
      e = IO.userError "Invalid PostgreSQL snapshot acquisition"

/-- Each named place gives the case of `CollectFailed` of the same name. -/
theorem CollectFailed.of_at {schema : Authz.Schema} {driver : Driver} {w w' : Void IO.RealWorld} {e : IO.Error}
    {stop : CollectStop} (h : CollectFailed.At schema driver w e w' stop) : CollectFailed schema driver w e w' := by
  cases stop <;> simp only [CollectFailed.At] at h
  · obtain ⟨hd, he, hw⟩ := h
    exact .duplicate hd he hw
  · obtain ⟨hd, before, table, after, compiled, err, hxs, hb, hsel, he, hw⟩ := h
    exact .compile before table after compiled err hd hxs hb hsel he hw
  · obtain ⟨hd, commands, before, table, command, after, results, wm, hc, hxs, hs, hf⟩ := h
    exact .select commands before table command after results wm hd hc hxs hs hf
  · obtain ⟨hd, commands, before, table, command, after, results, wm, reader, wr, hc, hxs, hs, hr, hf⟩ := h
    exact .extract commands before table command after results wm reader wr hd hc hxs hs hr
      (PostgresResult.extract_error schema table reader wr w' e hf)
  · obtain ⟨hd, commands, results, err, hc, hs, hr, he⟩ := h
    exact .restore commands results err hd hc hs hr he

/-- If the real collect ends with an error, it stopped at one of the five named places. -/
theorem collect_error_at (schema : Authz.Schema) (driver : Driver)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : collect schema driver w = .error e w') : ∃ stop, CollectFailed.At schema driver w e w' stop := by
  unfold collect at h
  split at h
  · rename_i hd
    have hdist : (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst := by simpa using hd
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨commands, wm, hc, h2⟩
    · obtain ⟨before, table, after, compiled, wk, hxs, hbefore, hfail⟩ := mapM_error _ _ w w' e h1
      obtain ⟨hw, hcompiled⟩ := compiled_of_map schema _ _ w wk hbefore
      cases hsel : PostgresSql.selectTable schema table with
      | ok command =>
        simp only [hsel] at hfail
        change EST.Out.ok _ _ = EST.Out.error _ _ at hfail
        cases hfail
      | error err =>
        simp only [hsel] at hfail
        change EST.Out.error _ wk = EST.Out.error e w' at hfail
        cases hfail
        exact ⟨.compile, hdist, before, table, after, compiled, err, hxs, hcompiled, hsel, rfl, hw⟩
    · obtain ⟨hw, hcompiled⟩ := compiled_of_map schema _ _ w wm (mapM_success _ _ w wm commands hc)
      rw [hw] at h2
      change EST.bind _ _ w = .error e w' at h2
      rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with h3 | ⟨results, wn, hr, h4⟩
      · obtain ⟨before, entry, after, values, wk, hxs, hbefore, hfail⟩ := mapM_error _ _ w w' e h3
        rcases entry with ⟨table, command⟩
        have hsel := selects_of_map schema driver _ _ w wk hbefore
        change EST.bind (driver.select command) _ wk = .error e w' at hfail
        rcases (IOTrace.bind_error _ _ _ _ _).mp hfail with hs | ⟨reader, wr, hs, hx⟩
        · exact ⟨.select, hdist, commands, before, table, command, after, values, wk, hcompiled, hxs, hsel, hs⟩
        · change EST.bind (PostgresResult.extract schema table reader) _ wr = .error e w' at hx
          rcases (IOTrace.bind_error _ _ _ _ _).mp hx with he | ⟨result, we, _, hp⟩
          · exact ⟨.extract, hdist, commands, before, table, command, after, values, wk, reader, wr, hcompiled, hxs,
              hsel, hs, he⟩
          · change EST.Out.ok _ _ = EST.Out.error _ _ at hp
            cases hp
      · have hsel := selects_of_map schema driver _ _ w wn (mapM_success _ _ w wn results hr)
        cases hs : PostgresSnapshot.restore schema results with
        | ok restored =>
          simp only [hs] at h4
          change EST.Out.ok _ _ = EST.Out.error _ _ at h4
          cases h4
        | error err =>
          simp only [hs] at h4
          change EST.Out.error _ wn = EST.Out.error e w' at h4
          cases h4
          exact ⟨.restore, hdist, commands, results, err, hcompiled, hsel, hs, rfl⟩
  · rename_i hd
    change EST.Out.error _ w = EST.Out.error e w' at h
    cases h
    exact ⟨.duplicate, by simpa using hd, rfl, rfl⟩

/-- The generated SELECTs are determined by the tables: two lists related to the same tables are equal. -/
theorem compiled_unique {schema : Authz.Schema} {tables : List Db.Table}
    {commands commands₂ : List (Db.Table × PostgresSql.Command)}
    (h : List.Forall₂ (fun table entry => entry.1 = table ∧
      PostgresSql.selectTable schema table = .ok entry.2) tables commands)
    (h₂ : List.Forall₂ (fun table entry => entry.1 = table ∧
      PostgresSql.selectTable schema table = .ok entry.2) tables commands₂) : commands = commands₂ := by
  induction h generalizing commands₂ with
  | nil => cases h₂; rfl
  | @cons table entry tables entries hx _ ih =>
    cases h₂ with
    | @cons _ entry₂ _ entries₂ hx₂ ht₂ =>
      obtain ⟨t, c⟩ := entry
      obtain ⟨t₂, c₂⟩ := entry₂
      obtain ⟨h1, h2⟩ := hx
      obtain ⟨h1₂, h2₂⟩ := hx₂
      simp only at h1 h2 h1₂ h2₂
      rw [h2] at h2₂
      cases h2₂
      rw [ih ht₂, h1, h1₂]

/-- Every table related to a generated SELECT has one: SELECT generation for it succeeded. -/
theorem compiled_ok {schema : Authz.Schema} {tables : List Db.Table}
    {commands : List (Db.Table × PostgresSql.Command)}
    (h : List.Forall₂ (fun table entry => entry.1 = table ∧
      PostgresSql.selectTable schema table = .ok entry.2) tables commands) :
    ∀ table ∈ tables, ∃ command, PostgresSql.selectTable schema table = .ok command := by
  induction h with
  | nil => intro table hm; cases hm
  | @cons table entry tables entries hx _ ih =>
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨entry.2, hx.2⟩
    · exact ih t hm

/-- The table whose SELECT could not be generated is one only: two splits of the same tables, each with the SELECTs
    of the tables before generated and that of the table at the split refused, are the same split, with the same
    generated SELECTs. -/
theorem compile_stop_unique {schema : Authz.Schema} {before before₂ after after₂ : List Db.Table}
    {table table₂ : Db.Table} {compiled compiled₂ : List (Db.Table × PostgresSql.Command)}
    {err err₂ : String}
    (hxs : before ++ table :: after = before₂ ++ table₂ :: after₂)
    (hb : List.Forall₂ (fun table entry => entry.1 = table ∧
      PostgresSql.selectTable schema table = .ok entry.2) before compiled)
    (hf : PostgresSql.selectTable schema table = .error err)
    (hb₂ : List.Forall₂ (fun table entry => entry.1 = table ∧
      PostgresSql.selectTable schema table = .ok entry.2) before₂ compiled₂)
    (hf₂ : PostgresSql.selectTable schema table₂ = .error err₂) :
    before = before₂ ∧ table = table₂ ∧ after = after₂ ∧ compiled = compiled₂ ∧ err = err₂ := by
  induction hb generalizing before₂ compiled₂ with
  | nil =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hxs
      obtain ⟨rfl, rfl⟩ := hxs
      rw [hf] at hf₂
      cases hf₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons hx₂ _ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, -⟩ := hxs
      rw [hx₂.2] at hf
      cases hf
  | @cons t entry ts entries hx _ ih =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, -⟩ := hxs
      rw [hx.2] at hf₂
      cases hf₂
    | @cons t₂ entry₂ ts₂ entries₂ hx₂ ht₂ =>
      simp only [List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, hxs⟩ := hxs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih hxs ht₂
      obtain ⟨t', c⟩ := entry
      obtain ⟨t₂', c₂⟩ := entry₂
      obtain ⟨h1, h2⟩ := hx
      obtain ⟨h1₂, h2₂⟩ := hx₂
      simp only at h1 h2 h1₂ h2₂
      rw [h2] at h2₂
      cases h2₂
      subst h1 h1₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The results of the SELECTs and extractions of a list of tables, and the state they leave, are determined by the
    starting state. -/
theorem Selects.unique {schema : Authz.Schema} {driver : Driver}
    {commands : List (Db.Table × PostgresSql.Command)} {results results₂ : List (Db.Table × PostgresSnapshot.Result)}
    {w w' w₂ : Void IO.RealWorld}
    (h : Selects schema driver commands results w w') (h₂ : Selects schema driver commands results₂ w w₂) :
    results = results₂ ∧ w' = w₂ := by
  induction h generalizing results₂ w₂ with
  | nil => cases h₂; exact ⟨rfl, rfl⟩
  | cons hs he _ ih =>
    cases h₂ with
    | cons hs₂ he₂ ht₂ =>
      rw [hs] at hs₂; cases hs₂
      rw [he] at he₂; cases he₂
      obtain ⟨rfl, rfl⟩ := ih ht₂
      exact ⟨rfl, rfl⟩

/-- One table's step went through from the state `w`: its SELECT returned a Reader and the extraction of that
    Reader's result succeeded. -/
def Passed (schema : Authz.Schema) (driver : Driver) (entry : Db.Table × PostgresSql.Command)
    (w : Void IO.RealWorld) : Prop :=
  ∃ reader wr result wn, driver.select entry.2 w = .ok reader wr ∧
    PostgresResult.extract schema entry.1 reader wr = .ok result wn

/-- A table inside a list whose SELECTs and extractions all succeeded went through, from the state the tables before
    it left. -/
theorem Selects.passed {schema : Authz.Schema} {driver : Driver}
    {before after : List (Db.Table × PostgresSql.Command)} {entry : Db.Table × PostgresSql.Command}
    {results values : List (Db.Table × PostgresSnapshot.Result)} {w w' wm : Void IO.RealWorld}
    (h : Selects schema driver (before ++ entry :: after) results w w')
    (hb : Selects schema driver before values w wm) : Passed schema driver entry wm := by
  induction hb generalizing results with
  | nil =>
    cases h with
    | cons hs he _ => exact ⟨_, _, _, _, hs, he⟩
  | cons hs he _ ih =>
    cases h with
    | cons hs₂ he₂ ht₂ =>
      rw [hs] at hs₂; cases hs₂
      rw [he] at he₂; cases he₂
      exact ih ht₂

/-- The table at which the SELECTs stopped is one only: two splits of the same commands, each with the tables before
    going through in order from the same starting state and the table at the split not going through, are the same
    split, with the same results and the same state before the stopping table. -/
theorem Selects.stop_unique {schema : Authz.Schema} {driver : Driver}
    {before before₂ after after₂ : List (Db.Table × PostgresSql.Command)}
    {entry entry₂ : Db.Table × PostgresSql.Command}
    {results results₂ : List (Db.Table × PostgresSnapshot.Result)} {w wm wm₂ : Void IO.RealWorld}
    (hxs : before ++ entry :: after = before₂ ++ entry₂ :: after₂)
    (hb : Selects schema driver before results w wm) (hf : ¬Passed schema driver entry wm)
    (hb₂ : Selects schema driver before₂ results₂ w wm₂) (hf₂ : ¬Passed schema driver entry₂ wm₂) :
    before = before₂ ∧ entry = entry₂ ∧ after = after₂ ∧ results = results₂ ∧ wm = wm₂ := by
  induction hb generalizing before₂ results₂ with
  | nil =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hxs
      obtain ⟨rfl, rfl⟩ := hxs
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons hs₂ he₂ _ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, -⟩ := hxs
      exact absurd ⟨_, _, _, _, hs₂, he₂⟩ hf
  | cons hs he _ ih =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, -⟩ := hxs
      exact absurd ⟨_, _, _, _, hs, he⟩ hf₂
    | cons hs₂ he₂ ht₂ =>
      simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at hxs
      obtain ⟨⟨rfl, rfl⟩, hxs⟩ := hxs
      rw [hs] at hs₂; cases hs₂
      rw [he] at he₂; cases he₂
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih hxs hf ht₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A table whose SELECT failed did not go through. -/
theorem Passed.not_select_error {schema : Authz.Schema} {driver : Driver} {table : Db.Table}
    {command : PostgresSql.Command} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : driver.select command w = .error e w') : ¬Passed schema driver (table, command) w := by
  rintro ⟨reader, wr, result, wn, hs, -⟩
  rw [h] at hs
  cases hs

/-- A table whose extraction failed did not go through. -/
theorem Passed.not_extract_error {schema : Authz.Schema} {driver : Driver} {table : Db.Table}
    {command : PostgresSql.Command} {w wr w' : Void IO.RealWorld} {e : IO.Error} {reader : PostgresResult.Reader}
    (hs : driver.select command w = .ok reader wr)
    (h : PostgresResult.extract schema table reader wr = .error e w') :
    ¬Passed schema driver (table, command) w := by
  rintro ⟨reader₂, wr₂, result, wn, hs₂, he₂⟩
  rw [hs] at hs₂
  cases hs₂
  rw [h] at he₂
  cases he₂

/-- The named places of a failed `collect` are exclusive: for one schema, driver and starting state there is one
    place only, with one error and one final state. -/
theorem CollectFailed.At.unique {schema : Authz.Schema} {driver : Driver}
    {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} {stop stop₂ : CollectStop}
    (h : CollectFailed.At schema driver w e w' stop) (h₂ : CollectFailed.At schema driver w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop <;> cases stop₂ <;> simp only [CollectFailed.At] at h h₂
  case duplicate.duplicate => exact ⟨rfl, h.2.1.trans h₂.2.1.symm, h.2.2.trans h₂.2.2.symm⟩
  case compile.compile =>
    obtain ⟨-, before, table, after, compiled, err, -, -, -, he, hw⟩ := h
    obtain ⟨-, before₂, table₂, after₂, compiled₂, err₂, -, -, -, he₂, hw₂⟩ := h₂
    exact ⟨rfl, he.trans he₂.symm, hw.trans hw₂.symm⟩
  case compile.select =>
    obtain ⟨-, before, table, after, compiled, err, hxs, -, hsel, -⟩ := h
    obtain ⟨-, commands, -, -, -, -, -, -, hc, -⟩ := h₂
    obtain ⟨c, hok⟩ := compiled_ok hc table (by rw [hxs]; simp)
    rw [hsel] at hok; cases hok
  case compile.extract =>
    obtain ⟨-, before, table, after, compiled, err, hxs, -, hsel, -⟩ := h
    obtain ⟨-, commands, -, -, -, -, -, -, -, -, hc, -⟩ := h₂
    obtain ⟨c, hok⟩ := compiled_ok hc table (by rw [hxs]; simp)
    rw [hsel] at hok; cases hok
  case compile.restore =>
    obtain ⟨-, before, table, after, compiled, err, hxs, -, hsel, -⟩ := h
    obtain ⟨-, commands, -, -, hc, -⟩ := h₂
    obtain ⟨c, hok⟩ := compiled_ok hc table (by rw [hxs]; simp)
    rw [hsel] at hok; cases hok
  case select.compile =>
    obtain ⟨-, commands, -, -, -, -, -, -, hc, -⟩ := h
    obtain ⟨-, before, table, after, compiled, err, hxs, -, hsel, -⟩ := h₂
    obtain ⟨c, hok⟩ := compiled_ok hc table (by rw [hxs]; simp)
    rw [hsel] at hok; cases hok
  case extract.compile =>
    obtain ⟨-, commands, -, -, -, -, -, -, -, -, hc, -⟩ := h
    obtain ⟨-, before, table, after, compiled, err, hxs, -, hsel, -⟩ := h₂
    obtain ⟨c, hok⟩ := compiled_ok hc table (by rw [hxs]; simp)
    rw [hsel] at hok; cases hok
  case restore.compile =>
    obtain ⟨-, commands, -, -, hc, -⟩ := h
    obtain ⟨-, before, table, after, compiled, err, hxs, -, hsel, -⟩ := h₂
    obtain ⟨c, hok⟩ := compiled_ok hc table (by rw [hxs]; simp)
    rw [hsel] at hok; cases hok
  case select.select =>
    obtain ⟨-, commands, before, table, command, after, results, wm, hc, hxs, hs, hf⟩ := h
    obtain ⟨-, commands₂, before₂, table₂, command₂, after₂, results₂, wm₂, hc₂, hxs₂, hs₂, hf₂⟩ := h₂
    obtain rfl := compiled_unique hc hc₂
    obtain ⟨-, hentry, -, -, rfl⟩ := Selects.stop_unique (hxs.symm.trans hxs₂) hs
      (Passed.not_select_error hf) hs₂ (Passed.not_select_error hf₂)
    cases hentry
    rw [hf] at hf₂; cases hf₂
    exact ⟨rfl, rfl, rfl⟩
  case select.extract =>
    obtain ⟨-, commands, before, table, command, after, results, wm, hc, hxs, hs, hf⟩ := h
    obtain ⟨-, commands₂, before₂, table₂, command₂, after₂, results₂, wm₂, reader₂, wr₂, hc₂, hxs₂, hs₂, hr₂,
      hf₂⟩ := h₂
    obtain rfl := compiled_unique hc hc₂
    obtain ⟨-, hentry, -, -, rfl⟩ := Selects.stop_unique (hxs.symm.trans hxs₂) hs
      (Passed.not_select_error hf) hs₂ (Passed.not_extract_error hr₂ hf₂)
    cases hentry
    rw [hf] at hr₂; cases hr₂
  case extract.select =>
    obtain ⟨-, commands, before, table, command, after, results, wm, reader, wr, hc, hxs, hs, hr, hf⟩ := h
    obtain ⟨-, commands₂, before₂, table₂, command₂, after₂, results₂, wm₂, hc₂, hxs₂, hs₂, hf₂⟩ := h₂
    obtain rfl := compiled_unique hc hc₂
    obtain ⟨-, hentry, -, -, rfl⟩ := Selects.stop_unique (hxs.symm.trans hxs₂) hs
      (Passed.not_extract_error hr hf) hs₂ (Passed.not_select_error hf₂)
    cases hentry
    rw [hf₂] at hr; cases hr
  case extract.extract =>
    obtain ⟨-, commands, before, table, command, after, results, wm, reader, wr, hc, hxs, hs, hr, hf⟩ := h
    obtain ⟨-, commands₂, before₂, table₂, command₂, after₂, results₂, wm₂, reader₂, wr₂, hc₂, hxs₂, hs₂, hr₂,
      hf₂⟩ := h₂
    obtain rfl := compiled_unique hc hc₂
    obtain ⟨-, hentry, -, -, rfl⟩ := Selects.stop_unique (hxs.symm.trans hxs₂) hs
      (Passed.not_extract_error hr hf) hs₂ (Passed.not_extract_error hr₂ hf₂)
    cases hentry
    rw [hr] at hr₂; cases hr₂
    rw [hf] at hf₂; cases hf₂
    exact ⟨rfl, rfl, rfl⟩
  case select.restore =>
    obtain ⟨-, commands, before, table, command, after, results, wm, hc, hxs, hs, hf⟩ := h
    obtain ⟨-, commands₂, results₂, err₂, hc₂, hs₂, -⟩ := h₂
    obtain rfl := compiled_unique hc hc₂
    rw [hxs] at hs₂
    exact absurd (hs₂.passed hs) (Passed.not_select_error hf)
  case extract.restore =>
    obtain ⟨-, commands, before, table, command, after, results, wm, reader, wr, hc, hxs, hs, hr, hf⟩ := h
    obtain ⟨-, commands₂, results₂, err₂, hc₂, hs₂, -⟩ := h₂
    obtain rfl := compiled_unique hc hc₂
    rw [hxs] at hs₂
    exact absurd (hs₂.passed hs) (Passed.not_extract_error hr hf)
  case restore.select =>
    obtain ⟨-, commands, results, err, hc, hs, -⟩ := h
    obtain ⟨-, commands₂, before₂, table₂, command₂, after₂, results₂, wm₂, hc₂, hxs₂, hs₂, hf₂⟩ := h₂
    obtain rfl := compiled_unique hc hc₂
    rw [hxs₂] at hs
    exact absurd (hs.passed hs₂) (Passed.not_select_error hf₂)
  case restore.extract =>
    obtain ⟨-, commands, results, err, hc, hs, -⟩ := h
    obtain ⟨-, commands₂, before₂, table₂, command₂, after₂, results₂, wm₂, reader₂, wr₂, hc₂, hxs₂, hs₂, hr₂,
      hf₂⟩ := h₂
    obtain rfl := compiled_unique hc hc₂
    rw [hxs₂] at hs
    exact absurd (hs.passed hs₂) (Passed.not_extract_error hr₂ hf₂)
  case restore.restore =>
    obtain ⟨-, commands, results, err, hc, hs, -, he⟩ := h
    obtain ⟨-, commands₂, results₂, err₂, hc₂, hs₂, -, he₂⟩ := h₂
    obtain rfl := compiled_unique hc hc₂
    obtain ⟨-, hw⟩ := hs.unique hs₂
    exact ⟨rfl, he.trans he₂.symm, hw⟩
  all_goals first | exact absurd h₂.1 h.1 | exact absurd h.1 h₂.1

/-- The place at which a failed `collect` stopped is unique: `collect_error_at` gives one, and no other holds for the
    same schema, driver and starting state, nor the same place with another error or final state. -/
theorem collect_error_unique (schema : Authz.Schema) (driver : Driver)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : collect schema driver w = .error e w') :
    ∃ stop, CollectFailed.At schema driver w e w' stop ∧
      ∀ stop₂ e₂ w₂, CollectFailed.At schema driver w e₂ w₂ stop₂ → stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hat⟩ := collect_error_at schema driver w w' e h
  refine ⟨stop, hat, fun stop₂ e₂ w₂ h₂ => ?_⟩
  obtain ⟨hs, he, hw⟩ := hat.unique h₂
  exact ⟨hs.symm, he.symm, hw.symm⟩

/-! ## The converses: `collect` ends exactly as the named forms say

`collect_success` and `collect_error_at` go from the actual `collect` to statements about the driver's SELECTs and the
extractions. The statements below go back. They are relative to the driver like everything above; what the DB behind
it does is not stated. -/

/-- The conclusion of `collect_success` under a name: the table names do not repeat, the SELECT of every table was
    generated, the SELECT and extraction of every table succeeded in order in consecutive IO states from `w` to `w'`,
    and their results restore to `store`. -/
def Collected (schema : Authz.Schema) (driver : Driver) (store : Db.Store) (w w' : Void IO.RealWorld) : Prop :=
  (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
    ∃ commands results,
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands ∧
      Selects schema driver commands results w w' ∧
      PostgresSnapshot.restore schema results = .ok store

/-- If the real collect terminates normally, `Collected` holds of the Store it returned (`collect_success`). -/
theorem collect_collected (schema : Authz.Schema) (driver : Driver)
    (w w' : Void IO.RealWorld) (store : Db.Store)
    (h : collect schema driver w = .ok store w') : Collected schema driver store w w' :=
  collect_success schema driver w w' store h

/-- The Store and the final state of `Collected` are determined by the schema, the driver and the starting state. -/
theorem Collected.unique {schema : Authz.Schema} {driver : Driver} {store store₂ : Db.Store}
    {w w' w₂ : Void IO.RealWorld}
    (h : Collected schema driver store w w') (h₂ : Collected schema driver store₂ w w₂) :
    store = store₂ ∧ w' = w₂ := by
  obtain ⟨-, commands, results, hc, hs, hr⟩ := h
  obtain ⟨-, commands₂, results₂, hc₂, hs₂, hr₂⟩ := h₂
  obtain rfl := compiled_unique hc hc₂
  obtain ⟨rfl, rfl⟩ := hs.unique hs₂
  rw [hr] at hr₂
  cases hr₂
  exact ⟨rfl, rfl⟩

/-- No named place of a failed `collect` holds together with `Collected` from the same starting state. -/
theorem CollectFailed.At.not_collected {schema : Authz.Schema} {driver : Driver} {store : Db.Store}
    {w w' w₂ : Void IO.RealWorld} {e : IO.Error} {stop : CollectStop}
    (h : CollectFailed.At schema driver w e w' stop) : ¬Collected schema driver store w w₂ := by
  rintro ⟨hd₂, commands₂, results₂, hc₂, hs₂, hr₂⟩
  cases stop <;> simp only [CollectFailed.At] at h
  case duplicate => exact h.1 hd₂
  case compile =>
    obtain ⟨-, before, table, after, compiled, err, hxs, -, hsel, -⟩ := h
    obtain ⟨c, hok⟩ := compiled_ok hc₂ table (by rw [hxs]; simp)
    rw [hsel] at hok; cases hok
  case select =>
    obtain ⟨-, commands, before, table, command, after, results, wm, hc, hxs, hs, hf⟩ := h
    obtain rfl := compiled_unique hc hc₂
    rw [hxs] at hs₂
    exact absurd (hs₂.passed hs) (Passed.not_select_error hf)
  case extract =>
    obtain ⟨-, commands, before, table, command, after, results, wm, reader, wr, hc, hxs, hs, hr, hf⟩ := h
    obtain rfl := compiled_unique hc hc₂
    rw [hxs] at hs₂
    exact absurd (hs₂.passed hs) (Passed.not_extract_error hr hf)
  case restore =>
    obtain ⟨-, commands, results, err, hc, hs, hr, -⟩ := h
    obtain rfl := compiled_unique hc hc₂
    obtain ⟨rfl, -⟩ := hs.unique hs₂
    rw [hr] at hr₂
    cases hr₂

/-- The converse of `collect_error_at`: if a named place of a failed `collect` holds, the real collect ends with that
    error in that final state. -/
theorem CollectFailed.At.collect_fails {schema : Authz.Schema} {driver : Driver}
    {w w' : Void IO.RealWorld} {e : IO.Error} {stop : CollectStop}
    (h : CollectFailed.At schema driver w e w' stop) : collect schema driver w = .error e w' := by
  cases hx : collect schema driver w with
  | ok store w₂ => exact absurd (collect_collected schema driver w w₂ store hx) h.not_collected
  | error e₂ w₂ =>
    obtain ⟨stop₂, h₂⟩ := collect_error_at schema driver w w₂ e₂ hx
    obtain ⟨-, rfl, rfl⟩ := h.unique h₂
    rfl

/-- The real collect ends with an error exactly when one of the five named places holds (`collect_error_at` and its
    converse). -/
theorem collect_error_iff (schema : Authz.Schema) (driver : Driver) (w w' : Void IO.RealWorld) (e : IO.Error) :
    collect schema driver w = .error e w' ↔ ∃ stop, CollectFailed.At schema driver w e w' stop :=
  ⟨collect_error_at schema driver w w' e, fun ⟨_, h⟩ => h.collect_fails⟩

/-- The converse of `collect_collected`: if `Collected` holds, the real collect returns that Store in that final
    state. -/
theorem Collected.collect_ok {schema : Authz.Schema} {driver : Driver} {store : Db.Store}
    {w w' : Void IO.RealWorld}
    (h : Collected schema driver store w w') : collect schema driver w = .ok store w' := by
  cases hx : collect schema driver w with
  | ok store₂ w₂ =>
    obtain ⟨rfl, rfl⟩ := h.unique (collect_collected schema driver w w₂ store₂ hx)
    rfl
  | error e₂ w₂ =>
    obtain ⟨stop₂, h₂⟩ := collect_error_at schema driver w w₂ e₂ hx
    exact absurd h h₂.not_collected

/-- The real collect terminates normally exactly when `Collected` holds of the Store and the final state. -/
theorem collect_ok_iff (schema : Authz.Schema) (driver : Driver) (w w' : Void IO.RealWorld) (store : Db.Store) :
    collect schema driver w = .ok store w' ↔ Collected schema driver store w w' :=
  ⟨collect_collected schema driver w w' store, fun h => h.collect_ok⟩

/-- Uses the fixed lean-pq connection, text-format results and the checked SELECT status. -/
def driver (conn : LeanPq.Handle) : Driver where
  select := fun command => do
    let result ← Postgres.exec conn command.sql command.parameters .tuplesOk
    return PostgresResult.reader result

/-- If the real driver's select terminates normally, the checked `Postgres.exec` of the command's SQL and parameters
    with the expected status `tuplesOk` succeeded on that connection, and the Reader returned is the one over that
    result. What PostgreSQL did with the SQL is not included. -/
theorem driver_select_success (conn : LeanPq.Handle) (command : PostgresSql.Command)
    (w w' : Void IO.RealWorld) (reader : PostgresResult.Reader)
    (h : (driver conn).select command w = .ok reader w') :
    ∃ result, Postgres.exec conn command.sql command.parameters .tuplesOk w = .ok result w' ∧
      reader = PostgresResult.reader result := by
  change EST.bind _ _ w = .ok reader w' at h
  obtain ⟨result, wm, hx, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  change EST.Out.ok _ wm = EST.Out.ok reader w' at hp
  cases hp
  exact ⟨result, hx, rfl⟩

/-- If the real driver's select ends with an error, the checked `Postgres.exec` of that command ended with that error
    (`Postgres.exec_error`) and nothing ran after it. -/
theorem driver_select_error (conn : LeanPq.Handle) (command : PostgresSql.Command)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : (driver conn).select command w = .error e w') :
    Postgres.exec conn command.sql command.parameters .tuplesOk w = .error e w' := by
  change EST.bind _ _ w = .error e w' at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨result, wm, _, hp⟩
  · exact hx
  · change EST.Out.ok _ _ = EST.Out.error _ _ at hp
    cases hp

/-- The real driver's select terminates normally with a Reader exactly when the checked `Postgres.exec` of the
    command's SQL and parameters with the expected status `tuplesOk` succeeded on that connection between the same
    states, and the Reader is the one over that result (the converse of `driver_select_success`). -/
theorem driver_select_ok_iff (conn : LeanPq.Handle) (command : PostgresSql.Command)
    (w w' : Void IO.RealWorld) (reader : PostgresResult.Reader) :
    (driver conn).select command w = .ok reader w' ↔
      ∃ result, Postgres.exec conn command.sql command.parameters .tuplesOk w = .ok result w' ∧
        reader = PostgresResult.reader result := by
  constructor
  · exact driver_select_success conn command w w' reader
  · rintro ⟨result, hx, rfl⟩
    change EST.bind _ _ w = .ok _ w'
    exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨result, w', hx, rfl⟩

/-- The real driver's select ends with an error exactly when the checked `Postgres.exec` of that command ended with
    that error between the same states (the converse of `driver_select_error`). -/
theorem driver_select_error_iff (conn : LeanPq.Handle) (command : PostgresSql.Command)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    (driver conn).select command w = .error e w' ↔
      Postgres.exec conn command.sql command.parameters .tuplesOk w = .error e w' := by
  constructor
  · exact driver_select_error conn command w w' e
  · intro hx
    change EST.bind _ _ w = .error e w'
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- A new connection, a checked SERIALIZABLE transaction, and a snapshot and continuation on the same connection. The
continuation's value is returned only after COMMIT succeeds. A failure is returned as it is, after at most one ROLLBACK
attempt on the same connection (`withSnapshot_error_iff`, `Postgres.transaction_error`); the connection is not returned
to the caller. The continuation is trusted core code, not an application handler: it must execute only operations the model has authorized.
-/
def withSnapshot (conninfo : String) (schema : Authz.Schema)
    (body : LeanPq.Handle → Db.Store → IO α) : IO α :=
  Postgres.withTransaction conninfo fun conn => do
    let store ← collect schema (driver conn)
    body conn store

/-- If the real withSnapshot terminates normally, the new connection, idle, the BEGIN tag and inTransaction, collect on
the same connection, the continuation given the resulting Store, the health check, and the COMMIT tag and idle succeed
in order, and the continuation's value is returned unchanged. This is a claim about the real IO definitions; agreement
between the fetched rows and the external DB's actual state is not included. -/
theorem withSnapshot_success (conninfo : String) (schema : Authz.Schema)
    (body : LeanPq.Handle → Db.Store → IO α)
    (w w' : Void IO.RealWorld) (value : α)
    (h : withSnapshot conninfo schema body w = .ok value w') :
    ∃ conn store wc w₀ w₁ w₂ w₃ w₄ w₅ w₆,
      Postgres.connect conninfo w = .ok conn wc ∧
      (Postgres.driver conn).status wc = .ok .idle w₀ ∧
      (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
      (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
      collect schema (driver conn) w₂ = .ok store w₃ ∧
      body conn store w₃ = .ok value w₄ ∧
      (Postgres.driver conn).status w₄ = .ok .inTransaction w₅ ∧
      (Postgres.driver conn).command "COMMIT" w₅ = .ok "COMMIT" w₆ ∧
      (Postgres.driver conn).status w₆ = .ok .idle w' := by
  obtain ⟨conn, wc, hc, ht⟩ := Postgres.withTransaction_success conninfo _ w w' value h
  obtain ⟨w₀, w₁, w₂, w₄, w₅, w₆, hi, hb, hs, hbody, hh, hm, he⟩ :=
    Postgres.transaction_success _ _ wc w' value ht
  change EST.bind (collect schema (driver conn)) (body conn) w₂ = .ok value w₄ at hbody
  unfold EST.bind at hbody
  split at hbody
  · rename_i store w₃ hcollect
    exact ⟨conn, store, wc, w₀, w₁, w₂, w₃, w₄, w₅, w₆,
      hc, hi, hb, hs, hcollect, hbody, hh, hm, he⟩
  · cases hbody

/-- If the real withSnapshot ends with an error, either the new connection did not open (no transaction was started),
    or it opened and the `Postgres.transaction` on that same connection, whose body is collect followed by the
    continuation, ended with that error. `Postgres.transaction_error` says where such a transaction failed and that one
    ROLLBACK was attempted, and `collect_bind_error` splits a failure of its body into collect's and the
    continuation's; the three are not composed into one statement here. -/
theorem withSnapshot_error (conninfo : String) (schema : Authz.Schema)
    (body : LeanPq.Handle → Db.Store → IO α)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : withSnapshot conninfo schema body w = .error e w') :
    Postgres.connect conninfo w = .error e w' ∨
    ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
      Postgres.transaction (Postgres.driver conn) (collect schema (driver conn) >>= body conn) wc =
        .error e w' :=
  Postgres.withTransaction_error conninfo _ w w' e h

/-! ## The converses for `collect` followed by a continuation, and for `withSnapshot`

`collect_bind_error` and `withSnapshot_success` / `withSnapshot_error` go from the actual functions to statements about
the layer below. The statements below are the equivalences, so that each of these layers of the reference path
(`withSnapshot`, `Postgres.transaction`, `collect` followed by the continuation, `collect`, `PostgresResult.extract`)
has one for its actual function. Opening the connection (`Postgres.connect_ok_iff` / `connect_error_iff`) and the
production driver's `select` (`driver_select_ok_iff` / `driver_select_error_iff`) have theirs next to their one-way
statements. The statements below are relative to the connection and the driver like everything above. -/

/-- The real collect followed by a continuation terminates normally with a value exactly when `Collected` holds of some
    Store and state, and the continuation given that Store terminates normally with that value from that state. -/
theorem collect_bind_ok_iff (schema : Authz.Schema) (driver : Driver) (body : Db.Store → IO α)
    (w w' : Void IO.RealWorld) (value : α) :
    (collect schema driver >>= body) w = .ok value w' ↔
      ∃ store wm, Collected schema driver store w wm ∧ body store wm = .ok value w' := by
  constructor
  · intro h
    obtain ⟨store, wm, hc, hb⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    exact ⟨store, wm, collect_collected schema driver w wm store hc, hb⟩
  · rintro ⟨store, wm, hc, hb⟩
    exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨store, wm, hc.collect_ok, hb⟩

/-- The real collect followed by a continuation ends with an error exactly when one of the five named places of a
    failed `collect` holds with that error and final state (those of that failed `collect`), or `Collected` holds of
    some Store and state and the continuation given that Store ends with that error from that state
    (`collect_bind_error` and its converse). -/
theorem collect_bind_error_iff (schema : Authz.Schema) (driver : Driver) (body : Db.Store → IO α)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    (collect schema driver >>= body) w = .error e w' ↔
      ((∃ stop, CollectFailed.At schema driver w e w' stop) ∨
       ∃ store wm, Collected schema driver store w wm ∧ body store wm = .error e w') := by
  constructor
  · intro h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hc | ⟨store, wm, hc, hb⟩
    · exact .inl (collect_error_at schema driver w w' e hc)
    · exact .inr ⟨store, wm, collect_collected schema driver w wm store hc, hb⟩
  · rintro (⟨stop, hat⟩ | ⟨store, wm, hc, hb⟩)
    · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hat.collect_fails)
    · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨store, wm, hc.collect_ok, hb⟩)

/-- The actual `withSnapshot` terminates normally with a value exactly when the new connection opened and the
    `Postgres.transaction` on that same connection, whose body is collect followed by the continuation, terminated
    normally with that value (`Postgres.transaction_ok_iff`, `collect_bind_ok_iff`). -/
theorem withSnapshot_ok_iff (conninfo : String) (schema : Authz.Schema)
    (body : LeanPq.Handle → Db.Store → IO α)
    (w w' : Void IO.RealWorld) (value : α) :
    withSnapshot conninfo schema body w = .ok value w' ↔
      ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
        Postgres.transaction (Postgres.driver conn) (collect schema (driver conn) >>= body conn) wc =
          .ok value w' :=
  Postgres.withTransaction_ok_iff conninfo _ w w' value

/-- The actual `withSnapshot` ends with an error exactly when the new connection did not open with that error, or it
    opened and the `Postgres.transaction` on that same connection, whose body is collect followed by the continuation,
    ended with that error (`withSnapshot_error` and its converse; `Postgres.transaction_error_iff`,
    `collect_bind_error_iff`). -/
theorem withSnapshot_error_iff (conninfo : String) (schema : Authz.Schema)
    (body : LeanPq.Handle → Db.Store → IO α)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    withSnapshot conninfo schema body w = .error e w' ↔
      (Postgres.connect conninfo w = .error e w' ∨
       ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
         Postgres.transaction (Postgres.driver conn) (collect schema (driver conn) >>= body conn) wc =
           .error e w') :=
  Postgres.withTransaction_error_iff conninfo _ w w' e

/-! ## The SELECTs `collect` hands to the driver, whether it succeeds or fails

`collect_ok_iff` and `collect_error_iff` describe a `collect` through the record of what it did. The statements below
are of another kind and need no record: the actual `collect`, as an IO action, depends on the driver only through its
answers to the core-generated whole-table SELECTs. They hold alike for a `collect` that succeeded and for one that ended
with an error part-way. -/

/-- The commands `collect` hands to the driver: the core-generated whole-table SELECT of one table
    (`PostgresSql.selectTable`). -/
def Selected (schema : Authz.Schema) (command : PostgresSql.Command) : Prop :=
  ∃ table, PostgresSql.selectTable schema table = .ok command

/-- Two drivers that are the same IO action on every command `collect` generates. On any other command they may differ
    arbitrarily. -/
def Agree (schema : Authz.Schema) (driver driver' : Driver) : Prop :=
  ∀ command, Selected schema command → driver.select command = driver'.select command

private theorem bind_congr_at {α β : Type} {x y : IO α} {f g : α → IO β} {w : Void IO.RealWorld}
    (hx : x = y) (h : ∀ a w', x w = .ok a w' → f a w' = g a w') : (x >>= f) w = (y >>= g) w := by
  subst hx
  change EST.bind x f w = EST.bind x g w
  unfold EST.bind
  cases hx : x w with
  | error e we => rfl
  | ok a wm => exact h a wm hx

private theorem mapM_loop_congr_mem {α β : Type} (f g : α → IO β) (l : List α) (h : ∀ a ∈ l, f a = g a) :
    ∀ acc, List.mapM.loop f l acc = List.mapM.loop g l acc := by
  induction l with
  | nil => intro acc; rfl
  | cons a rest ih =>
    intro acc
    change (f a >>= fun b => List.mapM.loop f rest (b :: acc)) = (g a >>= fun b => List.mapM.loop g rest (b :: acc))
    rw [h a (List.mem_cons.mpr (.inl rfl))]
    exact congrArg (fun k => g a >>= k)
      (funext fun b => ih (fun x hx => h x (List.mem_cons.mpr (.inr hx))) (b :: acc))

private theorem mapM_congr_mem {α β : Type} (f g : α → IO β) (l : List α) (h : ∀ a ∈ l, f a = g a) :
    l.mapM f = l.mapM g :=
  mapM_loop_congr_mem f g l h []

private theorem selected_of_compiled (schema : Authz.Schema) (tables : List Db.Table)
    (commands : List (Db.Table × PostgresSql.Command))
    (h : List.Forall₂ (fun table entry => entry.1 = table ∧
      PostgresSql.selectTable schema table = .ok entry.2) tables commands) :
    ∀ entry ∈ commands, Selected schema entry.2 := by
  induction h with
  | nil => intro entry he; cases he
  | cons hr _ ih =>
    intro entry he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, hr.2⟩
    · exact ih entry he

/-- The actual `collect` depends on the driver only through its answers to core-generated whole-table SELECTs. If two
    drivers are the same IO action on every command that is the core-generated SELECT of some table (`Selected`), then
    `collect` over one and `collect` over the other are the same IO action: from every IO state they end alike — in
    the same Store or in the same error, and in the same IO state. No premise about termination: this covers a
    `collect` that failed part-way as much as one that succeeded. Not stated: how many SELECTs a failed `collect`
    issued before failing (`CollectFailed.At` states where it stopped), and what PostgreSQL does with a SELECT. -/
theorem collect_agree (schema : Authz.Schema) (driver driver' : Driver) (h : Agree schema driver driver') :
    collect schema driver = collect schema driver' := by
  funext w
  unfold collect
  split
  · refine bind_congr_at rfl ?_
    intro commands wm hc
    obtain ⟨_, hcompiled⟩ := compiled_of_map schema _ _ w wm (mapM_success _ _ w wm commands hc)
    have hmem := selected_of_compiled schema _ _ hcompiled
    refine bind_congr_at (mapM_congr_mem _ _ _ (fun entry he => ?_)) ?_
    · rcases entry with ⟨table, command⟩
      simp only [h command (hmem _ he)]
    · intro results wn _
      rfl
  · rfl

open Classical in
/-- The same driver, except that it refuses — without calling the given one — every command that is not a
    core-generated whole-table SELECT. Used only to state `collect_confined`; nothing executes it. -/
noncomputable def confined (schema : Authz.Schema) (driver : Driver) : Driver where
  select := fun command => if Selected schema command then driver.select command else invalid

theorem confined_agree (schema : Authz.Schema) (driver : Driver) : Agree schema driver (confined schema driver) := by
  intro command hc
  unfold confined
  simp only [hc, ↓reduceIte]

/-- The actual `collect` never needs the driver for anything but a core-generated whole-table SELECT, on any path.
    Replacing the driver by the one that refuses every other command without issuing it (`confined`) changes nothing:
    `collect` is the same IO action, so a `collect` that ended in an error ends in the same error and the same IO state
    over the refusing driver, and so does one that succeeded. This is an equality of IO actions and not a record of
    calls: it says that on no path, completed or failed, does `collect` need the driver for a command other than a
    `selectTable` command generated by the core from the schema. -/
theorem collect_confined (schema : Authz.Schema) (driver : Driver) :
    collect schema driver = collect schema (confined schema driver) :=
  collect_agree schema driver _ (confined_agree schema driver)

/-- The text of every command `collect` generates is read by `PostgresSql.ReadUnreserved`
    (`PostgresSql.selectTable_readUnreserved`); the premise is only that the command is one of `Selected`. -/
theorem Selected.readUnreserved {schema : Authz.Schema} {command : PostgresSql.Command}
    (h : Selected schema command) : PostgresSql.ReadUnreserved command.sql := by
  obtain ⟨table, h⟩ := h
  exact PostgresSql.selectTable_readUnreserved _ _ _ h

/-- `collect_agree` with the commands named by their texts alone: if two drivers are the same IO action on every
    command whose text is read by `PostgresSql.ReadUnreserved`, then `collect` over one and `collect` over the other
    are the same IO action. An equality of IO actions, not a record of calls; the reading is that of
    `PostgresSql.lean`, not PostgreSQL's. -/
theorem collect_readUnreserved (schema : Authz.Schema) (driver driver' : Driver)
    (h : ∀ command, PostgresSql.ReadUnreserved command.sql → driver.select command = driver'.select command) :
    collect schema driver = collect schema driver' :=
  collect_agree schema driver driver' (fun command hc => h command hc.readUnreserved)

/-! ## The SELECTs one run of `collect` depends on -/

/-- Two drivers answer one query alike: for the command `q.1` from the IO state `q.2`, the second returns the
    result (a Reader or an error) and the IO state the first returns. -/
def SameAnswer (driver driver' : Driver) (q : PostgresSql.Command × Void IO.RealWorld) : Prop :=
  driver'.select q.1 q.2 = driver.select q.1 q.2

/-- One run of the actual `collect` depends on its driver through finitely many SELECTs, each the core-generated
    whole-table SELECT of some table (`Selected`). For every driver and every IO state `w` there is a
    list of commands, each paired with an IO state and each of `Selected`, such that over every driver whose
    `select` returns, for each listed command from its listed state, what the given driver's returns, `collect` run
    from `w` ends alike — in the same Store or the same error, and in the same IO state (`IOTrace.Consults`). No
    premise about termination. Unlike `collect_agree`, the other driver need not agree on a command outside the list
    or from another state. A statement of dependence. Not stated: that each listed command was needed, the order
    of the list, that the listed commands are the SELECTs the trace predicates of this file name for the run
    (`collect_ok_iff` and `collect_error_iff` describe a run by those), and what PostgreSQL does with a SELECT. -/
theorem collect_consults (schema : Authz.Schema) (driver : Driver) (w : Void IO.RealWorld) :
    IOTrace.Consults SameAnswer (fun q : PostgresSql.Command × Void IO.RealWorld => Selected schema q.1)
      (fun d => collect schema d) driver w := by
  unfold collect
  by_cases hd : ((schema.tables.map Prod.fst).eraseDups == schema.tables.map Prod.fst) = true
  · simp only [hd, ↓reduceIte]
    refine IOTrace.Consults.bind (IOTrace.Consults.const _) (fun commands wm hc => ?_)
    obtain ⟨_, hcompiled⟩ := compiled_of_map schema _ _ w wm (mapM_success _ _ w wm commands hc)
    have hmem := selected_of_compiled schema _ _ hcompiled
    refine IOTrace.Consults.bind (IOTrace.Consults.mapM commands (fun entry w' he => ?_) wm)
      (fun _ _ _ => IOTrace.Consults.const _)
    rcases entry with ⟨table, command⟩
    exact IOTrace.Consults.bind
      ⟨[(command, w')], fun q hq => by rw [List.mem_singleton.mp hq]; exact hmem _ he,
        fun _ hs => hs (command, w') (List.mem_singleton.mpr rfl)⟩
      (fun _ _ _ => IOTrace.Consults.const _)
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    refine IOTrace.Consults.bind (IOTrace.Consults.const _) (fun _ _ hr => ?_)
    change EST.Out.error _ _ = EST.Out.ok _ _ at hr
    cases hr

/-- `collect_consults` with the listed commands named by their texts alone: each has a text read by
    `PostgresSql.ReadUnreserved` (`Selected.readUnreserved`). The reading is that of `PostgresSql.lean`, not
    PostgreSQL's. -/
theorem collect_consults_readUnreserved (schema : Authz.Schema) (driver : Driver) (w : Void IO.RealWorld) :
    IOTrace.Consults SameAnswer
      (fun q : PostgresSql.Command × Void IO.RealWorld => PostgresSql.ReadUnreserved q.1.sql)
      (fun d => collect schema d) driver w :=
  (collect_consults schema driver w).mono (fun _ h => h.readUnreserved)

/-! ## The texts of the SELECTs the records of `collect` hold

`Collected` and the `select`, `extract` and `restore` places of `CollectFailed.At` hold the SELECTs of a run over a
list tied to the generator: a list `commands` related to the table names by
`PostgresSql.selectTable schema table = .ok …`. The `compile` place holds such a list (`compiled`) for the tables
before the one whose SELECT was not generated, with no SELECT, and the `duplicate` place holds none. The theorem
below states that every command of such a list has a text read by `PostgresSql.ReadUnreserved`. That every
`driver.select` equation of `Collected` and of those three places is on a command of `Selected` is
`Collected.selected` and `CollectFailed.At.selected`, in the next section. (By a reading of the definitions, not
by those statements, the equations are those of `Selects` over the list or over a part `before` of it, and for
`select` and `extract` the one for the command at which the run stopped, with
`commands = before ++ (table, command) :: after`.) -/

/-- Every command of a list the records of `collect` hold as generated — related to a list of table names by
    `PostgresSql.selectTable schema table = .ok command`, the relation `Collected` and `CollectFailed.At` state — has
    a text read by `PostgresSql.ReadUnreserved`. The premise is only that relation. Not stated: PostgreSQL's reading
    of a text. -/
theorem compiled_readUnreserved {schema : Authz.Schema} {tables : List Db.Table}
    {commands : List (Db.Table × PostgresSql.Command)}
    (h : List.Forall₂ (fun table entry => entry.1 = table ∧
      PostgresSql.selectTable schema table = .ok entry.2) tables commands) :
    ∀ entry ∈ commands, PostgresSql.ReadUnreserved entry.2.sql :=
  fun entry he => (selected_of_compiled schema tables commands h entry he).readUnreserved

/-! ## The trace predicates over a relation in place of the driver

`Selects`, `Collected` and `CollectFailed.At` describe a run through equations of `driver.select`. Below, the same
three predicates are written over a relation between a command, an IO state and an outcome (`IOTrace.Answers`) in
place of the driver (`SelectsOver`, `CollectedOver`, `CollectFailedOver.At`); over the relation of the driver's own
equations (`IOTrace.Answers.of driver.select`) they are the predicates above. The theorems state that a trace over the
driver is a trace over that relation restricted to the commands of the list the trace is about (`Selects.listed`) or,
for the two predicates that quantify their list, to the commands of `Selected` (`Collected.selected`,
`CollectFailed.At.selected`), and conversely: every equation of `driver.select` the trace holds is on such a
command. -/

/-- `Selects` over a relation `S` in place of the driver: where `Selects` holds
    `driver.select command w = .ok reader wm`, this holds `S command w (.ok reader wm)`. -/
inductive SelectsOver (schema : Authz.Schema) (S : IOTrace.Answers PostgresSql.Command PostgresResult.Reader) :
    List (Db.Table × PostgresSql.Command) → List (Db.Table × PostgresSnapshot.Result) →
      Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : SelectsOver schema S [] [] w w
  | cons {table command commands result results reader w wm wn w'} :
      S command w (.ok reader wm) →
      PostgresResult.extract schema table reader wm = .ok result wn →
      SelectsOver schema S commands results wn w' →
      SelectsOver schema S ((table, command) :: commands) ((table, result) :: results) w w'

/-- `Collected` over a relation `S` in place of the driver: the same statement with `SelectsOver schema S` where
    `Collected` has `Selects schema driver`. -/
def CollectedOver (schema : Authz.Schema) (S : IOTrace.Answers PostgresSql.Command PostgresResult.Reader)
    (store : Db.Store) (w w' : Void IO.RealWorld) : Prop :=
  (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
    ∃ commands results,
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands ∧
      SelectsOver schema S commands results w w' ∧
      PostgresSnapshot.restore schema results = .ok store

/-- `CollectFailed.At` over a relation `S` in place of the driver: the same five places, with `SelectsOver schema S`
    where `CollectFailed.At` has `Selects schema driver`, and `S command wm r` where it has
    `driver.select command wm = r`. -/
def CollectFailedOver.At (schema : Authz.Schema) (S : IOTrace.Answers PostgresSql.Command PostgresResult.Reader)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : CollectStop → Prop
  | .duplicate => (schema.tables.map Prod.fst).eraseDups ≠ schema.tables.map Prod.fst ∧
      e = IO.userError "Invalid PostgreSQL snapshot acquisition" ∧ w' = w
  | .compile => (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
      ∃ before table after, ∃ compiled : List (Db.Table × PostgresSql.Command), ∃ err,
      schema.tables.map Prod.fst = before ++ table :: after ∧
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) before compiled ∧
      PostgresSql.selectTable schema table = .error err ∧
      e = IO.userError "Invalid PostgreSQL snapshot acquisition" ∧ w' = w
  | .select => (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
      ∃ commands before table command after results wm,
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands ∧
      commands = before ++ (table, command) :: after ∧
      SelectsOver schema S before results w wm ∧
      S command wm (.error e w')
  | .extract => (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
      ∃ commands before table command after results wm reader wr,
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands ∧
      commands = before ++ (table, command) :: after ∧
      SelectsOver schema S before results w wm ∧
      S command wm (.ok reader wr) ∧
      PostgresResult.extract schema table reader wr = .error e w'
  | .restore => (schema.tables.map Prod.fst).eraseDups = schema.tables.map Prod.fst ∧
      ∃ commands results err,
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands ∧
      SelectsOver schema S commands results w w' ∧
      PostgresSnapshot.restore schema results = .error err ∧
      e = IO.userError "Invalid PostgreSQL snapshot acquisition"

private theorem selects_over {schema : Authz.Schema} {driver : Driver}
    {commands : List (Db.Table × PostgresSql.Command)} {results : List (Db.Table × PostgresSnapshot.Result)}
    {w w' : Void IO.RealWorld} :
    Selects schema driver commands results w w' ↔
      SelectsOver schema (IOTrace.Answers.of driver.select) commands results w w' := by
  constructor
  · intro h
    induction h with
    | nil w => exact .nil w
    | cons hs he _ ih => exact .cons hs he ih
  · intro h
    induction h with
    | nil w => exact .nil w
    | cons hs he _ ih => exact .cons hs he ih

private theorem selectsOver_on {schema : Authz.Schema} {S : IOTrace.Answers PostgresSql.Command PostgresResult.Reader}
    {P : PostgresSql.Command → Prop} {commands : List (Db.Table × PostgresSql.Command)}
    {results : List (Db.Table × PostgresSnapshot.Result)} {w w' : Void IO.RealWorld}
    (hP : ∀ entry ∈ commands, P entry.2) :
    SelectsOver schema S commands results w w' ↔ SelectsOver schema (S.on P) commands results w w' := by
  constructor
  · intro h
    induction h with
    | nil w => exact .nil w
    | cons hs he _ ih =>
      exact .cons ⟨hP _ (List.mem_cons.mpr (.inl rfl)), hs⟩ he
        (ih (fun entry hm => hP entry (List.mem_cons.mpr (.inr hm))))
  · intro h
    induction h with
    | nil w => exact .nil w
    | cons hs he _ ih => exact .cons hs.2 he (ih (fun entry hm => hP entry (List.mem_cons.mpr (.inr hm))))

/-- A trace `Selects` over a driver is a trace over the relation of the driver's own equations restricted to any set
    of commands `P` that holds of every command of the list, and conversely. So
    `Selects schema driver commands results w w'` holds exactly when it holds with every
    `driver.select command w = r` it contains replaced by `P command ∧ driver.select command w = r`. The premise is
    only that `P` holds of the commands of the list. -/
theorem Selects.on {schema : Authz.Schema} {driver : Driver} {P : PostgresSql.Command → Prop}
    {commands : List (Db.Table × PostgresSql.Command)} {results : List (Db.Table × PostgresSnapshot.Result)}
    {w w' : Void IO.RealWorld} (hP : ∀ entry ∈ commands, P entry.2) :
    Selects schema driver commands results w w' ↔
      SelectsOver schema ((IOTrace.Answers.of driver.select).on P) commands results w w' :=
  selects_over.trans (selectsOver_on hP)

/-- Every equation of `driver.select` that a trace `Selects` holds is on a command of its list: `Selects` over the
    driver holds exactly when `SelectsOver` holds over the relation that relates a command, an IO state and an
    outcome exactly when the command is one of the list and `driver.select` returns that outcome for it from that state.
    No premise. Not stated: anything about the text of a command, and what PostgreSQL does with a SELECT. -/
theorem Selects.listed {schema : Authz.Schema} {driver : Driver}
    {commands : List (Db.Table × PostgresSql.Command)} {results : List (Db.Table × PostgresSnapshot.Result)}
    {w w' : Void IO.RealWorld} :
    Selects schema driver commands results w w' ↔
      SelectsOver schema
        ((IOTrace.Answers.of driver.select).on (fun command => ∃ table, (table, command) ∈ commands))
        commands results w w' :=
  Selects.on (fun entry hm => ⟨entry.1, hm⟩)

/-- Every equation of `driver.select` that `Collected` holds is on a core-generated whole-table SELECT (`Selected`):
    `Collected` over the driver holds exactly when `CollectedOver` holds over the relation that relates a command, an
    IO state and an outcome exactly when the command is of `Selected` and `driver.select` returns that outcome for it
    from that state. No premise. The commands of the list `Collected` quantifies are of `Selected` because the list
    is related to the table names by `PostgresSql.selectTable`; their texts are read by
    `PostgresSql.ReadUnreserved` (`Selected.readUnreserved`). Not stated: what PostgreSQL does with a SELECT. -/
theorem Collected.selected {schema : Authz.Schema} {driver : Driver} {store : Db.Store}
    {w w' : Void IO.RealWorld} :
    Collected schema driver store w w' ↔
      CollectedOver schema ((IOTrace.Answers.of driver.select).on (Selected schema)) store w w' := by
  unfold Collected CollectedOver
  constructor
  · rintro ⟨hd, commands, results, hc, hs, hr⟩
    exact ⟨hd, commands, results, hc, (Selects.on (selected_of_compiled schema _ _ hc)).mp hs, hr⟩
  · rintro ⟨hd, commands, results, hc, hs, hr⟩
    exact ⟨hd, commands, results, hc, (Selects.on (selected_of_compiled schema _ _ hc)).mpr hs, hr⟩

/-- The same for each named place of a failed `collect`: every equation of `driver.select` that `CollectFailed.At`
    holds — those of the SELECTs that succeeded (`Selects` over the whole list at the `restore` place, over a part
    `before` of it at the `select` and `extract` places), and at the `select` and `extract` places the one for the
    command at which the run stopped — is on a command of `Selected`. `CollectFailed.At` over the driver holds at
    a place exactly when `CollectFailedOver.At` holds at that place over the driver's equations restricted to the
    commands of `Selected`. No premise. The `duplicate` and `compile` places hold no such equation and are the same
    on both sides. -/
theorem CollectFailed.At.selected {schema : Authz.Schema} {driver : Driver} {w w' : Void IO.RealWorld}
    {e : IO.Error} {stop : CollectStop} :
    CollectFailed.At schema driver w e w' stop ↔
      CollectFailedOver.At schema ((IOTrace.Answers.of driver.select).on (Selected schema)) w e w' stop := by
  have part : ∀ {commands before : List (Db.Table × PostgresSql.Command)} {table command after},
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable schema table = .ok entry.2) (schema.tables.map Prod.fst) commands →
      commands = before ++ (table, command) :: after →
      (∀ entry ∈ before, Selected schema entry.2) ∧ Selected schema command := by
    intro commands before table command after hc hxs
    have hmem := selected_of_compiled schema _ _ hc
    subst hxs
    exact ⟨fun entry hm => hmem entry (List.mem_append.mpr (.inl hm)),
      hmem (table, command) (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl rfl))))⟩
  cases stop <;> simp only [CollectFailed.At, CollectFailedOver.At]
  · constructor
    · rintro ⟨hd, commands, before, table, command, after, results, wm, hc, hxs, hs, hf⟩
      obtain ⟨hb, hcmd⟩ := part hc hxs
      exact ⟨hd, commands, before, table, command, after, results, wm, hc, hxs, (Selects.on hb).mp hs, hcmd, hf⟩
    · rintro ⟨hd, commands, before, table, command, after, results, wm, hc, hxs, hs, hf⟩
      obtain ⟨hb, -⟩ := part hc hxs
      exact ⟨hd, commands, before, table, command, after, results, wm, hc, hxs, (Selects.on hb).mpr hs, hf.2⟩
  · constructor
    · rintro ⟨hd, commands, before, table, command, after, results, wm, reader, wr, hc, hxs, hs, hr, hf⟩
      obtain ⟨hb, hcmd⟩ := part hc hxs
      exact ⟨hd, commands, before, table, command, after, results, wm, reader, wr, hc, hxs, (Selects.on hb).mp hs,
        ⟨hcmd, hr⟩, hf⟩
    · rintro ⟨hd, commands, before, table, command, after, results, wm, reader, wr, hc, hxs, hs, hr, hf⟩
      obtain ⟨hb, -⟩ := part hc hxs
      exact ⟨hd, commands, before, table, command, after, results, wm, reader, wr, hc, hxs, (Selects.on hb).mpr hs,
        hr.2, hf⟩
  · constructor
    · rintro ⟨hd, commands, results, err, hc, hs, hr, he⟩
      exact ⟨hd, commands, results, err, hc, (Selects.on (selected_of_compiled schema _ _ hc)).mp hs, hr, he⟩
    · rintro ⟨hd, commands, results, err, hc, hs, hr, he⟩
      exact ⟨hd, commands, results, err, hc, (Selects.on (selected_of_compiled schema _ _ hc)).mpr hs, hr, he⟩

/-! ## `withSnapshot`, with the command equations of its transaction on the three texts

`withSnapshot_ok_iff` and `withSnapshot_error_iff` hold one equation of `Postgres.transaction` over the production
driver. The two theorems below put `Postgres.transaction_ok_iff_listed` and `Postgres.transaction_error_iff_listed` in
its place (`withSnapshot` is `Postgres.withTransaction` with the body collect followed by the continuation). They say
nothing about the SELECTs of `collect` (above) or about the continuation. `withSnapshot_success`, the one-way
statement that spells out the command equations with literal texts, is not written a second time. -/

/-- The actual `withSnapshot` terminates normally with a value exactly when the new connection opened and
    `Postgres.CommittedOver` holds, for the body collect followed by the continuation, over the production driver's
    status reader and its own command equations restricted to the three texts of `Postgres.controlTexts`
    (`Postgres.withTransaction_ok_iff_listed`). No premise. -/
theorem withSnapshot_ok_iff_listed (conninfo : String) (schema : Authz.Schema)
    (body : LeanPq.Handle → Db.Store → IO α)
    (w w' : Void IO.RealWorld) (value : α) :
    withSnapshot conninfo schema body w = .ok value w' ↔
      ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
        Postgres.CommittedOver (Postgres.driver conn).status
          ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
          (collect schema (driver conn) >>= body conn) wc value w' :=
  Postgres.withTransaction_ok_iff_listed conninfo _ w w' value

/-- The same for a `withSnapshot` that ended with an error (`Postgres.withTransaction_error_iff_listed`). No
    premise. -/
theorem withSnapshot_error_iff_listed (conninfo : String) (schema : Authz.Schema)
    (body : LeanPq.Handle → Db.Store → IO α)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    withSnapshot conninfo schema body w = .error e w' ↔
      (Postgres.connect conninfo w = .error e w' ∨
       ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
         Postgres.TransactionErrorOver (Postgres.driver conn).status
           ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
           (collect schema (driver conn) >>= body conn) wc e w') :=
  Postgres.withTransaction_error_iff_listed conninfo _ w w' e

end Nyxis.Internal.PostgresLoad
