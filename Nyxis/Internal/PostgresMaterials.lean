import Nyxis.Internal.PostgresResult
import Nyxis.Internal.PostgresShape

/-! Point lookups of decision materials. The connection layer for limiting decision materials (`Nyxis.Materials`).
What normal termination of the actual `load` and of each of its steps implies (the order of its fetches and the records
they build) is proved below (`load_success`; that `load` terminates normally is not stated), with where a failed
fetch stopped (`load_error`), the converses (`load_ok_iff`, `load_error_iff`) and that `load` needs its boundary only on
core-generated SELECTs (`load_agree`, `load_confined`); agreement with the external DB remains in Assumption 1.
Where the fetch of one table, the membership fetch of one entity and the point lookup stopped when they ended with an
error is proved in the section "Where a failed fetch step stopped" (`loadTable_error`,
`loadMemberships_error`, `lookup_error`), and so is where the folds over them stopped (`lookupFold_error`,
`loadUnique_error`, `loadReferences_error`; for splits that hold the failure of the actual step, the stopping element
is one only: `LookupTrace.stop_unique`, `ReferenceTrace.stop_unique`, `FilterTrace.stop_unique`) and the closure loops and the deletion-plan fold (`closeOp_error`,
`closeList_error`, `deletePlanFold_error`; for forms that hold the failure of the actual fold or closure, the failed
round and the entry are one only: `ClosureRounds.stop_unique`, `DeletePlanTrace.stop_unique`) and the cascade
fetches (`loadCascade_error`; for forms that hold the failure of the actual fetch or loop, the declaration, the
frontier entry and the failed step are one only: `CascadeReferencesTrace.stop_unique`,
`CascadeFrontierTrace.stop_unique`, `CascadeSteps.stop_unique`), and where `loadIntegrity`
and `load` themselves stopped (`loadIntegrity_error`, `load_error`; for forms that hold every stage as an equation
of the actual function, the stage is one only: `IntegrityFailed.At.unique`, `LoadFailed.At.unique`); that `load` is
the same IO action over a boundary that
refuses every command other than a core-generated SELECT is `load_confined` (an equality of IO actions, not a trace
of the commands handed to the boundary).
Also proved below: what the closure loops establish when they stop with nothing unanswered, and that no fetch discards an
answer (`Grows`), so the record `load` returns passes `Authz.coversFilters` for lists and external effects.
The closure loops close within their `level + 1` rounds while every SELECT reads one snapshot (`closeOp_covers_of_snapshot`,
`closeList_covers_of_snapshot`; premises: `ReadsSnapshot` with the starting IO state in its world predicate, a starting
record consistent with the snapshot, membership rows declared only for tables, and, for `closeOp`, a record that
knows whether the target row exists, and for `closeList`, candidate keys that include the key of every matching row of
the returned record).
Composed over `load` under those premises and, for an external effect, that the type environment declares the target's
type: a list and an external effect pass `Authz.coversStep` (`load_list_covers`,
`load_external_covers_of_snapshot`). Without the snapshot premise, `load_external_covers` states the same and
`load_coversOp` states `Authz.coversOp` for an operation that is not a delete or a list and whose target type is
declared, each unless the operation closure of that call used all of its rounds (`Exhausted`, from the record and
the IO state that call's `loadIntegrity` returned to those `load` returned).
For a read, insert or update (under `ReadsSnapshot`), the returned record also passes `Authz.coversFilters` and the
constraint half of `Authz.coversStep` (`load_integrity_covers`, `load_write_covers`).
For a delete (under `ReadsSnapshot`), the returned record passes `Authz.coversFilters` unless the snapshot holds a chain of
`Authz.cascadeFuel` cascade references below the deleted row (`load_delete_coversFilters`).
A schema value that passes `Authz.cascadeBounded` has no such chain (`not_cascadeChain_of_bounded`), so for it the returned
record of a delete passes `Authz.coversFilters` (`load_delete_coversFilters_of_bounded`).
For such a schema value the returned record of a delete also passes `Authz.coversOp` for the delete and for the delete of
every row of its deletion plan (`load_delete_coversOp`), and — because
removing a row keeps a closure (`Authz.closedAt_remove`) — the whole `Authz.coversStep` of the delete, the checks after
the removals included (`load_delete_coversStep`, `load_delete_covers`).
The premises about the schema value in those theorems (membership rows declared only for tables, the type environment
declaring the tables that effects and references name, `Authz.cascadeBounded`) follow from a successful
`PostgresShape.validateSchema`, so for every declared effect the record of a normally terminating `load` passes both
run-time checks under `ReadsSnapshot` alone (with the starting IO state in its world predicate;
`load_covers_of_validated`).

Fetches from the DB, by primary-key point lookups (the read SELECT of `PostgresSql.operation`), only the entities needed
for the decision of one action call, and assembles the partial fetch `Nyxis.Materials.Known` (the fetched rows, and the
entities that were looked up but absent). For a list effect, it fetches the rows of the target table that match the
handler's query filters (`PostgresSql.selectFiltered`; the filtering is a WHERE clause on the DB side). In both cases
the only SQL is core-generated, and request-derived values (primary keys and filter constants) are kept separate as
parameters.

The scope of fetching is determined by the same rule as the authorization layer: starting from the entities that appear
in the request (principal, action, resource, context), the entities reachable within the number of steps given by the
level of the approved policies (`Nyxis.Materials.levelOf`) (the set traversed by cedar-lean's slicing,
`Entities.sliceAtLevel.sliceAtLevel`) are looked up repeatedly, following the attributes of the fetched rows
(`closeOp`). A type the type environment does not declare (in an elaborated schema, actions) is answered without a
lookup (`Known.knows`); a declared type that is not a table (for example the reserved types `Anonymous` and
`Service`) has no rows, so it is
recorded as "absent". For an entity of a type that declares membership rows, in addition to whether its row exists, all of its
membership rows (rows whose member-side column is that entity) are fetched with a SELECT with a WHERE clause and
recorded in `Known.fetched` (because the ancestors of a row's entity are determined by its membership rows).

Whether the `Known` assembled here covers the decision materials is checked by the caller (`PostgresRun.runStaged`) with
the executable checks `Nyxis.Authz.coversStep` and `Nyxis.Authz.coversFilters` before deciding (if either fails, the
whole request is closed). The second check confirms that every filter the decision looks at (the target table of a
list, rows with the same values as a uniqueness tuple, rows referencing the rows removed by a delete) is in the record
`Known.fetched` written by `loadTable`, so a fetch that missed one of them cannot reach a decision; no property of the
fetching code in this file is assumed for that. That the fetch
is consistent with the DB's current rows (`Known.Consistent`; for a recorded filter, all rows of the table that match
it) corresponds to the trust that the results of the point lookups (for a filter, the SELECT with a WHERE clause) are
the DB's current rows (`ASSUMPTIONS.md` Assumption 1). `load_consistent` reduces that trust to the individual SELECTs:
if each successful core-generated SELECT issued while its world predicate holds decodes to the rows of one snapshot
(`ReadsSnapshot`, a premise about the external DB and the core's decoding of its answers) and the starting IO state is
in that predicate, the record assembled by the actual `load` is consistent with that snapshot. `ReadsSnapshot` is stated on
the rows this code makes of an answer; it follows from a premise of the same form stated on the cells the Reader
returned (`ReadsCells`, `ReadsCells.readsSnapshot`; it asks somewhat more, see its docstring), which still holds what
the decoder returns for a cell's text. This
unfiltered `Known` must never be exposed to handlers.
-/
namespace Nyxis.Internal.PostgresMaterials
open Nyxis Nyxis.Db Nyxis.Authz Cedar.Spec
open Nyxis.Materials (Known)

private def invalid : IO α := throw (IO.userError "Invalid PostgreSQL materials acquisition")

/-- The boundary that issues point-lookup SELECTs. Only core-generated commands reach it. -/
abbrev Select := PostgresSql.Command → IO PostgresResult.Reader

/-- Whether this is a table of the approved sources (an entity type that has rows). -/
def isTable (schema : Authz.Schema) (ty : EntityType) : Bool :=
  schema.tables.any (·.1 == ty)

/-- The partial fetch that has fetched nothing. -/
def Known.empty : Known := ⟨Cedar.Data.Map.empty, [], []⟩

/-- Fetches and adds the table's current rows that match the filters, and records that everything for those filters has
    been fetched (the target table of a list, the rows seen by constraint decisions, membership rows; all rows if there
    are no filters). Does nothing if already recorded. If it overlaps rows already fetched, the newly fetched rows take
    precedence; under one snapshot (`ReadsSnapshot`) they are the same rows (`loadTable_consistent`). -/
def loadTable (schema : Authz.Schema) (select : Select) (k : Known) (table : Table) (filters : List Filter) :
    IO Known := do
  if k.fetched.contains (table, filters) then return k
  let .ok command := PostgresSql.selectFiltered schema table filters | invalid
  let result ← PostgresResult.extract schema table (← select command)
  let .ok rows := PostgresSnapshot.tableRows schema table result | invalid
  return { k with rows := Cedar.Data.Map.make (rows ++ k.rows.toList), fetched := (table, filters) :: k.fetched }

/-- A successful table fetch either reuses the recorded filter unchanged, or comes from the
    core-generated SELECT, its reader extraction and decoded rows in consecutive IO states.
    The reader's agreement with the external database is not asserted here. -/
theorem loadTable_success (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadTable schema select k table filters w = .ok out w') :
    (k.fetched.contains (table, filters) = true ∧ out = k ∧ w' = w) ∨
    (k.fetched.contains (table, filters) = false ∧
      ∃ command reader wm result rows,
        PostgresSql.selectFiltered schema table filters = .ok command ∧
        select command w = .ok reader wm ∧
        PostgresResult.extract schema table reader wm = .ok result w' ∧
        PostgresSnapshot.tableRows schema table result = .ok rows ∧
        out = { k with rows := Cedar.Data.Map.make (rows ++ k.rows.toList), fetched := (table, filters) :: k.fetched }) := by
  unfold loadTable at h
  split at h
  · rename_i hc
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl ⟨hc, rfl, rfl⟩
  · rename_i hc
    have hc' : k.fetched.contains (table, filters) = false := Bool.eq_false_iff.mpr hc
    cases hg : PostgresSql.selectFiltered schema table filters with
    | error e =>
      simp only [hg] at h
      cases h
    | ok command =>
      simp only [hg] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i reader wm hs
        change EST.bind _ _ wm = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i result wn he
          cases hr : PostgresSnapshot.tableRows schema table result with
          | error e =>
            simp only [hr] at h
            cases h
          | ok rows =>
            simp only [hr] at h
            change EST.Out.ok _ wn = EST.Out.ok out w' at h
            cases h
            exact .inr ⟨hc', command, reader, wm, result, rows, rfl, hs, he, hr, rfl⟩
        · cases h
      · cases h

/-- A successful table fetch uses the first decoded row for a key, falling back to
    the input store when that key is absent from the decoded rows. No uniqueness or
    external-database agreement premise is needed for this lookup equation. -/
theorem loadTable_lookup (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadTable schema select k table filters w = .ok out w') :
    out = k ∨ ∃ command reader wm result rows,
      PostgresSql.selectFiltered schema table filters = .ok command ∧
      select command w = .ok reader wm ∧
      PostgresResult.extract schema table reader wm = .ok result w' ∧
      PostgresSnapshot.tableRows schema table result = .ok rows ∧
      ∀ uid, Cedar.Data.Map.find? out.rows uid =
        match rows.find? (fun entry => entry.1 == uid) with
        | some entry => some entry.2
        | none => Cedar.Data.Map.find? k.rows uid := by
  rcases loadTable_success schema select k table filters w w' out h with
    ⟨_, ho, _⟩ | ⟨_, command, reader, wm, result, rows, hg, hs, he, hr, ho⟩
  · exact .inl ho
  · refine .inr ⟨command, reader, wm, result, rows, hg, hs, he, hr, ?_⟩
    intro uid
    rw [ho]
    rw [Cedar.Data.Map.make_find?_eq_list_find?, List.find?_append]
    cases hf : rows.find? (fun entry => entry.1 == uid) with
    | none => exact (Nyxis.Materials.map_find?_eq_list_find? k.rows uid).symm
    | some entry => rfl

/-- Every row returned by a table fetch is either already searchable in the input
    or occurs in a decoded result of this fetch's generated SELECT. This is local
    provenance; it does not assert that the input or reader agrees with the DB. -/
theorem loadTable_row_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadTable schema select k table filters w = .ok out w')
    (uid : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows uid = some row) :
    Cedar.Data.Map.find? k.rows uid = some row ∨ ∃ command reader wm result rows,
      PostgresSql.selectFiltered schema table filters = .ok command ∧
      select command w = .ok reader wm ∧
      PostgresResult.extract schema table reader wm = .ok result w' ∧
      PostgresSnapshot.tableRows schema table result = .ok rows ∧
      (uid, row) ∈ rows := by
  rcases loadTable_lookup schema select k table filters w w' out h with ho |
    ⟨command, reader, wm, result, rows, hg, hs, he, hr, hl⟩
  · exact .inl (ho ▸ hf)
  · rw [hl uid] at hf
    cases hx : rows.find? (fun entry => entry.1 == uid) with
    | none => exact .inl (by simpa [hx] using hf)
    | some entry =>
      have hrow : entry.2 = row := by simpa [hx] using hf
      have huid : entry.1 = uid := by simpa using List.find?_some hx
      refine .inr ⟨command, reader, wm, result, rows, hg, hs, he, hr, ?_⟩
      have hm := List.mem_of_find?_eq_some hx
      simpa [← huid, ← hrow] using hm

/-- Fetches, with a SELECT with a WHERE clause, all membership rows of the entity `uid` (for each declaration of the
    type, the rows whose member-side column is `uid`). Does nothing for a type with no declaration. -/
def loadMemberships (schema : Authz.Schema) (select : Select) (k : Known) (uid : EntityUID) : IO Known :=
  ((schema.memberships.lookup uid.ty).getD []).foldlM (fun k m => loadTable schema select k m.table (m.filterOf uid)) k

/-- A membership fetch trace follows the declarations in order. Each step either reuses a
    recorded filter or constructs the next record from its generated SELECT and decoded rows.
    This records IO results, not agreement with the external database or cached provenance. -/
inductive MembershipTrace (schema : Authz.Schema) (select : Select) (uid : EntityUID) :
    List Nyxis.Materials.Membership → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : MembershipTrace schema select uid [] k w k w
  | cached {m ms k w out w'} :
      k.fetched.contains (m.table, m.filterOf uid) = true →
      MembershipTrace schema select uid ms k w out w' →
      MembershipTrace schema select uid (m :: ms) k w out w'
  | fetched {m ms k w command reader wr result wm rows out w'} :
      k.fetched.contains (m.table, m.filterOf uid) = false →
      PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command →
      select command w = .ok reader wr →
      PostgresResult.extract schema m.table reader wr = .ok result wm →
      PostgresSnapshot.tableRows schema m.table result = .ok rows →
      MembershipTrace schema select uid ms
        { k with rows := Cedar.Data.Map.make (rows ++ k.rows.toList), fetched := (m.table, m.filterOf uid) :: k.fetched } wm out w' →
      MembershipTrace schema select uid (m :: ms) k w out w'

/-- The actual membership fold yields a trace of core-generated filtered fetches. -/
theorem membershipFold_success (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (ms : List Nyxis.Materials.Membership) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : ms.foldlM (fun k m => loadTable schema select k m.table (m.filterOf uid)) k w = .ok out w') :
    MembershipTrace schema select uid ms k w out w' := by
  induction ms generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .nil _ _
  | cons m ms ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      have tail := ih mid wm h
      rcases loadTable_success schema select k m.table (m.filterOf uid) w wm mid hs with
        ⟨hc, rfl, rfl⟩ | ⟨hc, command, reader, wr, result, rows, hg, hselect, he, hr, rfl⟩
      · exact .cached hc tail
      · exact .fetched hc hg hselect he hr tail
    · cases h

/-- Normal termination of membership acquisition follows exactly the schema's declarations. -/
theorem loadMemberships_success (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadMemberships schema select k uid w = .ok out w') :
    MembershipTrace schema select uid ((schema.memberships.lookup uid.ty).getD []) k w out w' :=
  membershipFold_success schema select uid _ k w w' out h

/-- A searchable row after a membership fold either comes from the input store or
    from a decoded SELECT for one of the supplied declarations. The IO states of that
    SELECT are existential witnesses, not linked to the fold's starting or final state;
    this does not assert external database agreement. -/
theorem membershipFold_row_origin (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (ms : List Nyxis.Materials.Membership) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : ms.foldlM (fun k m => loadTable schema select k m.table (m.filterOf uid)) k w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ m ∈ ms, ∃ command reader ws wr we result rows,
        PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
        select command ws = .ok reader wr ∧
        PostgresResult.extract schema m.table reader wr = .ok result we ∧
        PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
        (key, row) ∈ rows := by
  induction ms generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | cons m ms ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      rcases ih mid wm h with hm |
        ⟨m', hmem, command, reader, ws, wr, we, result, rows, hg, hselect, he, hr, hrow⟩
      · rcases loadTable_row_origin schema select k m.table (m.filterOf uid) w wm mid hs key row hm with
          hk | ⟨command, reader, wr, result, rows, hg, hselect, he, hr, hrow⟩
        · exact .inl hk
        · exact .inr ⟨m, List.mem_cons_self, command, reader, w, wr, wm, result, rows,
            hg, hselect, he, hr, hrow⟩
      · exact .inr ⟨m', List.mem_cons_of_mem m hmem, command, reader, ws, wr, we,
          result, rows, hg, hselect, he, hr, hrow⟩
    · cases h

/-- Membership acquisition introduces no searchable row other than a decoded row
    from a declaration for the requested entity's type. Existing input rows remain
    an alternative source; their provenance is not assumed or established here. -/
theorem loadMemberships_row_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadMemberships schema select k uid w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ m ∈ ((schema.memberships.lookup uid.ty).getD []), ∃ command reader ws wr we result rows,
        PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
        select command ws = .ok reader wr ∧
        PostgresResult.extract schema m.table reader wr = .ok result we ∧
        PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
        (key, row) ∈ rows :=
  membershipFold_row_origin schema select uid _ k w w' out h key row hf

/-- Determines by point lookup whether one entity's row exists, and fetches its membership rows. Does nothing if already
    known. A type that is not a table has no rows, so it is recorded as "absent". The primary-key SELECT accepts only 0
    rows if absent, or exactly 1 row with the requested primary key if present. -/
def lookup (schema : Authz.Schema) (select : Select) (k : Known) (uid : EntityUID) : IO Known := do
  if k.knows schema.types schema.memberships uid then return k
  if !isTable schema uid.ty then return { k with absent := uid :: k.absent }
  let k ← if k.decided uid then pure k else do
    let .ok command := PostgresSql.operation schema (.read uid.ty uid.eid) | invalid
    let result ← PostgresResult.extract schema uid.ty (← select command)
    let .ok rows := PostgresSnapshot.tableRows schema uid.ty result | invalid
    match rows with
    | [] => pure { k with absent := uid :: k.absent }
    | [(u, row)] =>
      unless u == uid do invalid
      pure { k with rows := k.rows.put uid.ty uid.eid row }
    | _ => invalid
  loadMemberships schema select k uid

/-- Normal termination exposes the checked point-read result and the subsequent membership
    acquisition. Cached records and the external database's state are not justified here. -/
theorem lookup_success (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : lookup schema select k uid w = .ok out w') :
    (k.knows schema.types schema.memberships uid = true ∧ out = k ∧ w' = w) ∨
    (k.knows schema.types schema.memberships uid = false ∧
      ((isTable schema uid.ty = false ∧ out = { k with absent := uid :: k.absent } ∧ w' = w) ∨
       (isTable schema uid.ty = true ∧ ∃ mid wm,
         loadMemberships schema select mid uid wm = .ok out w' ∧
         ((k.decided uid = true ∧ mid = k ∧ wm = w) ∨
          (k.decided uid = false ∧ ∃ command reader wn result rows,
            PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
            select command w = .ok reader wn ∧
            PostgresResult.extract schema uid.ty reader wn = .ok result wm ∧
            PostgresSnapshot.tableRows schema uid.ty result = .ok rows ∧
            ((rows = [] ∧ mid = { k with absent := uid :: k.absent }) ∨
             (∃ row, rows = [(uid, row)] ∧ mid = { k with rows := k.rows.put uid.ty uid.eid row }))))))) := by
  unfold lookup at h
  split at h
  · rename_i hk
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl ⟨hk, rfl, rfl⟩
  · rename_i hk
    apply Or.inr
    refine ⟨Bool.eq_false_iff.mpr hk, ?_⟩
    split at h
    · rename_i ht
      change EST.Out.ok _ w = EST.Out.ok out w' at h
      cases h
      exact .inl ⟨by simpa using ht, rfl, rfl⟩
    · rename_i ht
      apply Or.inr
      refine ⟨by simpa using ht, ?_⟩
      split at h
      · rename_i hd
        change loadMemberships schema select k uid w = .ok out w' at h
        exact ⟨k, w, h, .inl ⟨hd, rfl, rfl⟩⟩
      · rename_i hd
        have hd' : k.decided uid = false := Bool.eq_false_iff.mpr hd
        cases hg : PostgresSql.operation schema (.read uid.ty uid.eid) with
        | error e =>
          simp only [hg] at h
          cases h
        | ok command =>
          simp only [hg] at h
          change EST.bind _ _ w = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i reader wn hs
            change EST.bind _ _ wn = .ok out w' at h
            unfold EST.bind at h
            split at h
            · rename_i result wm he
              cases hr : PostgresSnapshot.tableRows schema uid.ty result with
              | error e =>
                simp only [hr] at h
                cases h
              | ok rows =>
                simp only [hr] at h
                cases rows with
                | nil =>
                  exact ⟨_, wm, h, .inr ⟨hd', command, reader, wn, result, [],
                    rfl, hs, he, hr, .inl ⟨rfl, rfl⟩⟩⟩
                | cons pair rest =>
                  rcases pair with ⟨u, row⟩
                  cases rest with
                  | cons next tail => cases h
                  | nil =>
                    dsimp only at h
                    split at h
                    · rename_i hu
                      have hu' : u = uid := by simpa using hu
                      subst u
                      exact ⟨_, wm, h, .inr ⟨hd', command, reader, wn, result, [(uid, row)],
                        rfl, hs, he, hr, .inr ⟨row, rfl, rfl⟩⟩⟩
                    · cases h
            · cases h
          · cases h

/-- A searchable row after an actual point lookup comes from the input, the checked
    singleton point-read result, or a decoded membership fetch for the requested type.
    Successful execution and the output lookup are the only premises; external DB
    agreement, cached provenance and latest-fetch ordering are not asserted. -/
theorem lookup_row_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : lookup schema select k uid w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      (key = uid ∧ ∃ command reader wr we result,
        PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
        select command w = .ok reader wr ∧
        PostgresResult.extract schema uid.ty reader wr = .ok result we ∧
        PostgresSnapshot.tableRows schema uid.ty result = .ok [(uid, row)]) ∨
      (∃ m ∈ ((schema.memberships.lookup uid.ty).getD []), ∃ command reader ws wr we result rows,
        PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
        select command ws = .ok reader wr ∧
        PostgresResult.extract schema m.table reader wr = .ok result we ∧
        PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
        (key, row) ∈ rows) := by
  rcases lookup_success schema select k uid w w' out h with
    ⟨_, ho, _⟩ | ⟨_, nonTable | table⟩
  · exact .inl (ho ▸ hf)
  · rcases nonTable with ⟨_, ho, _⟩
    exact .inl (by simpa [ho] using hf)
  · rcases table with ⟨_, mid, wm, hm, hp⟩
    rcases loadMemberships_row_origin schema select mid uid wm w' out hm key row hf with hmid | hmemb
    · rcases hp with ⟨_, ho, _⟩ | ⟨_, command, reader, wr, result, rows, hg, hs, he, hr, hz | hon⟩
      · exact .inl (ho ▸ hmid)
      · rcases hz with ⟨_, ho⟩
        exact .inl (by simpa [ho] using hmid)
      · rcases hon with ⟨pointRow, hrows, ho⟩
        rw [ho] at hmid
        change Cedar.Data.Map.find? (k.rows.put uid.ty uid.eid pointRow) key = some row at hmid
        rw [Nyxis.Materials.find?_put] at hmid
        split at hmid
        · rename_i hkey
          have hkey' : key = uid := hkey
          have hrow : pointRow = row := Option.some.inj hmid
          exact .inr (.inl ⟨hkey', command, reader, wr, wm, result, hg, hs, he,
            by simpa [hrows, hrow] using hr⟩)
        · exact .inl hmid
    · exact .inr (.inr hmemb)

/-- A point-lookup step records the checked row construction and the complete membership
    trace. It does not assume successful execution of `lookup` or `loadMemberships`. -/
def LookupStep (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w : Void IO.RealWorld) (out : Known) (w' : Void IO.RealWorld) : Prop :=
  (k.knows schema.types schema.memberships uid = true ∧ out = k ∧ w' = w) ∨
  (k.knows schema.types schema.memberships uid = false ∧
    ((isTable schema uid.ty = false ∧ out = { k with absent := uid :: k.absent } ∧ w' = w) ∨
     (isTable schema uid.ty = true ∧ ∃ mid wm,
       MembershipTrace schema select uid ((schema.memberships.lookup uid.ty).getD []) mid wm out w' ∧
       ((k.decided uid = true ∧ mid = k ∧ wm = w) ∨
        (k.decided uid = false ∧ ∃ command reader wn result rows,
          PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
          select command w = .ok reader wn ∧
          PostgresResult.extract schema uid.ty reader wn = .ok result wm ∧
          PostgresSnapshot.tableRows schema uid.ty result = .ok rows ∧
          ((rows = [] ∧ mid = { k with absent := uid :: k.absent }) ∨
           (∃ row, rows = [(uid, row)] ∧ mid = { k with rows := k.rows.put uid.ty uid.eid row })))))))

/-- Compose the actual lookup branches with the membership-fold correspondence. -/
theorem lookup_step (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : lookup schema select k uid w = .ok out w') :
    LookupStep schema select k uid w out w' := by
  rcases lookup_success schema select k uid w w' out h with cached | ⟨hk, nonTable | table⟩
  · exact .inl cached
  · exact .inr ⟨hk, .inl nonTable⟩
  · rcases table with ⟨ht, mid, wm, hm, hp⟩
    exact .inr ⟨hk, .inr ⟨ht, mid, wm,
      loadMemberships_success schema select mid uid wm w' out hm, hp⟩⟩

/-- The entities reachable from the request within `level` steps that are not answered yet (the set seen by the closure
    check of `coversOp`: whether the row exists, and membership rows). -/
def missing (schema : Authz.Schema) (k : Known) (principal : Principal) (generated : Generated)
    (action : EntityUID) (op : Operation) (level : Nat) : List EntityUID :=
  let es := judgementEntities schema principal k.rows op
  let req := judgementRequest schema principal generated action op
  (Entities.sliceAtLevel.sliceAtLevel es req.sliceEUIDs level).toList.filter fun u =>
    !k.knows schema.types schema.memberships u

/-- Repeatedly looks up the reachable entities, once per step. The entities pointed to by the attributes of the rows
    fetched in one round are targets of the next round when they are within `level` steps and not answered yet
    (`missing` is recomputed from the record at the start of each round). `fuel` is the bound on repetitions (under one
    snapshot, with
    membership rows declared only for tables, from a consistent record that knows whether the target row exists, it
    closes within level + 1 rounds, `closeOp_covers_of_snapshot`; whether it closed is checked by the caller with
    `coversOp`). -/
def closeOp (schema : Authz.Schema) (select : Select) (principal : Principal) (generated : Generated)
    (action : EntityUID) (op : Operation) (level : Nat) : Nat → Known → IO Known
  | 0, k => return k
  | fuel + 1, k => do
    match missing schema k principal generated action op level with
    | [] => return k
    | uids =>
      let k ← uids.foldlM (lookup schema select) k
      closeOp schema select principal generated action op level fuel k

/-- For a list: the entities reachable within `level` steps from the read of any of the candidate rows `keys` of table
    `table` that are not answered yet (collected over the candidates through a `Set`). The whole of the
    decision materials of a read does not depend on the row read, so it is assembled once per round and shared by all
    candidates. -/
def missingList (schema : Authz.Schema) (k : Known) (principal : Principal) (generated : Generated)
    (action : EntityUID) (table : Table) (keys : List Key) (level : Nat) : List EntityUID :=
  let es := Nyxis.Materials.entities schema.types schema.parents schema.memberships k.rows
  let reached := keys.flatMap fun key =>
    let req := judgementRequest schema principal generated action (.read table key)
    (Entities.sliceAtLevel.sliceAtLevel es req.sliceEUIDs level).toList
  (Cedar.Data.Set.make reached).toList.filter fun u => !k.knows schema.types schema.memberships u

/-- `closeOp` for the reads of all candidate rows of a list together: per round, looks up the entities not answered yet
    for any candidate (`missingList`). `fuel` is the bound on repetitions (under one snapshot, with membership rows
    declared only for tables, from a consistent record and with candidate keys that contain every matching row of the
    returned record, it closes within level + 1 rounds, `closeList_covers_of_snapshot`; whether it closed is checked
    by the caller with `coversStep`). -/
def closeList (schema : Authz.Schema) (select : Select) (principal : Principal) (generated : Generated)
    (action : EntityUID) (table : Table) (keys : List Key) (level : Nat) : Nat → Known → IO Known
  | 0, k => return k
  | fuel + 1, k => do
    match missingList schema k principal generated action table keys level with
    | [] => return k
    | uids =>
      let k ← uids.foldlM (lookup schema select) k
      closeList schema select principal generated action table keys level fuel k

/-- Point lookups in execution order, with each step expanded to its concrete
    checked-row construction and membership trace. -/
inductive LookupTrace (schema : Authz.Schema) (select : Select) :
    List EntityUID → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : LookupTrace schema select [] k w k w
  | cons {uid uids k w mid wm out w'} :
      LookupStep schema select k uid w mid wm →
      LookupTrace schema select uids mid wm out w' →
      LookupTrace schema select (uid :: uids) k w out w'

/-- Successful execution of the point-lookup fold derives its ordered trace. -/
theorem lookupFold_success (schema : Authz.Schema) (select : Select)
    (uids : List EntityUID) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : uids.foldlM (lookup schema select) k w = .ok out w') :
    LookupTrace schema select uids k w out w' := by
  induction uids generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .nil _ _
  | cons uid uids ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      exact .cons (lookup_step schema select k uid w wm mid hs) (ih mid wm h)
    · cases h

/-- A searchable row after the actual lookup fold comes from the input or a decoded
    point/membership fetch for one of its UIDs. Fetch states are existential witnesses;
    this does not identify trace positions or establish latest-fetch ordering. -/
theorem lookupFold_row_origin (schema : Authz.Schema) (select : Select)
    (uids : List EntityUID) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : uids.foldlM (lookup schema select) k w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ uid ∈ uids,
        (key = uid ∧ ∃ command reader ws wr we result,
          PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema uid.ty reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema uid.ty result = .ok [(uid, row)]) ∨
        (∃ m ∈ ((schema.memberships.lookup uid.ty).getD []), ∃ command reader ws wr we result rows,
          PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema m.table reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
          (key, row) ∈ rows) := by
  induction uids generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | cons uid uids ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      rcases ih mid wm h with hm | ⟨uid', hmem, source⟩
      · rcases lookup_row_origin schema select k uid w wm mid hs key row hm with
          hk | ⟨hkey, command, reader, wr, we, result, hg, hselect, he, hr⟩ | hmemb
        · exact .inl hk
        · exact .inr ⟨uid, List.mem_cons_self,
            .inl ⟨hkey, command, reader, w, wr, we, result, hg, hselect, he, hr⟩⟩
        · exact .inr ⟨uid, List.mem_cons_self, .inr hmemb⟩
      · exact .inr ⟨uid', List.mem_cons_of_mem uid hmem, source⟩
    · cases h

/-- A bounded closure trace recomputes missing UIDs from the record at each round.
    It records exhaustion of fuel without claiming completeness of the materials. -/
inductive ClosureTrace (schema : Authz.Schema) (select : Select)
    (pending : Known → List EntityUID) :
    Nat → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | zero (k w) : ClosureTrace schema select pending 0 k w k w
  | stopped {fuel k w} :
      pending k = [] → ClosureTrace schema select pending (fuel + 1) k w k w
  | continued {fuel k w uid uids mid wm out w'} :
      pending k = uid :: uids →
      LookupTrace schema select (uid :: uids) k w mid wm →
      ClosureTrace schema select pending fuel mid wm out w' →
      ClosureTrace schema select pending (fuel + 1) k w out w'

/-- The actual operation-closure recursion yields a bounded trace of point lookups. -/
theorem closeOp_success (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation)
    (level fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeOp schema select principal generated action op level fuel k w = .ok out w') :
    ClosureTrace schema select (fun k => missing schema k principal generated action op level)
      fuel k w out w' := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .zero _ _
  | succ fuel ih =>
    rw [closeOp.eq_2] at h
    cases hm : missing schema k principal generated action op level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .stopped hm
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        exact .continued hm (lookupFold_success schema select _ k w wm mid hs) (ih mid wm h)
      · cases h

/-- The actual list-closure recursion uses the union computed for the fixed candidate
    keys at each round, and derives the same ordered point-lookup correspondence. -/
theorem closeList_success (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (table : Table) (keys : List Key) (level fuel : Nat) (k : Known)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : closeList schema select principal generated action table keys level fuel k w = .ok out w') :
    ClosureTrace schema select
      (fun k => missingList schema k principal generated action table keys level) fuel k w out w' := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .zero _ _
  | succ fuel ih =>
    rw [closeList.eq_2] at h
    cases hm : missingList schema k principal generated action table keys level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .stopped hm
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        exact .continued hm (lookupFold_success schema select _ k w wm mid hs) (ih mid wm h)
      · cases h

/-! ## What the closure loops establish when they stop

The closure loops end either because nothing is unanswered or because their rounds ran out. The theorems below tie
the first exit to the run-time checks `Authz.coversOp` / `Authz.coversList` that the caller evaluates on the returned
record. They do not state that the rounds suffice, nor that a later fetch keeps an earlier closure; normal termination
is their only premise about the fetch (`closeList_covers` also takes that the candidate keys contain the key of every
matching row of the returned record, and `ClosureTrace.closed_or_exhausted` takes a trace).
That the rounds suffice under one snapshot is in the section "The rounds of the closure loops
suffice". -/

/-- Nothing is unanswered for an operation exactly when the closure check of `Authz.coversOp` passes on the same
    record: `missing` filters, by the negation of `Known.knows`, the very set that `Materials.closedAt` tests. -/
theorem missing_eq_nil_iff (schema : Authz.Schema) (k : Known) (principal : Principal)
    (generated : Generated) (action : EntityUID) (op : Operation) (level : Nat) :
    missing schema k principal generated action op level = [] ↔
      Nyxis.Materials.closedAt (judgementEntities schema principal k.rows op)
        (k.knows schema.types schema.memberships)
        (judgementRequest schema principal generated action op) level = true := by
  simp only [missing, Nyxis.Materials.closedAt, Cedar.Data.Set.all_eq_true, List.filter_eq_nil_iff,
    Cedar.Data.Set.toList, Cedar.Data.Set.mem_elts_iff_mem_set, Bool.not_eq_true', Bool.not_eq_false]

/-- Nothing is unanswered for a list exactly when the closure check passes for the read of every candidate key. -/
theorem missingList_eq_nil_iff (schema : Authz.Schema) (k : Known) (principal : Principal)
    (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key) (level : Nat) :
    missingList schema k principal generated action table keys level = [] ↔
      ∀ key ∈ keys, Nyxis.Materials.closedAt
        (Nyxis.Materials.entities schema.types schema.parents schema.memberships k.rows)
        (k.knows schema.types schema.memberships)
        (judgementRequest schema principal generated action (.read table key)) level = true := by
  simp only [missingList, Nyxis.Materials.closedAt, Cedar.Data.Set.all_eq_true, List.filter_eq_nil_iff,
    Cedar.Data.Set.toList, Cedar.Data.Set.mem_elts_iff_mem_set, Bool.not_eq_true', Bool.not_eq_false,
    Cedar.Data.Set.mem_make, List.mem_flatMap]
  constructor
  · intro h key hkey u hu
    exact h u ⟨key, hkey, hu⟩
  · rintro h u ⟨key, hkey, hu⟩
    exact h key hkey u hu

/-- `n` rounds of a closure loop in a row (all of its rounds when `n` is its fuel, as in `closeOp_closed`): from the
    record `k` and the IO state `w`, each with a non-empty set of unanswered entities and the point lookups of
    exactly that set, each round starting from the record and the state the one before left, and the last leaving
    the record `out` and the state `w'`. -/
def Exhausted (schema : Authz.Schema) (select : Select) (pending : Known → List EntityUID) :
    Nat → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop
  | 0, k, w, out, w' => out = k ∧ w' = w
  | n + 1, k, w, out, w' => pending k ≠ [] ∧ ∃ mid wm,
      LookupTrace schema select (pending k) k w mid wm ∧ Exhausted schema select pending n mid wm out w'

/-- A closure trace ends with nothing unanswered in the returned record, or it used all of its rounds, from the
    trace's starting record and state to its final record and state. -/
theorem ClosureTrace.closed_or_exhausted {schema : Authz.Schema} {select : Select}
    {pending : Known → List EntityUID} {fuel : Nat} {k out : Known} {w w' : Void IO.RealWorld}
    (h : ClosureTrace schema select pending fuel k w out w') :
    pending out = [] ∨ Exhausted schema select pending fuel k w out w' := by
  induction h with
  | zero k w => exact .inr ⟨rfl, rfl⟩
  | stopped hp => exact .inl hp
  | continued hp ht _ ih =>
    rcases ih with hc | he
    · exact .inl hc
    · exact .inr ⟨by rw [hp]; exact List.cons_ne_nil _ _, _, _, hp ▸ ht, he⟩

/-- **What the operation closure establishes when it stops.** If the actual `closeOp`, run at the level `load` passes
    it, terminates normally, then either it used all `fuel` rounds (`Exhausted`, from the record and the IO state the
    call started with to the record and the state it returned), or the closure half of the run-time check holds for
    the returned record: `Authz.coversOp` then reduces to whether the presence of the target row is known. That the
    rounds suffice is not stated here. -/
theorem closeOp_closed (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation)
    (fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeOp schema select principal generated action op
      ((Nyxis.Materials.levelOf policies schema.types).getD 0) fuel k w = .ok out w') :
    coversOp schema policies out principal generated action op = out.decided op.target ∨
    Exhausted schema select (fun k => missing schema k principal generated action op
      ((Nyxis.Materials.levelOf policies schema.types).getD 0)) fuel k w out w' := by
  rcases (closeOp_success schema select principal generated action op _ fuel k w w' out h).closed_or_exhausted
    with hc | he
  · left
    have hcl := (missing_eq_nil_iff schema out principal generated action op _).mp hc
    unfold coversOp
    cases hl : Nyxis.Materials.levelOf policies schema.types with
    | none => simp
    | some level =>
      rw [hl] at hcl
      simp only [Option.getD_some] at hcl
      simp [hcl]
  · exact .inr he

/-- **What the list closure establishes when it stops.** The same for the actual `closeList`: unless it used all
    `fuel` rounds, `Authz.coversOp` for the read of each candidate key reduces to whether that row's presence is
    known in the returned record. -/
theorem closeList_closed (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key)
    (fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeList schema select principal generated action table keys
      ((Nyxis.Materials.levelOf policies schema.types).getD 0) fuel k w = .ok out w') :
    (∀ key ∈ keys, coversOp schema policies out principal generated action (.read table key)
      = out.decided ⟨table, key⟩) ∨
    Exhausted schema select (fun k => missingList schema k principal generated action table keys
      ((Nyxis.Materials.levelOf policies schema.types).getD 0)) fuel k w out w' := by
  rcases (closeList_success schema select principal generated action table keys _ fuel k w w' out h).closed_or_exhausted
    with hc | he
  · left
    intro key hkey
    have hcl := (missingList_eq_nil_iff schema out principal generated action table keys _).mp hc key hkey
    unfold coversOp
    cases hl : Nyxis.Materials.levelOf policies schema.types with
    | none => simp [Operation.target]
    | some level =>
      rw [hl] at hcl
      simp only [Option.getD_some] at hcl
      simp [Operation.target, judgementEntities, hcl]
  · exact .inr he

/-- If the list closure stops with nothing unanswered and its candidate keys contain every fetched row of the table
    that matches the query's filters, the returned record passes the list's coverage check `Authz.coversList`. -/
theorem closeList_covers (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key)
    (query : ListQuery) (fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeList schema select principal generated action table keys
      ((Nyxis.Materials.levelOf policies schema.types).getD 0) fuel k w = .ok out w')
    (hkeys : ∀ kv ∈ Authz.matchingRows out.rows table query.filters, kv.1 ∈ keys) :
    coversList schema policies out principal generated action table query = true ∨
    Exhausted schema select (fun k => missingList schema k principal generated action table keys
      ((Nyxis.Materials.levelOf policies schema.types).getD 0)) fuel k w out w' := by
  rcases closeList_closed schema policies select principal generated action table keys fuel k w w' out h
    with hc | he
  · left
    rw [coversList_eq, List.all_eq_true]
    intro kv hkv
    rw [hc kv.1 (hkeys kv hkv)]
    have hfind := ((Nyxis.Materials.mem_matchingRows_iff out.rows table query.filters kv).mp hkv).1
    simp [Known.decided, hfind]
  · exact .inr he

/-- A successful table fetch leaves its filter recorded. -/
theorem loadTable_recorded (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadTable schema select k table filters w = .ok out w') :
    out.fetched.contains (table, filters) = true := by
  rcases loadTable_success schema select k table filters w w' out h with
    ⟨hc, rfl, _⟩ | ⟨_, command, reader, wm, result, rows, hg, hs, he, hr, rfl⟩
  · exact hc
  · simp

/-- A searchable row after actual operation closure comes from the input or a
    decoded point/membership fetch for a UID missing from an intermediate record.
    Intermediate records and fetch states are existential witnesses, not trace positions;
    neither complete closure nor latest-fetch ordering is asserted. -/
theorem closeOp_row_origin (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation)
    (level fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeOp schema select principal generated action op level fuel k w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ round uid, uid ∈ missing schema round principal generated action op level ∧
      ((key = uid ∧ ∃ command reader ws wr we result,
          PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema uid.ty reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema uid.ty result = .ok [(uid, row)]) ∨
        (∃ m ∈ ((schema.memberships.lookup uid.ty).getD []), ∃ command reader ws wr we result rows,
          PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema m.table reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
          (key, row) ∈ rows)) := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | succ fuel ih =>
    rw [closeOp.eq_2] at h
    cases hm : missing schema k principal generated action op level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .inl hf
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        rcases ih mid wm h with hmid | horigin
        · rcases lookupFold_row_origin schema select _ k w wm mid hs key row hmid with
            hk | ⟨uid', hmem, source⟩
          · exact .inl hk
          · exact .inr ⟨k, uid', by simpa only [hm] using hmem, source⟩
        · exact .inr horigin
      · cases h

/-- A searchable row after actual list closure comes from the input or a
    decoded point/membership fetch for a UID missing from an intermediate record.
    Intermediate records and fetch states are existential witnesses, not trace positions;
    neither complete closure nor latest-fetch ordering is asserted. -/
theorem closeList_row_origin (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key)
    (level fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeList schema select principal generated action table keys level fuel k w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ round uid, uid ∈ missingList schema round principal generated action table keys level ∧
      ((key = uid ∧ ∃ command reader ws wr we result,
          PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema uid.ty reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema uid.ty result = .ok [(uid, row)]) ∨
        (∃ m ∈ ((schema.memberships.lookup uid.ty).getD []), ∃ command reader ws wr we result rows,
          PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema m.table reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
          (key, row) ∈ rows)) := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | succ fuel ih =>
    rw [closeList.eq_2] at h
    cases hm : missingList schema k principal generated action table keys level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .inl hf
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        rcases ih mid wm h with hmid | horigin
        · rcases lookupFold_row_origin schema select _ k w wm mid hs key row hmid with
            hk | ⟨uid', hmem, source⟩
          · exact .inl hk
          · exact .inr ⟨k, uid', by simpa only [hm] using hmem, source⟩
        · exact .inr horigin
      · cases h

/-! ## Decision materials for constraints -/

/-- Rows with the same values for a uniqueness tuple (once the row to be written is known; `Authz.uniqueFilters`). -/
def loadUnique (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation) : IO Known :=
  (Authz.uniqueFilters schema k.rows op).foldlM (fun k tf => loadTable schema select k tf.1 tf.2) k

/-- A filtered-fetch trace follows the supplied table/filter pairs in order. Each step
    reuses a recorded filter or constructs the next record from the generated SELECT and
    decoded rows. Cached provenance and agreement with the external DB are not asserted. -/
inductive FilterTrace (schema : Authz.Schema) (select : Select) :
    List (Table × List Filter) → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : FilterTrace schema select [] k w k w
  | cached {tf tfs k w out w'} :
      k.fetched.contains tf = true →
      FilterTrace schema select tfs k w out w' →
      FilterTrace schema select (tf :: tfs) k w out w'
  | fetched {tf tfs k w command reader wr result wm rows out w'} :
      k.fetched.contains tf = false →
      PostgresSql.selectFiltered schema tf.1 tf.2 = .ok command →
      select command w = .ok reader wr →
      PostgresResult.extract schema tf.1 reader wr = .ok result wm →
      PostgresSnapshot.tableRows schema tf.1 result = .ok rows →
      FilterTrace schema select tfs
        { k with rows := Cedar.Data.Map.make (rows ++ k.rows.toList), fetched := tf :: k.fetched } wm out w' →
      FilterTrace schema select (tf :: tfs) k w out w'

/-- Normal termination of the actual table/filter fold yields the corresponding trace. -/
theorem filterFold_success (schema : Authz.Schema) (select : Select)
    (tfs : List (Table × List Filter)) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : tfs.foldlM (fun k tf => loadTable schema select k tf.1 tf.2) k w = .ok out w') :
    FilterTrace schema select tfs k w out w' := by
  induction tfs generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .nil _ _
  | cons tf tfs ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      have tail := ih mid wm h
      rcases loadTable_success schema select k tf.1 tf.2 w wm mid hs with
        ⟨hc, rfl, rfl⟩ | ⟨hc, command, reader, wr, result, rows, hg, hselect, he, hr, rfl⟩
      · exact .cached hc tail
      · exact .fetched hc hg hselect he hr tail
    · cases h

/-- Uniqueness acquisition follows the filters computed once from the input rows and
    operation, including reuse of any filter already recorded at the corresponding step. -/
theorem loadUnique_success (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadUnique schema select k op w = .ok out w') :
    FilterTrace schema select (Authz.uniqueFilters schema k.rows op) k w out w' :=
  filterFold_success schema select _ k w w' out h

/-- A searchable row after the actual table/filter fold comes from the input store
    or a decoded SELECT for one of the supplied pairs. The existential IO states
    do not assert a trace position, latest-fetch ordering or external DB agreement. -/
theorem filterFold_row_origin (schema : Authz.Schema) (select : Select)
    (tfs : List (Table × List Filter)) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : tfs.foldlM (fun k tf => loadTable schema select k tf.1 tf.2) k w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ tf ∈ tfs, ∃ command reader ws wr we result rows,
        PostgresSql.selectFiltered schema tf.1 tf.2 = .ok command ∧
        select command ws = .ok reader wr ∧
        PostgresResult.extract schema tf.1 reader wr = .ok result we ∧
        PostgresSnapshot.tableRows schema tf.1 result = .ok rows ∧
        (key, row) ∈ rows := by
  induction tfs generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | cons tf tfs ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      rcases ih mid wm h with hm |
        ⟨tf', hmem, command, reader, ws, wr, we, result, rows, hg, hselect, he, hr, hrow⟩
      · rcases loadTable_row_origin schema select k tf.1 tf.2 w wm mid hs key row hm with
          hk | ⟨command, reader, wr, result, rows, hg, hselect, he, hr, hrow⟩
        · exact .inl hk
        · exact .inr ⟨tf, List.mem_cons_self, command, reader, w, wr, wm, result, rows,
            hg, hselect, he, hr, hrow⟩
      · exact .inr ⟨tf', List.mem_cons_of_mem tf hmem, command, reader, ws, wr, we,
          result, rows, hg, hselect, he, hr, hrow⟩
    · cases h

/-- Uniqueness acquisition introduces searchable rows only from the input or a
    decoded SELECT for the filters computed once from that input and operation.
    This does not establish the provenance of input rows or filter completeness. -/
theorem loadUnique_row_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadUnique schema select k op w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ tf ∈ Authz.uniqueFilters schema k.rows op, ∃ command reader ws wr we result rows,
        PostgresSql.selectFiltered schema tf.1 tf.2 = .ok command ∧
        select command ws = .ok reader wr ∧
        PostgresResult.extract schema tf.1 reader wr = .ok result we ∧
        PostgresSnapshot.tableRows schema tf.1 result = .ok rows ∧
        (key, row) ∈ rows :=
  filterFold_row_origin schema select _ k w w' out h key row hf

/-- Whether the rows of the entities referenced by the row to be written exist (`Authz.referencedUIDs`). -/
def loadReferences (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation) : IO Known :=
  match op.newRow k.rows with
  | none => pure k
  | some (t, _, new) => (Authz.referencedUIDs schema t new).foldlM (fun k o =>
      match o with
      | some uid => lookup schema select k uid
      | none => pure k) k

/-- Reference acquisition follows optional UIDs in order. An absent optional UID is
    skipped without changing the record or IO state; a present UID has a concrete lookup
    step, including the membership trace, before the remainder of the list. -/
inductive ReferenceTrace (schema : Authz.Schema) (select : Select) :
    List (Option EntityUID) → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : ReferenceTrace schema select [] k w k w
  | skipped {uids k w out w'} :
      ReferenceTrace schema select uids k w out w' →
      ReferenceTrace schema select (none :: uids) k w out w'
  | lookedUp {uid uids k w mid wm out w'} :
      LookupStep schema select k uid w mid wm →
      ReferenceTrace schema select uids mid wm out w' →
      ReferenceTrace schema select (some uid :: uids) k w out w'

/-- Normal termination of the optional-UID fold yields its ordered reference trace. -/
theorem referenceFold_success (schema : Authz.Schema) (select : Select)
    (uids : List (Option EntityUID)) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : (uids.foldlM (fun k o => match o with
      | some uid => lookup schema select k uid
      | none => pure k) k : IO Known) w = .ok out w') :
    ReferenceTrace schema select uids k w out w' := by
  induction uids generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .nil _ _
  | cons uid uids ih =>
    cases uid with
    | none =>
      simp only [List.foldlM_cons] at h
      exact .skipped (ih k w h)
    | some uid =>
      simp only [List.foldlM_cons] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        exact .lookedUp (lookup_step schema select k uid w wm mid hs) (ih mid wm h)
      · cases h

/-- A searchable row after the actual optional-UID fold comes from the input or a decoded
    point/membership fetch for one of its UIDs. Fetch states are existential witnesses;
    this does not identify trace positions or establish latest-fetch ordering. -/
theorem referenceFold_row_origin (schema : Authz.Schema) (select : Select)
    (uids : List (Option EntityUID)) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : (uids.foldlM (fun k o => match o with
      | some uid => lookup schema select k uid
      | none => pure k) k : IO Known) w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ uid, some uid ∈ uids ∧ (
        (key = uid ∧ ∃ command reader ws wr we result,
          PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema uid.ty reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema uid.ty result = .ok [(uid, row)]) ∨
        (∃ m ∈ ((schema.memberships.lookup uid.ty).getD []), ∃ command reader ws wr we result rows,
          PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema m.table reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
          (key, row) ∈ rows)) := by
  induction uids generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | cons optional uids ih =>
    cases optional with
    | none =>
      simp only [List.foldlM_cons] at h
      rcases ih k w h with hk | ⟨uid, hmem, source⟩
      · exact .inl hk
      · exact .inr ⟨uid, List.mem_cons_of_mem none hmem, source⟩
    | some uid =>
      simp only [List.foldlM_cons] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        rcases ih mid wm h with hm | ⟨uid', hmem, source⟩
        · rcases lookup_row_origin schema select k uid w wm mid hs key row hm with
            hk | ⟨hkey, command, reader, wr, we, result, hg, hselect, he, hr⟩ | hmemb
          · exact .inl hk
          · exact .inr ⟨uid, List.mem_cons_self,
              .inl ⟨hkey, command, reader, w, wr, we, result, hg, hselect, he, hr⟩⟩
          · exact .inr ⟨uid, List.mem_cons_self, .inr hmemb⟩
        · exact .inr ⟨uid', List.mem_cons_of_mem (some uid) hmem, source⟩
      · cases h

/-- References are computed once from the row proposed by the operation and the input
    store. When there is no proposed row, both the record and IO state remain unchanged. -/
theorem loadReferences_success (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadReferences schema select k op w = .ok out w') :
    (op.newRow k.rows = none ∧ out = k ∧ w' = w) ∨
    (∃ t key new, op.newRow k.rows = some (t, key, new) ∧
      ReferenceTrace schema select (Authz.referencedUIDs schema t new) k w out w') := by
  unfold loadReferences at h
  cases hr : op.newRow k.rows with
  | none =>
    simp only [hr] at h
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl ⟨rfl, rfl, rfl⟩
  | some row =>
    rcases row with ⟨t, key, new⟩
    simp only [hr] at h
    exact .inr ⟨t, key, new, rfl, referenceFold_success schema select _ k w w' out h⟩

/-- Reference acquisition introduces searchable rows only from the input or a fetch
    for a present UID computed from the proposed row in that input. It does not
    establish reference completeness, input-cache provenance or external DB agreement. -/
theorem loadReferences_row_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadReferences schema select k op w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ t proposedKey new, op.newRow k.rows = some (t, proposedKey, new) ∧
      ∃ uid, some uid ∈ Authz.referencedUIDs schema t new ∧ (
        (key = uid ∧ ∃ command reader ws wr we result,
          PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema uid.ty reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema uid.ty result = .ok [(uid, row)]) ∨
        (∃ m ∈ ((schema.memberships.lookup uid.ty).getD []), ∃ command reader ws wr we result rows,
          PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema m.table reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
          (key, row) ∈ rows)) := by
  unfold loadReferences at h
  cases hr : op.newRow k.rows with
  | none =>
    simp only [hr] at h
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | some proposed =>
    rcases proposed with ⟨t, proposedKey, new⟩
    simp only [hr] at h
    rcases referenceFold_row_origin schema select _ k w w' out h key row hf with
      hk | source
    · exact .inl hk
    · exact .inr ⟨t, proposedKey, new, rfl, source⟩

/-- Fetches, per cascade step, the rows referencing the rows removed by a delete: for each removed row, the rows that
    reference it through the column of a declaration referencing that row's table (both `restrict` and `cascade`). The
    rows of the record that reference a removed row through a `cascade` declaration, after that fetch, become the
    removed rows of the next step. `fuel` is the bound on the number of steps
    (`Authz.cascadeFuel`). -/
def loadCascade (schema : Authz.Schema) (select : Select) : Nat → Known → List (Table × Key) → IO Known
  | 0, k, _ => pure k
  | fuel + 1, k, frontier => do
    let mut k := k
    let mut next : List (Table × Key) := []
    for (t, key) in frontier do
      for r in schema.constraints.references.filter (·.target == t) do
        k ← loadTable schema select k r.table (Reference.filterOf r.column ⟨t, key⟩)
        if let .cascade _ := r.onDelete then
          next := next ++ (Authz.referencing k.rows r ⟨t, key⟩).map fun kv => (r.table, kv.1)
    if next.isEmpty then pure k else loadCascade schema select fuel k next

/-- The next frontier contributed by one reference, computed from the fetched record. -/
def cascadeNext (r : Reference) (uid : EntityUID) (k : Known)
    (next : List (Table × Key)) : List (Table × Key) :=
  match r.onDelete with
  | .cascade _ => next ++ (Authz.referencing k.rows r uid).map fun kv => (r.table, kv.1)
  | _ => next

/-- The actual inner loop body, named only to state its correspondence. -/
def cascadeReference (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (r : Reference) (s : Known × List (Table × Key)) : IO (ForInStep (Known × List (Table × Key))) := do
  let k ← loadTable schema select s.1 r.table (Reference.filterOf r.column uid)
  match r.onDelete with
  | .cascade _ => pure (.yield (k,
      s.2 ++ (Authz.referencing k.rows r uid).map fun kv => (r.table, kv.1)))
  | _ => pure (.yield (k, s.2))

/-- Ordered reference steps retain the filtered-fetch trace and the exact frontier
    extension. They do not assert external database agreement or cached provenance. -/
inductive CascadeReferencesTrace (schema : Authz.Schema) (select : Select) (uid : EntityUID) :
    List Reference → Known × List (Table × Key) → Void IO.RealWorld →
      Known × List (Table × Key) → Void IO.RealWorld → Prop where
  | nil (s w) : CascadeReferencesTrace schema select uid [] s w s w
  | cons {r rs k next w mid wm out w'} :
      FilterTrace schema select [(r.table, Reference.filterOf r.column uid)] k w mid wm →
      CascadeReferencesTrace schema select uid rs (mid, cascadeNext r uid mid next) wm out w' →
      CascadeReferencesTrace schema select uid (r :: rs) (k, next) w out w'

/-- Normal termination of one inner body yields a filtered fetch and its frontier extension. -/
theorem cascadeReference_success (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (r : Reference) (k : Known) (next : List (Table × Key))
    (w w' : Void IO.RealWorld) (out : ForInStep (Known × List (Table × Key)))
    (h : cascadeReference schema select uid r (k, next) w = .ok out w') :
    ∃ mid, FilterTrace schema select [(r.table, Reference.filterOf r.column uid)] k w mid w' ∧
      out = .yield (mid, cascadeNext r uid mid next) := by
  unfold cascadeReference at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i mid wm hs
    have trace : FilterTrace schema select [(r.table, Reference.filterOf r.column uid)] k w mid wm := by
      rcases loadTable_success schema select k r.table (Reference.filterOf r.column uid) w wm mid hs with
        ⟨hc, rfl, rfl⟩ | ⟨hc, command, reader, wr, result, rows, hg, hselect, he, hr, rfl⟩
      · exact .cached hc (.nil _ _)
      · exact .fetched hc hg hselect he hr (.nil _ _)
    cases hd : r.onDelete <;> simp only [hd] at h <;> cases h
    all_goals exact ⟨mid, trace, by simp [cascadeNext, hd]⟩
  · cases h

/-- Normal termination of the actual inner for-loop derives its trace in declaration order. -/
theorem cascadeReferences_success (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (rs : List Reference) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known × List (Table × Key))
    (h : (forIn rs s (cascadeReference schema select uid) : IO _) w = .ok out w') :
    CascadeReferencesTrace schema select uid rs s w out w' := by
  induction rs generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.ok out w' at h
    cases h
    exact .nil _ _
  | cons r rs ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      rcases cascadeReference_success schema select uid r s.1 s.2 w wm step hs with ⟨mid, trace, rfl⟩
      exact .cons trace (ih _ wm h)
    · cases h

/-- The actual outer loop body, named only to state its correspondence. -/
def cascadeFrontier (schema : Authz.Schema) (select : Select) (entry : Table × Key)
    (s : Known × List (Table × Key)) : IO (ForInStep (Known × List (Table × Key))) := do
  let s ← forIn (schema.constraints.references.filter (·.target == entry.1)) s
    (cascadeReference schema select ⟨entry.1, entry.2⟩)
  pure (.yield s)

/-- Each frontier entry selects exactly the declarations targeting its table. -/
inductive CascadeFrontierTrace (schema : Authz.Schema) (select : Select) :
    List (Table × Key) → Known × List (Table × Key) → Void IO.RealWorld →
      Known × List (Table × Key) → Void IO.RealWorld → Prop where
  | nil (s w) : CascadeFrontierTrace schema select [] s w s w
  | cons {entry entries s w mid wm out w'} :
      CascadeReferencesTrace schema select ⟨entry.1, entry.2⟩
        (schema.constraints.references.filter (·.target == entry.1)) s w mid wm →
      CascadeFrontierTrace schema select entries mid wm out w' →
      CascadeFrontierTrace schema select (entry :: entries) s w out w'

/-- Normal termination of the outer for-loop yields the nested trace. -/
theorem cascadeFrontier_success (schema : Authz.Schema) (select : Select)
    (entries : List (Table × Key)) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known × List (Table × Key))
    (h : (forIn entries s (cascadeFrontier schema select) : IO _) w = .ok out w') :
    CascadeFrontierTrace schema select entries s w out w' := by
  induction entries generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.ok out w' at h
    cases h
    exact .nil _ _
  | cons entry entries ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      unfold cascadeFrontier at hs
      change EST.bind _ _ w = .ok step wm at hs
      unfold EST.bind at hs
      split at hs
      · rename_i mid wr hi
        change EST.Out.ok (.yield mid) wr = EST.Out.ok step wm at hs
        cases hs
        exact .cons (cascadeReferences_success schema select _ _ s w wm mid hi) (ih mid wm h)
      · cases hs
    · cases h

/-- The bounded cascade trace records both early exhaustion and recursive frontier steps. -/
inductive CascadeTrace (schema : Authz.Schema) (select : Select) :
    Nat → Known → List (Table × Key) → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | zero (k frontier w) : CascadeTrace schema select 0 k frontier w k w
  | stopped {fuel k frontier w mid next wm} :
      CascadeFrontierTrace schema select frontier (k, []) w (mid, next) wm →
      next.isEmpty = true →
      CascadeTrace schema select (fuel + 1) k frontier w mid wm
  | continued {fuel k frontier w mid next wm out w'} :
      CascadeFrontierTrace schema select frontier (k, []) w (mid, next) wm →
      next.isEmpty = false →
      CascadeTrace schema select fuel mid next wm out w' →
      CascadeTrace schema select (fuel + 1) k frontier w out w'

/-- Successful cascade acquisition derives its complete bounded trace from the actual
    nested loops and recursive call; no trace correspondence is assumed. -/
theorem loadCascade_success (schema : Authz.Schema) (select : Select)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known)
    (h : loadCascade schema select fuel k frontier w = .ok out w') :
    CascadeTrace schema select fuel k frontier w out w' := by
  induction fuel generalizing k frontier w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .zero _ _ _
  | succ fuel ih =>
    rw [loadCascade.eq_2] at h
    change (do
      let s ← forIn frontier (k, []) (cascadeFrontier schema select)
      if s.2.isEmpty then pure s.1 else loadCascade schema select fuel s.1 s.2 : IO Known) w = .ok out w' at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      have trace := cascadeFrontier_success schema select frontier (k, []) w wm mid hs
      cases hn : mid.2.isEmpty with
      | true =>
        simp only [hn, ite_true] at h
        change EST.Out.ok mid.1 wm = EST.Out.ok out w' at h
        cases h
        exact .stopped trace hn
      | false =>
        simp only [hn, Bool.false_eq_true, ite_false] at h
        exact .continued trace hn (ih mid.1 mid.2 wm h)
    · cases h

/-- A decoded row of a generated SELECT for the rows referencing `uid` through the
    declaration `r`. The IO states are existential witnesses of one successful fetch;
    agreement of that fetch with the external DB is not asserted. -/
def ReferencingFetch (schema : Authz.Schema) (select : Select) (r : Reference) (uid : EntityUID)
    (key : EntityUID) (row : Row) : Prop :=
  ∃ command reader ws wr we result rows,
    PostgresSql.selectFiltered schema r.table (Reference.filterOf r.column uid) = .ok command ∧
    select command ws = .ok reader wr ∧
    PostgresResult.extract schema r.table reader wr = .ok result we ∧
    PostgresSnapshot.tableRows schema r.table result = .ok rows ∧
    (key, row) ∈ rows

/-- A searchable row after one actual inner body comes from the record it started with
    or from the decoded SELECT of exactly that declaration and referenced entity. -/
theorem cascadeReference_row_origin (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (r : Reference) (k : Known) (next : List (Table × Key))
    (w w' : Void IO.RealWorld) (out : ForInStep (Known × List (Table × Key)))
    (h : cascadeReference schema select uid r (k, next) w = .ok out w')
    (key : EntityUID) (row : Row) :
    ∃ mid frontier, out = .yield (mid, frontier) ∧
      (Cedar.Data.Map.find? mid.rows key = some row →
        Cedar.Data.Map.find? k.rows key = some row ∨
          ReferencingFetch schema select r uid key row) := by
  unfold cascadeReference at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i mid wm hs
    have origin : Cedar.Data.Map.find? mid.rows key = some row →
        Cedar.Data.Map.find? k.rows key = some row ∨
          ReferencingFetch schema select r uid key row := by
      intro hf
      rcases loadTable_row_origin schema select k r.table (Reference.filterOf r.column uid)
          w wm mid hs key row hf with hk | ⟨command, reader, wr, result, rows, hg, hselect, he, hr, hrow⟩
      · exact .inl hk
      · exact .inr ⟨command, reader, w, wr, wm, result, rows, hg, hselect, he, hr, hrow⟩
    cases hd : r.onDelete <;> simp only [hd] at h <;> cases h
    all_goals exact ⟨mid, _, rfl, origin⟩
  · cases h

/-- A searchable row after the actual inner for-loop comes from the record the loop
    started with or from a decoded SELECT for one of the supplied declarations. -/
theorem cascadeReferences_row_origin (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (rs : List Reference) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known × List (Table × Key))
    (h : (forIn rs s (cascadeReference schema select uid) : IO _) w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.1.rows key = some row) :
    Cedar.Data.Map.find? s.1.rows key = some row ∨
      ∃ r ∈ rs, ReferencingFetch schema select r uid key row := by
  induction rs generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | cons r rs ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      rcases cascadeReference_row_origin schema select uid r s.1 s.2 w wm step hs key row with
        ⟨mid, frontier, rfl, origin⟩
      rcases ih _ wm h with hm | ⟨r', hmem, source⟩
      · rcases origin hm with hk | source
        · exact .inl hk
        · exact .inr ⟨r, List.mem_cons_self, source⟩
      · exact .inr ⟨r', List.mem_cons_of_mem r hmem, source⟩
    · cases h

/-- A searchable row after the actual outer for-loop comes from the record the loop
    started with or from a decoded SELECT for a supplied frontier entry and a declaration
    targeting that entry's table. -/
theorem cascadeFrontier_row_origin (schema : Authz.Schema) (select : Select)
    (entries : List (Table × Key)) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known × List (Table × Key))
    (h : (forIn entries s (cascadeFrontier schema select) : IO _) w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.1.rows key = some row) :
    Cedar.Data.Map.find? s.1.rows key = some row ∨
      ∃ entry ∈ entries, ∃ r ∈ schema.constraints.references.filter (·.target == entry.1),
        ReferencingFetch schema select r ⟨entry.1, entry.2⟩ key row := by
  induction entries generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | cons entry entries ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      unfold cascadeFrontier at hs
      change EST.bind _ _ w = .ok step wm at hs
      unfold EST.bind at hs
      split at hs
      · rename_i mid wr hi
        change EST.Out.ok (.yield mid) wr = EST.Out.ok step wm at hs
        cases hs
        rcases ih mid wm h with hm | ⟨entry', hmem, r, hr, source⟩
        · rcases cascadeReferences_row_origin schema select _ _ s w wm mid hi key row hm with
            hk | ⟨r, hr, source⟩
          · exact .inl hk
          · exact .inr ⟨entry, List.mem_cons_self, r, hr, source⟩
        · exact .inr ⟨entry', List.mem_cons_of_mem entry hmem, r, hr, source⟩
      · cases hs
    · cases h

/-- A searchable row after the actual bounded cascade acquisition comes from the input
    record or from a decoded SELECT for the rows referencing some entry through a
    declaration targeting that entry's table. The entry is an existential witness: this
    statement does not locate it in a frontier of `CascadeTrace`, and asserts neither
    latest-fetch ordering, completeness, sufficient fuel nor external DB agreement. -/
theorem loadCascade_row_origin (schema : Authz.Schema) (select : Select)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known)
    (h : loadCascade schema select fuel k frontier w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ entry : Table × Key, ∃ r ∈ schema.constraints.references.filter (·.target == entry.1),
        ReferencingFetch schema select r ⟨entry.1, entry.2⟩ key row := by
  induction fuel generalizing k frontier w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | succ fuel ih =>
    rw [loadCascade.eq_2] at h
    change (do
      let s ← forIn frontier (k, []) (cascadeFrontier schema select)
      if s.2.isEmpty then pure s.1 else loadCascade schema select fuel s.1 s.2 : IO Known) w = .ok out w' at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      have round : Cedar.Data.Map.find? mid.1.rows key = some row →
          Cedar.Data.Map.find? k.rows key = some row ∨
            ∃ entry : Table × Key,
              ∃ r ∈ schema.constraints.references.filter (·.target == entry.1),
                ReferencingFetch schema select r ⟨entry.1, entry.2⟩ key row := by
        intro hm
        rcases cascadeFrontier_row_origin schema select frontier (k, []) w wm mid hs key row hm with
          hk | ⟨entry, _, r, hr, source⟩
        · exact .inl hk
        · exact .inr ⟨entry, r, hr, source⟩
      cases hn : mid.2.isEmpty with
      | true =>
        simp only [hn, ite_true] at h
        change EST.Out.ok mid.1 wm = EST.Out.ok out w' at h
        cases h
        exact round hf
      | false =>
        simp only [hn, Bool.false_eq_true, ite_false] at h
        rcases ih mid.1 mid.2 wm h with hm | source
        · exact round hm
        · exact .inr source
    · cases h

/-- The rows seen by constraint decisions: rows with the same values for a uniqueness tuple, referenced rows, and rows
    referencing the rows removed by a delete (per cascade step). -/
def loadIntegrity (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation) : IO Known := do
  let k ← loadUnique schema select k op
  let k ← loadReferences schema select k op
  match op with
  | .delete t key => loadCascade schema select (Authz.cascadeFuel schema) k [(t, key)]
  | _ => pure k

/-- Normal termination of integrity acquisition composes the uniqueness, reference and
    delete-cascade traces in the order of the actual binds. Reference UIDs are computed
    from the record after uniqueness acquisition; a delete starts its cascade from the
    record after reference acquisition. No correspondence of these calls is assumed. -/
theorem loadIntegrity_success (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadIntegrity schema select k op w = .ok out w') :
    ∃ unique wu references wr,
      FilterTrace schema select (Authz.uniqueFilters schema k.rows op) k w unique wu ∧
      ((op.newRow unique.rows = none ∧ references = unique ∧ wr = wu) ∨
        (∃ t key new, op.newRow unique.rows = some (t, key, new) ∧
          ReferenceTrace schema select (Authz.referencedUIDs schema t new)
            unique wu references wr)) ∧
      (match op with
      | .delete t key =>
        CascadeTrace schema select (Authz.cascadeFuel schema) references [(t, key)] wr out w'
      | _ => out = references ∧ w' = wr) := by
  unfold loadIntegrity at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i unique wu hu
    change EST.bind _ _ wu = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i references wr hr
      refine ⟨unique, wu, references, wr,
        loadUnique_success schema select k op w wu unique hu,
        loadReferences_success schema select unique op wu wr references hr, ?_⟩
      cases op with
      | delete t key =>
        exact loadCascade_success schema select (Authz.cascadeFuel schema)
          references [(t, key)] wr w' out h
      | read t key | insert t key row | update t key row =>
        change EST.Out.ok references wr = EST.Out.ok out w' at h
        cases h
        exact ⟨rfl, rfl⟩
    · cases h
  · cases h

/-- A decoded row of a generated SELECT for `table` with `filters`. The IO states are
    existential witnesses of one successful fetch; agreement of that fetch with the
    external DB is not asserted. -/
def FilteredFetch (schema : Authz.Schema) (select : Select) (table : Table) (filters : List Filter)
    (key : EntityUID) (row : Row) : Prop :=
  ∃ command reader ws wr we result rows,
    PostgresSql.selectFiltered schema table filters = .ok command ∧
    select command ws = .ok reader wr ∧
    PostgresResult.extract schema table reader wr = .ok result we ∧
    PostgresSnapshot.tableRows schema table result = .ok rows ∧
    (key, row) ∈ rows

/-- A row fetched by a point lookup of `uid`: the checked singleton result of the
    generated point read of exactly `uid`, or a decoded row of a generated membership
    SELECT for a declaration of `uid`'s type. The IO states are existential witnesses. -/
def LookupFetch (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (key : EntityUID) (row : Row) : Prop :=
  (key = uid ∧ ∃ command reader ws wr we result,
    PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
    select command ws = .ok reader wr ∧
    PostgresResult.extract schema uid.ty reader wr = .ok result we ∧
    PostgresSnapshot.tableRows schema uid.ty result = .ok [(uid, row)]) ∨
  (∃ m ∈ ((schema.memberships.lookup uid.ty).getD []), ∃ command reader ws wr we result rows,
    PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
    select command ws = .ok reader wr ∧
    PostgresResult.extract schema m.table reader wr = .ok result we ∧
    PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
    (key, row) ∈ rows)

/-- The fetches integrity acquisition can introduce a row from, for the input record
    `k` and operation `op`: a uniqueness filter computed once from `k`; a lookup of a
    UID referenced by the row proposed in the record actually returned by uniqueness
    acquisition; or, only for a delete, a `ReferencingFetch` of the cascade. -/
def IntegrityFetch (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation)
    (w : Void IO.RealWorld) (key : EntityUID) (row : Row) : Prop :=
  (∃ tf ∈ Authz.uniqueFilters schema k.rows op, FilteredFetch schema select tf.1 tf.2 key row) ∨
  (∃ unique wu, loadUnique schema select k op w = .ok unique wu ∧
    ∃ t proposedKey new, op.newRow unique.rows = some (t, proposedKey, new) ∧
    ∃ uid, some uid ∈ Authz.referencedUIDs schema t new ∧ LookupFetch schema select uid key row) ∨
  (∃ t deleted, op = .delete t deleted ∧ ∃ entry : Table × Key,
    ∃ r ∈ schema.constraints.references.filter (·.target == entry.1),
      ReferencingFetch schema select r ⟨entry.1, entry.2⟩ key row)

/-- A searchable row after the actual integrity acquisition comes from the input record
    or from one of the fetches of `IntegrityFetch`. The three acquisitions are composed
    along the actual binds: the reference UIDs are tied to the record that the actual
    `loadUnique` returned from the initial IO state, and cascade fetches occur only for a
    delete. Fetch states and the cascade entry remain existential witnesses; neither
    latest-fetch ordering, completeness, sufficient fuel nor external DB agreement is
    asserted. -/
theorem loadIntegrity_row_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadIntegrity schema select k op w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨ IntegrityFetch schema select k op w key row := by
  unfold loadIntegrity at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i unique wu hu
    change EST.bind _ _ wu = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i references wr hr
      have upto : Cedar.Data.Map.find? references.rows key = some row →
          Cedar.Data.Map.find? k.rows key = some row ∨
            IntegrityFetch schema select k op w key row := by
        intro hm
        rcases loadReferences_row_origin schema select unique op wu wr references hr key row hm with
          hq | ⟨t, proposedKey, new, hn, uid, hmem, source⟩
        · rcases loadUnique_row_origin schema select k op w wu unique hu key row hq with
            hk | ⟨tf, hmem, source⟩
          · exact .inl hk
          · exact .inr (.inl ⟨tf, hmem, source⟩)
        · exact .inr (.inr (.inl ⟨unique, wu, hu, t, proposedKey, new, hn, uid, hmem, source⟩))
      cases op with
      | delete t deleted =>
        rcases loadCascade_row_origin schema select (Authz.cascadeFuel schema)
            references [(t, deleted)] wr w' out h key row hf with hm | ⟨entry, r, hmem, source⟩
        · exact upto hm
        · exact .inr (.inr (.inr ⟨t, deleted, rfl, entry, r, hmem, source⟩))
      | read t target | insert t target new | update t target new =>
        change EST.Out.ok references wr = EST.Out.ok out w' at h
        cases h
        exact upto hf
    · cases h
  · cases h

/-- The deletion plan is fixed before its fold starts. Each entry's closure receives
    the preceding entry's record and IO state, with that entry's action and delete target. -/
inductive DeletePlanTrace (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (level : Nat) :
    List (EntityUID × Table × Key) → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : DeletePlanTrace schema select principal generated level [] k w k w
  | cons {entry entries k w mid wm out w'} :
      ClosureTrace schema select
        (fun k => missing schema k principal generated entry.1 (.delete entry.2.1 entry.2.2) level)
        (level + 1) k w mid wm →
      DeletePlanTrace schema select principal generated level entries mid wm out w' →
      DeletePlanTrace schema select principal generated level (entry :: entries) k w out w'

/-- Normal termination of the actual deletion-plan fold derives its ordered closure
    trace. It does not assert that the supplied plan contains every required deletion. -/
theorem deletePlanFold_success (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (level : Nat)
    (entries : List (EntityUID × Table × Key)) (k : Known)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : (entries.foldlM (fun k e =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k) k : IO Known) w = .ok out w') :
    DeletePlanTrace schema select principal generated level entries k w out w' := by
  induction entries generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .nil _ _
  | cons entry entries ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      exact .cons
        (closeOp_success schema select principal generated entry.1
          (.delete entry.2.1 entry.2.2) level (level + 1) k w wm mid hs)
        (ih mid wm h)
    · cases h

/-- A searchable row after the actual deletion-plan fold comes from the input or
    a decoded point/membership fetch for a missing UID of one of the supplied entries.
    Records and fetch states are existential witnesses, not trace positions; this
    does not assert plan completeness, sufficient fuel or latest-fetch ordering. -/
theorem deletePlanFold_row_origin (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (level : Nat)
    (entries : List (EntityUID × Table × Key)) (k : Known)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : (entries.foldlM (fun k e =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k) k : IO Known) w = .ok out w')
    (key : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows key = some row) :
    Cedar.Data.Map.find? k.rows key = some row ∨
      ∃ entry ∈ entries, ∃ round uid,
        uid ∈ missing schema round principal generated entry.1 (.delete entry.2.1 entry.2.2) level ∧
        ((key = uid ∧ ∃ command reader ws wr we result,
          PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema uid.ty reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema uid.ty result = .ok [(uid, row)]) ∨
        (∃ m ∈ ((schema.memberships.lookup uid.ty).getD []), ∃ command reader ws wr we result rows,
          PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command ∧
          select command ws = .ok reader wr ∧
          PostgresResult.extract schema m.table reader wr = .ok result we ∧
          PostgresSnapshot.tableRows schema m.table result = .ok rows ∧
          (key, row) ∈ rows)) := by
  induction entries generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .inl hf
  | cons entry entries ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      rcases ih mid wm h with hm | ⟨entry', hmem, source⟩
      · rcases closeOp_row_origin schema select principal generated entry.1
          (.delete entry.2.1 entry.2.2) level (level + 1) k w wm mid hs key row hm with hk | source
        · exact .inl hk
        · exact .inr ⟨entry, List.mem_cons_self, source⟩
      · exact .inr ⟨entry', List.mem_cons_of_mem entry hmem, source⟩
    · cases h

/-- Assembles the decision materials for one action call by point lookups. An action with no effect fetches nothing (the
    authorization layer denies it). For a list, fetches the rows of the target table that match the query filters and
    the principal's row, and takes the closure for the reads of the fetched rows that match the filters together
    (`closeList`). Otherwise,
    fetches the principal's row and the target's row (recorded as "absent" if missing; for an insert, the proposed row
    is the decision's entity), fetches the rows seen by constraint decisions, takes the closure, and also takes the
    closure for the delete of each row removed by a cascade (the check on the state after removal is the caller's
    `coversStep`). -/
def load (schema : Authz.Schema) (policies : Policies) (select : Select) (principal : Principal)
    (generated : Generated) (action : EntityUID) (key : Key) (values : Row) (query : ListQuery) : IO Known := do
  let level := (Nyxis.Materials.levelOf policies schema.types).getD 0
  match schema.effectOf action with
  | none => return Known.empty
  | some effect =>
    match effect.kind with
    | .list =>
      let k ← loadTable schema select Known.empty effect.table query.filters
      let k ← lookup schema select k principal.uid
      closeList schema select principal generated action effect.table
        ((Authz.matchingRows k.rows effect.table query.filters).map (·.1)) level (level + 1) k
    | _ =>
      let op := Operation.ofEffect effect key values
      let k ← lookup schema select Known.empty principal.uid
      let k ← lookup schema select k op.target
      let k ← loadIntegrity schema select k op
      let k ← closeOp schema select principal generated action op level (level + 1) k
      (Authz.deletePlan schema k.rows op).foldlM (fun k e =>
        closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k) k

/-- Ordered construction of the complete materials record, starting from the empty
    record. This trace describes concrete fetch results and intermediate IO states;
    it does not assert agreement with an external database or sufficient closure fuel. -/
inductive LoadTrace (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) :
    Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | noEffect {w} : schema.effectOf action = none →
      LoadTrace schema policies select principal generated action key values query w Known.empty w
  | list {w out w' effect fetched wf base wb} :
      schema.effectOf action = some effect → effect.kind = .list →
      FilterTrace schema select [(effect.table, query.filters)] Known.empty w fetched wf →
      LookupStep schema select fetched principal.uid wf base wb →
      ClosureTrace schema select
        (fun k => missingList schema k principal generated action effect.table
          ((Authz.matchingRows base.rows effect.table query.filters).map (·.1))
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) base wb out w' →
      LoadTrace schema policies select principal generated action key values query w out w'
  | operation {w out w' effect base wb target wt unique wu references wr integrity wi closed wc} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStep schema select Known.empty principal.uid w base wb →
      LookupStep schema select base (Operation.ofEffect effect key values).target wb target wt →
      FilterTrace schema select
        (Authz.uniqueFilters schema target.rows (Operation.ofEffect effect key values))
        target wt unique wu →
      (( (Operation.ofEffect effect key values).newRow unique.rows = none ∧
          references = unique ∧ wr = wu) ∨
        (∃ t refKey new, (Operation.ofEffect effect key values).newRow unique.rows = some (t, refKey, new) ∧
          ReferenceTrace schema select (Authz.referencedUIDs schema t new) unique wu references wr)) →
      (match Operation.ofEffect effect key values with
        | .delete t key => CascadeTrace schema select (Authz.cascadeFuel schema) references [(t, key)] wr integrity wi
        | _ => integrity = references ∧ wi = wr) →
      ClosureTrace schema select
        (fun k => missing schema k principal generated action (Operation.ofEffect effect key values)
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity wi closed wc →
      DeletePlanTrace schema select principal generated
        ((Nyxis.Materials.levelOf policies schema.types).getD 0)
        (Authz.deletePlan schema closed.rows (Operation.ofEffect effect key values)) closed wc out w' →
      LoadTrace schema policies select principal generated action key values query w out w'

/-- Derive the complete fetch trace from normal termination of the actual `load`.
    No success or correspondence of any subsidiary acquisition is a premise. -/
theorem load_success (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : load schema policies select principal generated action key values query w = .ok out w') :
    LoadTrace schema policies select principal generated action key values query w out w' := by
  unfold load at h
  cases he : schema.effectOf action with
  | none =>
    simp only [he] at h
    change EST.Out.ok Known.empty w = EST.Out.ok out w' at h
    cases h
    exact .noEffect he
  | some effect =>
    simp only [he] at h
    cases hk : effect.kind
    case list =>
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i fetched wf hf
        change EST.bind _ _ wf = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i base wb hb
          refine .list he hk ?_ (lookup_step schema select fetched principal.uid wf wb base hb)
            (closeList_success schema select principal generated action effect.table _ _ _ base wb w' out h)
          rcases loadTable_success schema select Known.empty effect.table query.filters w wf fetched hf with
            ⟨hc, rfl, rfl⟩ | ⟨hc, command, reader, ws, result, rows, hg, hs, hx, hr, rfl⟩
          · exact .cached hc (.nil _ _)
          · exact .fetched hc hg hs hx hr (.nil _ _)
        · cases h
      · cases h
    all_goals
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i base wb hb
        change EST.bind _ _ wb = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i target wt ht
          change EST.bind _ _ wt = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i integrity wi hi
            change EST.bind _ _ wi = .ok out w' at h
            unfold EST.bind at h
            split at h
            · rename_i closed wc hc
              rcases loadIntegrity_success schema select target (Operation.ofEffect effect key values)
                wt wi integrity hi with ⟨unique, wu, references, wr, hu, hr, hd⟩
              refine .operation (references := references) (wr := wr) (integrity := integrity) (wi := wi) he (by simp [hk])
                (lookup_step schema select Known.empty principal.uid w wb base hb)
                (lookup_step schema select base _ wb wt target ht) hu hr ?_
                (closeOp_success schema select principal generated action _ _ _ integrity wi wc closed hc)
                (deletePlanFold_success schema select principal generated _ _ closed wc w' out h)
              generalize hop : Operation.ofEffect effect key values = op at hi hd ⊢
              cases op <;> exact hd
            · cases h
          · cases h
        · cases h
      · cases h

/-- The fetches the complete `load` can introduce a row from, started in the IO state
    `w`. Every source names the effect declared for the action. A list has the filtered
    fetch of its table, the principal lookup, and closure lookups whose candidate keys are
    computed from the record the actual two preceding binds returned. Any other effect has
    the principal and target lookups, the integrity fetches from the record the actual
    lookups returned, operation-closure lookups, and deletion-plan lookups for the plan
    computed from the record the actual operation closure returned. -/
def LoadFetch (schema : Authz.Schema) (policies : Policies) (select : Select) (principal : Principal)
    (generated : Generated) (action : EntityUID) (key : Key) (values : Row) (query : ListQuery)
    (w : Void IO.RealWorld) (uid : EntityUID) (row : Row) : Prop :=
  ∃ effect, schema.effectOf action = some effect ∧
    ((effect.kind = .list ∧ ∃ fetched wf base wb,
        loadTable schema select Known.empty effect.table query.filters w = .ok fetched wf ∧
        lookup schema select fetched principal.uid wf = .ok base wb ∧
        (FilteredFetch schema select effect.table query.filters uid row ∨
          LookupFetch schema select principal.uid uid row ∨
          ∃ round missed, missed ∈ missingList schema round principal generated action effect.table
              ((Authz.matchingRows base.rows effect.table query.filters).map (·.1))
              ((Nyxis.Materials.levelOf policies schema.types).getD 0) ∧
            LookupFetch schema select missed uid row)) ∨
     (effect.kind ≠ .list ∧ ∃ base wb target wt integrity wi closed wc,
        lookup schema select Known.empty principal.uid w = .ok base wb ∧
        lookup schema select base (Operation.ofEffect effect key values).target wb = .ok target wt ∧
        loadIntegrity schema select target (Operation.ofEffect effect key values) wt = .ok integrity wi ∧
        closeOp schema select principal generated action (Operation.ofEffect effect key values)
          ((Nyxis.Materials.levelOf policies schema.types).getD 0)
          (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity wi = .ok closed wc ∧
        (LookupFetch schema select principal.uid uid row ∨
          LookupFetch schema select (Operation.ofEffect effect key values).target uid row ∨
          IntegrityFetch schema select target (Operation.ofEffect effect key values) wt uid row ∨
          (∃ round missed, missed ∈ missing schema round principal generated action
              (Operation.ofEffect effect key values)
              ((Nyxis.Materials.levelOf policies schema.types).getD 0) ∧
            LookupFetch schema select missed uid row) ∨
          (∃ entry ∈ Authz.deletePlan schema closed.rows (Operation.ofEffect effect key values),
            ∃ round missed, missed ∈ missing schema round principal generated entry.1
                (.delete entry.2.1 entry.2.2)
                ((Nyxis.Materials.levelOf policies schema.types).getD 0) ∧
              LookupFetch schema select missed uid row))))

/-- Every searchable row of the record returned by the actual complete `load` comes
    from a fetch of `LoadFetch`: `load` starts from the empty record, so no row is
    inherited from a cache. Normal termination and the output lookup are the only
    premises. Fetch states, closure rounds and the cascade entry remain existential
    witnesses; the statement asserts neither latest-fetch ordering, completeness of the
    acquisition, sufficient fuel, `Known.Consistent` nor agreement with the external DB. -/
theorem load_row_origin (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (uid : EntityUID) (row : Row) (hf : Cedar.Data.Map.find? out.rows uid = some row) :
    LoadFetch schema policies select principal generated action key values query w uid row := by
  have hempty : ¬ Cedar.Data.Map.find? Known.empty.rows uid = some row := by
    intro hx
    cases hx
  have fromLookup : ∀ (k : Known) (target : EntityUID) (ws wd : Void IO.RealWorld) (mid : Known),
      lookup schema select k target ws = .ok mid wd →
      Cedar.Data.Map.find? mid.rows uid = some row →
      Cedar.Data.Map.find? k.rows uid = some row ∨ LookupFetch schema select target uid row := by
    intro k target ws wd mid hl hm
    rcases lookup_row_origin schema select k target ws wd mid hl uid row hm with
      hk | ⟨hkey, command, reader, wr, we, result, hg, hs, he, hr⟩ | hmemb
    · exact .inl hk
    · exact .inr (.inl ⟨hkey, command, reader, ws, wr, we, result, hg, hs, he, hr⟩)
    · exact .inr (.inr hmemb)
  unfold load at h
  cases he : schema.effectOf action with
  | none =>
    simp only [he] at h
    change EST.Out.ok Known.empty w = EST.Out.ok out w' at h
    cases h
    exact absurd hf hempty
  | some effect =>
    simp only [he] at h
    refine ⟨effect, he, ?_⟩
    cases hk : effect.kind
    case list =>
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i fetched wf hl
        change EST.bind _ _ wf = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i base wb hb
          refine .inl ⟨rfl, fetched, wf, base, wb, hl, hb, ?_⟩
          rcases closeList_row_origin schema select principal generated action effect.table _ _ _
              base wb w' out h uid row hf with hm | source
          · rcases fromLookup fetched principal.uid wf wb base hb hm with hq | source
            · rcases loadTable_row_origin schema select Known.empty effect.table query.filters
                  w wf fetched hl uid row hq with hz | ⟨command, reader, wr, result, rows, hg, hs, hx, hr, hrow⟩
              · exact absurd hz hempty
              · exact .inl ⟨command, reader, w, wr, wf, result, rows, hg, hs, hx, hr, hrow⟩
            · exact .inr (.inl source)
          · exact .inr (.inr source)
        · cases h
      · cases h
    all_goals
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i base wb hb
        change EST.bind _ _ wb = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i target wt ht
          change EST.bind _ _ wt = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i integrity wi hi
            change EST.bind _ _ wi = .ok out w' at h
            unfold EST.bind at h
            split at h
            · rename_i closed wc hc
              refine .inr ⟨by simp, base, wb, target, wt, integrity, wi, closed, wc, hb, ht, hi, hc, ?_⟩
              rcases deletePlanFold_row_origin schema select principal generated _ _ closed wc w' out h
                  uid row hf with hm | source
              · rcases closeOp_row_origin schema select principal generated action _ _ _
                    integrity wi wc closed hc uid row hm with hq | source
                · rcases loadIntegrity_row_origin schema select target _ wt wi integrity hi
                      uid row hq with hz | source
                  · rcases fromLookup base _ wb wt target ht hz with hy | source
                    · rcases fromLookup Known.empty principal.uid w wb base hb hy with hv | source
                      · exact absurd hv hempty
                      · exact .inl source
                    · exact .inr (.inl source)
                  · exact .inr (.inr (.inl source))
                · exact .inr (.inr (.inr (.inl source)))
              · exact .inr (.inr (.inr (.inr source)))
            · cases h
          · cases h
        · cases h
      · cases h

/-! ## Provenance of the recorded filters and absent markers -/

/-- A successful core-generated SELECT for exactly `table` and `filters`: the generated
    command, the `select` call, the Reader extraction and the row decoding all succeeded.
    The IO states are existential witnesses of one such fetch; agreement of that fetch
    with the external DB is not asserted. -/
def FilterFetch (schema : Authz.Schema) (select : Select) (table : Table) (filters : List Filter) : Prop :=
  ∃ command reader ws wr we result rows,
    PostgresSql.selectFiltered schema table filters = .ok command ∧
    select command ws = .ok reader wr ∧
    PostgresResult.extract schema table reader wr = .ok result we ∧
    PostgresSnapshot.tableRows schema table result = .ok rows

/-- The ground on which `uid` is marked absent: its type is not a table of the schema, or
    the core-generated primary-key read of exactly `uid` succeeded and decoded to zero
    rows. The IO states are existential witnesses; that the external DB has no such row
    is not asserted. -/
def AbsentFetch (schema : Authz.Schema) (select : Select) (uid : EntityUID) : Prop :=
  isTable schema uid.ty = false ∨
  ∃ command reader ws wr we result,
    PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
    select command ws = .ok reader wr ∧
    PostgresResult.extract schema uid.ty reader wr = .ok result we ∧
    PostgresSnapshot.tableRows schema uid.ty result = .ok []

/-- Every recorded filter and absent marker of `out` is either already in `k` or has the
    corresponding successful fetch. Says nothing about the rows of either record. -/
structure MarkOrigin (schema : Authz.Schema) (select : Select) (k out : Known) : Prop where
  fetched : ∀ tf ∈ out.fetched, tf ∈ k.fetched ∨ FilterFetch schema select tf.1 tf.2
  absent : ∀ uid ∈ out.absent, uid ∈ k.absent ∨ AbsentFetch schema select uid

theorem MarkOrigin.refl (schema : Authz.Schema) (select : Select) (k : Known) :
    MarkOrigin schema select k k :=
  ⟨fun _ h => .inl h, fun _ h => .inl h⟩

theorem MarkOrigin.trans {schema : Authz.Schema} {select : Select} {a b c : Known}
    (hab : MarkOrigin schema select a b) (hbc : MarkOrigin schema select b c) :
    MarkOrigin schema select a c :=
  ⟨fun tf h => (hbc.fetched tf h).elim (hab.fetched tf) .inr,
   fun uid h => (hbc.absent uid h).elim (hab.absent uid) .inr⟩

/-- Every filter an actual table fetch newly records has a successful generated SELECT, extraction and decoding
    (`FilterFetch`, whose IO states are witnesses; that the filter is the fetch's own and was recorded in this call's
    branch, and that it adds no absent marker, is `loadTable_success`). -/
theorem loadTable_mark_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadTable schema select k table filters w = .ok out w') :
    MarkOrigin schema select k out := by
  rcases loadTable_success schema select k table filters w w' out h with
    ⟨_, rfl, _⟩ | ⟨_, command, reader, wm, result, rows, hg, hs, he, hr, rfl⟩
  · exact .refl schema select _
  · refine ⟨fun tf htf => ?_, fun uid hu => .inl hu⟩
    rcases List.mem_cons.mp htf with rfl | hk
    · exact .inr ⟨command, reader, w, wm, w', result, rows, hg, hs, he, hr⟩
    · exact .inl hk

/-- Mark provenance composes through any actual fold whose every successful step has it. -/
theorem foldlM_mark_origin {α : Type} (schema : Authz.Schema) (select : Select)
    (f : Known → α → IO Known)
    (hstep : ∀ k a w w' out, f k a w = .ok out w' → MarkOrigin schema select k out)
    (l : List α) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : l.foldlM f k w = .ok out w') : MarkOrigin schema select k out := by
  induction l generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl schema select _
  | cons a l ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      exact (hstep k a w wm mid hs).trans (ih mid wm h)
    · cases h

/-- Every absent marker and every filter an actual point lookup newly records has an origin (`MarkOrigin`: for a
    marker, a type that is not a table or a generated primary-key read that decoded to zero rows; for a filter, a
    generated SELECT that succeeded; the IO states are witnesses). That the marker is `uid` and the filters are its
    membership filters is `lookup_success` with `loadMemberships_success`. -/
theorem lookup_mark_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : lookup schema select k uid w = .ok out w') : MarkOrigin schema select k out := by
  rcases lookup_success schema select k uid w w' out h with
    ⟨_, rfl, _⟩ | ⟨_, ⟨hnt, rfl, _⟩ | ⟨_, mid, wm, hm, hp⟩⟩
  · exact .refl schema select _
  · refine ⟨fun _ htf => .inl htf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hk
    · exact .inr (.inl hnt)
    · exact .inl hk
  · have tail : MarkOrigin schema select mid out :=
      foldlM_mark_origin schema select
        (fun k (m : Nyxis.Materials.Membership) => loadTable schema select k m.table (m.filterOf uid))
        (fun k m w w' out hs => loadTable_mark_origin schema select k m.table (m.filterOf uid) w w' out hs)
        _ mid wm w' out hm
    refine MarkOrigin.trans ?_ tail
    rcases hp with ⟨_, rfl, _⟩ |
      ⟨_, command, reader, wn, result, rows, hg, hs, he, hr, ⟨rfl, rfl⟩ | ⟨row, _, rfl⟩⟩
    · exact .refl schema select _
    · refine ⟨fun _ htf => .inl htf, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hk
      · exact .inr (.inr ⟨command, reader, w, wn, wm, result, hg, hs, he, hr⟩)
      · exact .inl hk
    · exact ⟨fun _ htf => .inl htf, fun _ hu => .inl hu⟩

/-- Mark provenance through the actual bounded operation closure. -/
theorem closeOp_mark_origin (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation)
    (level fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeOp schema select principal generated action op level fuel k w = .ok out w') :
    MarkOrigin schema select k out := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl schema select _
  | succ fuel ih =>
    rw [closeOp.eq_2] at h
    cases hm : missing schema k principal generated action op level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .refl schema select _
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        exact (foldlM_mark_origin schema select (lookup schema select)
          (lookup_mark_origin schema select) _ k w wm mid hs).trans (ih mid wm h)
      · cases h

/-- Mark provenance through the actual bounded list closure. -/
theorem closeList_mark_origin (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (table : Table) (keys : List Key) (level fuel : Nat) (k : Known)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : closeList schema select principal generated action table keys level fuel k w = .ok out w') :
    MarkOrigin schema select k out := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl schema select _
  | succ fuel ih =>
    rw [closeList.eq_2] at h
    cases hm : missingList schema k principal generated action table keys level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .refl schema select _
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        exact (foldlM_mark_origin schema select (lookup schema select)
          (lookup_mark_origin schema select) _ k w wm mid hs).trans (ih mid wm h)
      · cases h

/-- Mark provenance through the actual uniqueness acquisition. -/
theorem loadUnique_mark_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadUnique schema select k op w = .ok out w') : MarkOrigin schema select k out :=
  foldlM_mark_origin schema select
    (fun k (tf : Table × List Filter) => loadTable schema select k tf.1 tf.2)
    (fun k tf w w' out hs => loadTable_mark_origin schema select k tf.1 tf.2 w w' out hs)
    _ k w w' out h

/-- Mark provenance through the actual reference acquisition. -/
theorem loadReferences_mark_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadReferences schema select k op w = .ok out w') : MarkOrigin schema select k out := by
  unfold loadReferences at h
  cases hr : op.newRow k.rows with
  | none =>
    simp only [hr] at h
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl schema select _
  | some proposed =>
    rcases proposed with ⟨t, proposedKey, new⟩
    simp only [hr] at h
    refine foldlM_mark_origin schema select _ ?_ _ k w w' out h
    intro k o w w' out hs
    cases o with
    | none =>
      change EST.Out.ok k w = EST.Out.ok out w' at hs
      cases hs
      exact .refl schema select _
    | some uid => exact lookup_mark_origin schema select k uid w w' out hs

/-- Mark provenance through one actual inner cascade body. -/
theorem cascadeReference_mark_origin (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (r : Reference) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : ForInStep (Known × List (Table × Key)))
    (h : cascadeReference schema select uid r s w = .ok out w') :
    ∃ s', out = .yield s' ∧ MarkOrigin schema select s.1 s'.1 := by
  unfold cascadeReference at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i mid wm hs
    have origin := loadTable_mark_origin schema select s.1 r.table
      (Reference.filterOf r.column uid) w wm mid hs
    cases hd : r.onDelete <;> simp only [hd] at h <;> cases h
    all_goals exact ⟨_, rfl, origin⟩
  · cases h

/-- Mark provenance composes through any actual for-loop over records paired with a
    frontier, when every successful body yields and has it. -/
theorem forIn_mark_origin {α : Type} (schema : Authz.Schema) (select : Select)
    (f : α → Known × List (Table × Key) → IO (ForInStep (Known × List (Table × Key))))
    (hstep : ∀ a s w w' step, f a s w = .ok step w' →
      ∃ s', step = .yield s' ∧ MarkOrigin schema select s.1 s'.1)
    (l : List α) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known × List (Table × Key))
    (h : (forIn l s f : IO _) w = .ok out w') : MarkOrigin schema select s.1 out.1 := by
  induction l generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.ok out w' at h
    cases h
    exact .refl schema select _
  | cons a l ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      rcases hstep a s w wm step hs with ⟨mid, rfl, origin⟩
      exact origin.trans (ih mid wm h)
    · cases h

/-- Mark provenance through one actual outer cascade body. -/
theorem cascadeFrontier_mark_origin (schema : Authz.Schema) (select : Select)
    (entry : Table × Key) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : ForInStep (Known × List (Table × Key)))
    (h : cascadeFrontier schema select entry s w = .ok out w') :
    ∃ s', out = .yield s' ∧ MarkOrigin schema select s.1 s'.1 := by
  unfold cascadeFrontier at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i mid wr hi
    change EST.Out.ok (.yield mid) wr = EST.Out.ok out w' at h
    cases h
    exact ⟨mid, rfl, forIn_mark_origin schema select _
      (cascadeReference_mark_origin schema select ⟨entry.1, entry.2⟩) _ s w w' mid hi⟩
  · cases h

/-- Mark provenance through the actual bounded cascade acquisition. -/
theorem loadCascade_mark_origin (schema : Authz.Schema) (select : Select)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known)
    (h : loadCascade schema select fuel k frontier w = .ok out w') :
    MarkOrigin schema select k out := by
  induction fuel generalizing k frontier w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl schema select _
  | succ fuel ih =>
    rw [loadCascade.eq_2] at h
    change (do
      let s ← forIn frontier (k, []) (cascadeFrontier schema select)
      if s.2.isEmpty then pure s.1 else loadCascade schema select fuel s.1 s.2 : IO Known) w = .ok out w' at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      have round : MarkOrigin schema select k mid.1 :=
        forIn_mark_origin schema select (cascadeFrontier schema select)
          (cascadeFrontier_mark_origin schema select) frontier (k, []) w wm mid hs
      cases hn : mid.2.isEmpty with
      | true =>
        simp only [hn, ite_true] at h
        change EST.Out.ok mid.1 wm = EST.Out.ok out w' at h
        cases h
        exact round
      | false =>
        simp only [hn, Bool.false_eq_true, ite_false] at h
        exact round.trans (ih mid.1 mid.2 wm h)
    · cases h

/-- Mark provenance through the actual integrity acquisition (uniqueness, references and,
    for a delete, the cascade), composed along the actual binds. -/
theorem loadIntegrity_mark_origin (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadIntegrity schema select k op w = .ok out w') : MarkOrigin schema select k out := by
  unfold loadIntegrity at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i unique wu hu
    change EST.bind _ _ wu = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i references wr hr
      have upto : MarkOrigin schema select k references :=
        (loadUnique_mark_origin schema select k op w wu unique hu).trans
          (loadReferences_mark_origin schema select unique op wu wr references hr)
      cases op with
      | delete t deleted =>
        exact upto.trans (loadCascade_mark_origin schema select (Authz.cascadeFuel schema)
          references [(t, deleted)] wr w' out h)
      | read t target | insert t target new | update t target new =>
        change EST.Out.ok references wr = EST.Out.ok out w' at h
        cases h
        exact upto
    · cases h
  · cases h

/-- Mark provenance through the actual deletion-plan fold. -/
theorem deletePlanFold_mark_origin (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (level : Nat)
    (entries : List (EntityUID × Table × Key)) (k : Known)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : (entries.foldlM (fun k e =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k) k : IO Known) w = .ok out w') :
    MarkOrigin schema select k out :=
  foldlM_mark_origin schema select
    (fun k (e : EntityUID × Table × Key) =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k)
    (fun k e w w' out hs => closeOp_mark_origin schema select principal generated e.1
      (.delete e.2.1 e.2.2) level (level + 1) k w w' out hs)
    entries k w w' out h

/-- Every filter recorded in the record returned by the actual complete `load` has a
    successful core-generated SELECT for exactly that table and those filters, and every
    entity it marks absent is of a non-table type or has a successful core-generated
    primary-key read of exactly that entity that decoded to zero rows. `load` starts from
    the empty record, so no mark is inherited from a cache. Normal termination is the
    only premise. Fetch states remain existential witnesses; the statement does not name
    the declared effect that requested a filter, and asserts neither that the decoded rows
    of that SELECT are still the rows searchable in the record, latest-fetch ordering,
    completeness of the acquisition, `Known.Consistent` nor agreement with the external DB. -/
theorem load_mark_origin (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : load schema policies select principal generated action key values query w = .ok out w') :
    (∀ tf ∈ out.fetched, FilterFetch schema select tf.1 tf.2) ∧
    (∀ uid ∈ out.absent, AbsentFetch schema select uid) := by
  suffices origin : MarkOrigin schema select Known.empty out by
    refine ⟨fun tf htf => ?_, fun uid hu => ?_⟩
    · rcases origin.fetched tf htf with hk | hf
      · cases hk
      · exact hf
    · rcases origin.absent uid hu with hk | hf
      · cases hk
      · exact hf
  unfold load at h
  cases he : schema.effectOf action with
  | none =>
    simp only [he] at h
    change EST.Out.ok Known.empty w = EST.Out.ok out w' at h
    cases h
    exact .refl schema select _
  | some effect =>
    simp only [he] at h
    cases hk : effect.kind
    case list =>
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i fetched wf hl
        change EST.bind _ _ wf = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i base wb hb
          exact ((loadTable_mark_origin schema select Known.empty effect.table query.filters
              w wf fetched hl).trans
            (lookup_mark_origin schema select fetched principal.uid wf wb base hb)).trans
            (closeList_mark_origin schema select principal generated action effect.table _ _ _
              base wb w' out h)
        · cases h
      · cases h
    all_goals
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i base wb hb
        change EST.bind _ _ wb = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i target wt ht
          change EST.bind _ _ wt = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i integrity wi hi
            change EST.bind _ _ wi = .ok out w' at h
            unfold EST.bind at h
            split at h
            · rename_i closed wc hc
              exact ((((lookup_mark_origin schema select Known.empty principal.uid w wb base hb).trans
                (lookup_mark_origin schema select base _ wb wt target ht)).trans
                (loadIntegrity_mark_origin schema select target _ wt wi integrity hi)).trans
                (closeOp_mark_origin schema select principal generated action _ _ _
                  integrity wi wc closed hc)).trans
                (deletePlanFold_mark_origin schema select principal generated _ _ closed wc w' out h)
            · cases h
          · cases h
        · cases h
      · cases h

/-! ## Records only grow

No fetch discards an answer: a row that is searchable stays searchable (its value may be replaced by a later fetch of
the same key), an absent marker and a recorded filter stay, and the rows stay a canonical map. Normal termination is
the only premise; neither `ReadsSnapshot` nor any property of `select` is used. The theorems say nothing about the
values of the rows, so they do not state that a closure established by an earlier fetch is kept by a later one. -/

/-- `out` keeps every answer of `k`: searchable rows stay searchable (not necessarily with the same value), absent
    markers and recorded filters stay, and canonical rows stay canonical. -/
structure Grows (k out : Known) : Prop where
  rows : ∀ uid, (Cedar.Data.Map.find? k.rows uid).isSome = true → (Cedar.Data.Map.find? out.rows uid).isSome = true
  absent : ∀ uid ∈ k.absent, uid ∈ out.absent
  fetched : ∀ tf ∈ k.fetched, tf ∈ out.fetched
  wellFormed : k.rows.wellFormed = true → out.rows.wellFormed = true

theorem Grows.refl (k : Known) : Grows k k :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h⟩

theorem Grows.trans {a b c : Known} (hab : Grows a b) (hbc : Grows b c) : Grows a c :=
  ⟨fun uid h => hbc.rows uid (hab.rows uid h), fun uid h => hbc.absent uid (hab.absent uid h),
   fun tf h => hbc.fetched tf (hab.fetched tf h), fun h => hbc.wellFormed (hab.wellFormed h)⟩

/-- Whether a row's presence is known is kept. -/
theorem Grows.decided {k out : Known} (h : Grows k out) {uid : EntityUID} (hd : k.decided uid = true) :
    out.decided uid = true := by
  simp only [Known.decided, Bool.or_eq_true, List.contains_iff_mem] at hd ⊢
  exact hd.elim (fun hr => .inl (h.rows uid hr)) (fun ha => .inr (h.absent uid ha))

/-- The record of fetched membership rows is kept. -/
theorem Grows.coversMemberships {k out : Known} (h : Grows k out) (mc : Nyxis.Materials.MembershipColumns)
    {uid : EntityUID} (hm : k.coversMemberships mc uid = true) : out.coversMemberships mc uid = true := by
  simp only [Known.coversMemberships, List.all_eq_true, List.contains_iff_mem] at hm ⊢
  exact fun m hmem => h.fetched _ (hm m hmem)

/-- An entity that is answered stays answered. -/
theorem Grows.knows {k out : Known} (h : Grows k out) (ts : Cedar.Validation.Schema)
    (mc : Nyxis.Materials.MembershipColumns) {uid : EntityUID} (hk : k.knows ts mc uid = true) :
    out.knows ts mc uid = true := by
  simp only [Known.knows, Bool.or_eq_true, Bool.and_eq_true] at hk ⊢
  exact hk.elim .inl (fun hd => .inr ⟨h.decided hd.1, h.coversMemberships mc hd.2⟩)

/-- An actual table fetch keeps every answer: the decoded rows are laid over the rows already in the record. -/
theorem loadTable_grows (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadTable schema select k table filters w = .ok out w') : Grows k out := by
  rcases loadTable_success schema select k table filters w w' out h with
    ⟨_, rfl, _⟩ | ⟨_, command, reader, wm, result, rows, hg, hs, he, hr, rfl⟩
  · exact .refl _
  · refine ⟨fun uid hu => ?_, fun _ hu => hu, fun _ htf => List.mem_cons_of_mem _ htf, fun _ => ?_⟩
    · show (Cedar.Data.Map.find? (Cedar.Data.Map.make (rows ++ k.rows.toList)) uid).isSome = true
      rw [Cedar.Data.Map.make_find?_eq_list_find?, List.find?_append]
      cases hf : rows.find? (fun entry => entry.1 == uid) with
      | some entry => rfl
      | none =>
        rw [Nyxis.Materials.map_find?_eq_list_find?] at hu
        simpa using hu
    · exact Cedar.Data.Map.wellFormed_correct.mpr (Cedar.Data.Map.make_wf _)

/-- Growth composes through any actual fold whose every successful step has it. -/
theorem foldlM_grows {α : Type}
    (f : Known → α → IO Known)
    (hstep : ∀ k a w w' out, f k a w = .ok out w' → Grows k out)
    (l : List α) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : l.foldlM f k w = .ok out w') : Grows k out := by
  induction l generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _
  | cons a l ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      exact (hstep k a w wm mid hs).trans (ih mid wm h)
    · cases h

/-- An actual point lookup keeps every answer. -/
theorem lookup_grows (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : lookup schema select k uid w = .ok out w') : Grows k out := by
  rcases lookup_success schema select k uid w w' out h with
    ⟨_, rfl, _⟩ | ⟨_, ⟨_, rfl, _⟩ | ⟨_, mid, wm, hm, hp⟩⟩
  · exact .refl _
  · exact ⟨fun _ hu => hu, fun _ hu => List.mem_cons_of_mem _ hu, fun _ htf => htf, fun hwf => hwf⟩
  · have tail : Grows mid out :=
      foldlM_grows
        (fun k (m : Nyxis.Materials.Membership) => loadTable schema select k m.table (m.filterOf uid))
        (fun k m w w' out hs => loadTable_grows schema select k m.table (m.filterOf uid) w w' out hs)
        _ mid wm w' out hm
    refine Grows.trans ?_ tail
    rcases hp with ⟨_, rfl, _⟩ |
      ⟨_, command, reader, wn, result, rows, hg, hs, he, hr, ⟨rfl, rfl⟩ | ⟨row, _, rfl⟩⟩
    · exact .refl _
    · exact ⟨fun _ hu => hu, fun _ hu => List.mem_cons_of_mem _ hu, fun _ htf => htf, fun hwf => hwf⟩
    · refine ⟨fun u hu => ?_, fun _ hu => hu, fun _ htf => htf, fun _ => ?_⟩
      · show (Cedar.Data.Map.find? (k.rows.put uid.ty uid.eid row) u).isSome = true
        rw [Nyxis.Materials.find?_put]
        split
        · rfl
        · exact hu
      · exact Cedar.Data.Map.wellFormed_correct.mpr (Nyxis.Db.Store.put_wf _ _ _ _)


/-- Growth through the actual bounded operation closure. -/
theorem closeOp_grows (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation)
    (level fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeOp schema select principal generated action op level fuel k w = .ok out w') :
    Grows k out := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _
  | succ fuel ih =>
    rw [closeOp.eq_2] at h
    cases hm : missing schema k principal generated action op level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .refl _
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        exact (foldlM_grows (lookup schema select)
          (lookup_grows schema select) _ k w wm mid hs).trans (ih mid wm h)
      · cases h

/-- Growth through the actual bounded list closure. -/
theorem closeList_grows (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (table : Table) (keys : List Key) (level fuel : Nat) (k : Known)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : closeList schema select principal generated action table keys level fuel k w = .ok out w') :
    Grows k out := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _
  | succ fuel ih =>
    rw [closeList.eq_2] at h
    cases hm : missingList schema k principal generated action table keys level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .refl _
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        exact (foldlM_grows (lookup schema select)
          (lookup_grows schema select) _ k w wm mid hs).trans (ih mid wm h)
      · cases h

/-- Growth through the actual uniqueness acquisition. -/
theorem loadUnique_grows (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadUnique schema select k op w = .ok out w') : Grows k out :=
  foldlM_grows
    (fun k (tf : Table × List Filter) => loadTable schema select k tf.1 tf.2)
    (fun k tf w w' out hs => loadTable_grows schema select k tf.1 tf.2 w w' out hs)
    _ k w w' out h

/-- Growth through the actual reference acquisition. -/
theorem loadReferences_grows (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadReferences schema select k op w = .ok out w') : Grows k out := by
  unfold loadReferences at h
  cases hr : op.newRow k.rows with
  | none =>
    simp only [hr] at h
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _
  | some proposed =>
    rcases proposed with ⟨t, proposedKey, new⟩
    simp only [hr] at h
    refine foldlM_grows _ ?_ _ k w w' out h
    intro k o w w' out hs
    cases o with
    | none =>
      change EST.Out.ok k w = EST.Out.ok out w' at hs
      cases hs
      exact .refl _
    | some uid => exact lookup_grows schema select k uid w w' out hs

/-- Growth through one actual inner cascade body. -/
theorem cascadeReference_grows (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (r : Reference) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : ForInStep (Known × List (Table × Key)))
    (h : cascadeReference schema select uid r s w = .ok out w') :
    ∃ s', out = .yield s' ∧ Grows s.1 s'.1 := by
  unfold cascadeReference at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i mid wm hs
    have grows := loadTable_grows schema select s.1 r.table
      (Reference.filterOf r.column uid) w wm mid hs
    cases hd : r.onDelete <;> simp only [hd] at h <;> cases h
    all_goals exact ⟨_, rfl, grows⟩
  · cases h

/-- Growth composes through any actual for-loop over records paired with a
    frontier, when every successful body yields and has it. -/
theorem forIn_grows {α : Type}
    (f : α → Known × List (Table × Key) → IO (ForInStep (Known × List (Table × Key))))
    (hstep : ∀ a s w w' step, f a s w = .ok step w' →
      ∃ s', step = .yield s' ∧ Grows s.1 s'.1)
    (l : List α) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known × List (Table × Key))
    (h : (forIn l s f : IO _) w = .ok out w') : Grows s.1 out.1 := by
  induction l generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.ok out w' at h
    cases h
    exact .refl _
  | cons a l ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      rcases hstep a s w wm step hs with ⟨mid, rfl, grows⟩
      exact grows.trans (ih mid wm h)
    · cases h

/-- Growth through one actual outer cascade body. -/
theorem cascadeFrontier_grows (schema : Authz.Schema) (select : Select)
    (entry : Table × Key) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : ForInStep (Known × List (Table × Key)))
    (h : cascadeFrontier schema select entry s w = .ok out w') :
    ∃ s', out = .yield s' ∧ Grows s.1 s'.1 := by
  unfold cascadeFrontier at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i mid wr hi
    change EST.Out.ok (.yield mid) wr = EST.Out.ok out w' at h
    cases h
    exact ⟨mid, rfl, forIn_grows _
      (cascadeReference_grows schema select ⟨entry.1, entry.2⟩) _ s w w' mid hi⟩
  · cases h

/-- Growth through the actual bounded cascade acquisition. -/
theorem loadCascade_grows (schema : Authz.Schema) (select : Select)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known)
    (h : loadCascade schema select fuel k frontier w = .ok out w') :
    Grows k out := by
  induction fuel generalizing k frontier w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _
  | succ fuel ih =>
    rw [loadCascade.eq_2] at h
    change (do
      let s ← forIn frontier (k, []) (cascadeFrontier schema select)
      if s.2.isEmpty then pure s.1 else loadCascade schema select fuel s.1 s.2 : IO Known) w = .ok out w' at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      have round : Grows k mid.1 :=
        forIn_grows (cascadeFrontier schema select)
          (cascadeFrontier_grows schema select) frontier (k, []) w wm mid hs
      cases hn : mid.2.isEmpty with
      | true =>
        simp only [hn, ite_true] at h
        change EST.Out.ok mid.1 wm = EST.Out.ok out w' at h
        cases h
        exact round
      | false =>
        simp only [hn, Bool.false_eq_true, ite_false] at h
        exact round.trans (ih mid.1 mid.2 wm h)
    · cases h

/-- Growth through the actual integrity acquisition (uniqueness, references and,
    for a delete, the cascade), composed along the actual binds. -/
theorem loadIntegrity_grows (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadIntegrity schema select k op w = .ok out w') : Grows k out := by
  unfold loadIntegrity at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i unique wu hu
    change EST.bind _ _ wu = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i references wr hr
      have upto : Grows k references :=
        (loadUnique_grows schema select k op w wu unique hu).trans
          (loadReferences_grows schema select unique op wu wr references hr)
      cases op with
      | delete t deleted =>
        exact upto.trans (loadCascade_grows schema select (Authz.cascadeFuel schema)
          references [(t, deleted)] wr w' out h)
      | read t target | insert t target new | update t target new =>
        change EST.Out.ok references wr = EST.Out.ok out w' at h
        cases h
        exact upto
    · cases h
  · cases h

/-- Growth through the actual deletion-plan fold. -/
theorem deletePlanFold_grows (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (level : Nat)
    (entries : List (EntityUID × Table × Key)) (k : Known)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : (entries.foldlM (fun k e =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k) k : IO Known) w = .ok out w') :
    Grows k out :=
  foldlM_grows
    (fun k (e : EntityUID × Table × Key) =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k)
    (fun k e w w' out hs => closeOp_grows schema select principal generated e.1
      (.delete e.2.1 e.2.2) level (level + 1) k w w' out hs)
    entries k w w' out h


/-- After the actual membership fetch of `uid`, every declared membership filter of its type is recorded. -/
theorem loadMemberships_covers (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadMemberships schema select k uid w = .ok out w') :
    out.coversMemberships schema.memberships uid = true := by
  unfold loadMemberships at h
  simp only [Known.coversMemberships, List.all_eq_true]
  generalize (schema.memberships.lookup uid.ty).getD [] = ms at h ⊢
  induction ms generalizing k w with
  | nil => intro m hm; cases hm
  | cons m ms ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      intro m' hm'
      rcases List.mem_cons.mp hm' with rfl | htail
      · have hrec := loadTable_recorded schema select k m'.table (m'.filterOf uid) w wm mid hs
        have tail : Grows mid out :=
          foldlM_grows
            (fun k (m : Nyxis.Materials.Membership) => loadTable schema select k m.table (m.filterOf uid))
            (fun k m w w' out hs => loadTable_grows schema select k m.table (m.filterOf uid) w w' out hs)
            _ mid wm w' out h
        exact List.contains_iff_mem.mpr (tail.fetched _ (List.contains_iff_mem.mp hrec))
      · exact ih mid wm h m' htail
    · cases h

/-- After an actual point lookup of an entity whose type the type environment declares, the record knows whether
    its row exists. -/
theorem lookup_decided (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : lookup schema select k uid w = .ok out w')
    (hty : (schema.types.ets.find? uid.ty).isSome = true) : out.decided uid = true := by
  rcases lookup_success schema select k uid w w' out h with
    ⟨hk, rfl, _⟩ | ⟨_, ⟨_, rfl, _⟩ | ⟨_, mid, wm, hm, hp⟩⟩
  · simp only [Known.knows, hty, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
    exact hk.1
  · simp [Known.decided]
  · have tail : Grows mid out :=
      foldlM_grows
        (fun k (m : Nyxis.Materials.Membership) => loadTable schema select k m.table (m.filterOf uid))
        (fun k m w w' out hs => loadTable_grows schema select k m.table (m.filterOf uid) w w' out hs)
        _ mid wm w' out hm
    apply tail.decided
    rcases hp with ⟨hd, rfl, _⟩ |
      ⟨_, command, reader, wn, result, rows, hg, hs, he, hr, ⟨rfl, rfl⟩ | ⟨row, _, rfl⟩⟩
    · exact hd
    · simp [Known.decided]
    · simp [Known.decided, Nyxis.Materials.find?_put]

/-- After an actual point lookup of an entity whose type is a table of the schema, the record has an answer for it:
    whether its row exists is known and its membership rows are recorded as fetched. -/
theorem lookup_knows (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : lookup schema select k uid w = .ok out w')
    (ht : isTable schema uid.ty = true) : out.knows schema.types schema.memberships uid = true := by
  rcases lookup_success schema select k uid w w' out h with
    ⟨hk, rfl, _⟩ | ⟨_, ⟨hnt, _, _⟩ | ⟨_, mid, wm, hm, hp⟩⟩
  · exact hk
  · rw [ht] at hnt; cases hnt
  · have tail : Grows mid out :=
      foldlM_grows
        (fun k (m : Nyxis.Materials.Membership) => loadTable schema select k m.table (m.filterOf uid))
        (fun k m w w' out hs => loadTable_grows schema select k m.table (m.filterOf uid) w w' out hs)
        _ mid wm w' out hm
    have hd : out.decided uid = true := by
      apply tail.decided
      rcases hp with ⟨hd, rfl, _⟩ |
        ⟨_, command, reader, wn, result, rows, hg, hs, he, hr, ⟨rfl, rfl⟩ | ⟨row, _, rfl⟩⟩
      · exact hd
      · simp [Known.decided]
      · simp [Known.decided, Nyxis.Materials.find?_put]
    simp only [Known.knows, Bool.or_eq_true, Bool.and_eq_true]
    exact .inr ⟨hd, loadMemberships_covers schema select mid uid wm w' out hm⟩

/-- **The stages of the actual `load` that later fetches only extend.** A normally terminating `load` for a list
    first fetches the target table through the query's filters, and the returned record keeps every answer of that
    fetch; for any other declared effect it first looks up the principal and then the target of the operation, and
    the returned record keeps every answer of those lookups. -/
theorem load_stages (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : load schema policies select principal generated action key values query w = .ok out w') :
    (schema.effectOf action = none ∧ out = Known.empty) ∨
    ∃ effect, schema.effectOf action = some effect ∧
      ((effect.kind = .list ∧ ∃ fetched wf,
          loadTable schema select Known.empty effect.table query.filters w = .ok fetched wf ∧ Grows fetched out) ∨
       (effect.kind ≠ .list ∧ ∃ base wb target wt,
          lookup schema select Known.empty principal.uid w = .ok base wb ∧
          lookup schema select base (Operation.ofEffect effect key values).target wb = .ok target wt ∧
          Grows target out)) := by
  unfold load at h
  cases he : schema.effectOf action with
  | none =>
    simp only [he] at h
    change EST.Out.ok Known.empty w = EST.Out.ok out w' at h
    cases h
    exact .inl ⟨rfl, rfl⟩
  | some effect =>
    simp only [he] at h
    refine .inr ⟨effect, rfl, ?_⟩
    cases hk : effect.kind
    case list =>
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i fetched wf hl
        change EST.bind _ _ wf = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i base wb hb
          exact .inl ⟨rfl, fetched, wf, hl,
            (lookup_grows schema select fetched principal.uid wf wb base hb).trans
              (closeList_grows schema select principal generated action effect.table _ _ _
                base wb w' out h)⟩
        · cases h
      · cases h
    all_goals
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i base wb hb
        change EST.bind _ _ wb = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i target wt ht
          change EST.bind _ _ wt = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i integrity wi hi
            change EST.bind _ _ wi = .ok out w' at h
            unfold EST.bind at h
            split at h
            · rename_i closed wc hc
              exact .inr ⟨by simp, base, wb, target, wt, hb, ht,
                ((loadIntegrity_grows schema select target _ wt wi integrity hi).trans
                  (closeOp_grows schema select principal generated action _ _ _
                    integrity wi wc closed hc)).trans
                  (deletePlanFold_grows schema select principal generated _ _ closed wc w' out h)⟩
            · cases h
          · cases h
        · cases h
      · cases h

/-- The record returned by the actual `load` has canonical rows (the first half of `Authz.coversFilters`). -/
theorem load_rows_wellFormed (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : load schema policies select principal generated action key values query w = .ok out w') :
    out.rows.wellFormed = true := by
  have hempty : Known.empty.rows.wellFormed = true :=
    Cedar.Data.Map.wellFormed_correct.mpr Cedar.Data.Map.wf_empty
  rcases load_stages schema policies select principal generated action key values query w w' out h with
    ⟨_, rfl⟩ | ⟨effect, _, ⟨_, fetched, wf, hl, hg⟩ | ⟨_, base, wb, target, wt, hb, ht, hg⟩⟩
  · exact hempty
  · exact hg.wellFormed ((loadTable_grows schema select _ _ _ w wf fetched hl).wellFormed hempty)
  · exact hg.wellFormed ((lookup_grows schema select _ _ wb wt target ht).wellFormed
      ((lookup_grows schema select _ _ w wb base hb).wellFormed hempty))

/-- **The filter check passes for lists and external effects.** If the actual `load` terminates normally for an
    action whose declared effect is a list or an external effect (or that has no declared effect), the returned
    record passes the run-time check `Authz.coversFilters`: its rows are canonical and, for a list, the filter of
    the query on the target table is recorded as fetched. Normal termination is the only premise about the fetch. The
    effects with
    a constraint check (read, insert, update, delete) are not covered: their filters are computed from the rows of
    the returned record. -/
theorem load_coversFilters (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (hkind : ∀ effect, schema.effectOf action = some effect →
      effect.kind = .list ∨ effect.kind.isExternal = true) :
    Authz.coversFilters schema out action key values query = true := by
  have hwf := load_rows_wellFormed schema policies select principal generated action key values query w w' out h
  unfold Authz.coversFilters Authz.rowFilters
  rw [hwf, Bool.true_and]
  rcases load_stages schema policies select principal generated action key values query w w' out h with
    ⟨he, _⟩ | ⟨effect, he, hstage⟩
  · simp [he]
  · rcases hkind effect he with hl | hx
    · rcases hstage with ⟨_, fetched, wf, hload, hg⟩ | ⟨hnl, _⟩
      · have hrec := loadTable_recorded schema select _ _ _ w wf fetched hload
        have := hg.fetched _ (List.contains_iff_mem.mp hrec)
        simp [he, hl, this]
      · exact absurd hl hnl
    · cases hk : effect.kind <;> simp [hk, EffectKind.isExternal] at hx <;> simp [he, hk]

/-- **The target row stays answered.** If the actual `load` terminates normally for an action whose declared effect
    is not a list, and the type of the operation's target is declared in the type environment, the returned record
    knows whether the target row exists (the first conjunct of `Authz.coversOp` for that operation). -/
theorem load_target_decided (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind ≠ .list)
    (hty : (schema.types.ets.find? (Operation.ofEffect effect key values).target.ty).isSome = true) :
    out.decided (Operation.ofEffect effect key values).target = true := by
  rcases load_stages schema policies select principal generated action key values query w w' out h with
    ⟨hn, _⟩ | ⟨effect', he', ⟨hl, _⟩ | ⟨_, base, wb, target, wt, hb, ht, hg⟩⟩
  · rw [he] at hn; cases hn
  · rw [he] at he'; cases he'; exact absurd hl hk
  · rw [he] at he'; cases he'
    exact hg.decided (lookup_decided schema select base _ wb wt target ht hty)

/-! ## Consistency of the assembled record with one snapshot -/

/-- The premise under which the `select` boundary reads one snapshot `full` while the world
    satisfies `W` (for example: inside one transaction, before its next write). `tables`:
    `full` holds rows of declared tables only. `filtered`: a successful core-generated
    filtered SELECT, issued in a world satisfying `W`, decodes to exactly the rows of that
    table in `full` that match the filters, and the world after it still satisfies `W`.
    `point`: the same for the generated primary-key read of one entity. This is a statement
    about the external DB behind `select` and about the core's `extract` and `tableRows` applied to
    its answer; `ReadsCells` states it on the cells alone (`ReadsCells.readsSnapshot`). It is a
    premise here and is not proved. -/
structure ReadsSnapshot (schema : Authz.Schema) (select : Select) (full : Store)
    (W : Void IO.RealWorld → Prop) : Prop where
  tables : ∀ uid : EntityUID, isTable schema uid.ty = false → Cedar.Data.Map.find? full uid = none
  filtered : ∀ (table : Table) (filters : List Filter) command w reader wr result w' rows,
    W w →
    PostgresSql.selectFiltered schema table filters = .ok command →
    select command w = .ok reader wr →
    PostgresResult.extract schema table reader wr = .ok result w' →
    PostgresSnapshot.tableRows schema table result = .ok rows →
    W w' ∧ ∀ (uid : EntityUID) (row : Row), (uid, row) ∈ rows ↔
      (uid.ty = table ∧ Cedar.Data.Map.find? full uid = some row ∧ Filter.matchesAll filters row = true)
  point : ∀ (uid : EntityUID) command w reader wr result w' rows,
    W w →
    PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
    select command w = .ok reader wr →
    PostgresResult.extract schema uid.ty reader wr = .ok result w' →
    PostgresSnapshot.tableRows schema uid.ty result = .ok rows →
    W w' ∧ ∀ (u : EntityUID) (row : Row), (u, row) ∈ rows ↔
      (u = uid ∧ Cedar.Data.Map.find? full uid = some row)

/-- `ReadsSnapshot` restated on the cells the Reader returned instead of on the rows the core's own code makes of them
    (it implies `ReadsSnapshot` and asks somewhat more; see the end of this comment). `filtered`: when the Reader that `select` returned for a core-generated filtered SELECT, issued
    in a world satisfying `W`, answers the status, the two counts (`PostgresResult.Counted`), the metadata of every
    projected column (`PostgresResult.Metadata`) and every cell (`PostgresResult.Rows`) in consecutive IO states, the
    world after the last read still satisfies `W`, and the pairs of an entity and a row that the fetched cells denote
    (`PostgresSnapshot.CellRows`: the first cell as the key, the other cells through the real `PostgresValue.decode`)
    are exactly the rows of that table in `full` that match the filters. `point`: the same for the generated
    primary-key read of one entity. Neither field mentions `PostgresResult.extract` or `PostgresSnapshot.tableRows`:
    the core's extraction loop, its check of the projection and its checks of the keys (no NUL, no duplicate) are not
    part of this premise. It is asked only of answers whose status is tuplesOk, whose row count is not negative,
    whose column count is the number of projected columns, and whose projected columns have the expected names, text
    format and type OIDs (`Counted`, `Metadata`; the cells through `Rows` / `Cell`). What it still holds besides
    PostgreSQL and the Reader behind `select` is what the decoder returns for the text of a cell, together with the
    core's pairing of the cells with the schema's columns and `Map.make` over them (`CellRow`), and the model's
    `Filter.matchesAll` as the meaning of the SQL filter. It is a premise and is not proved; `ReadsCells.readsSnapshot` derives `ReadsSnapshot` from it,
    and the converse is not proved. It asks more than `ReadsSnapshot` in one way: it asks both conclusions (`W` of
    the world after the cell reads, and which rows the cells denote) whether or not `tableRows` would accept the
    cells, where `ReadsSnapshot` asks them only when `extract` succeeds. So it also states, of answers the core
    refuses, that the fetched rows with a non-NULL key whose cells all decode still denote exactly the matching rows
    of the snapshot, whatever other fetched rows the answer holds (a NULL key, a cell that does not decode); that
    such a row whose key holds a NUL denotes a row of the snapshot under that key; and that two such rows with one
    key denote the same row. -/
structure ReadsCells (schema : Authz.Schema) (select : Select) (full : Store)
    (W : Void IO.RealWorld → Prop) : Prop where
  tables : ∀ uid : EntityUID, isTable schema uid.ty = false → Cedar.Data.Map.find? full uid = none
  filtered : ∀ (table : Table) (filters : List Filter) command w reader wr columns count w3 w4 fetched w',
    W w →
    PostgresSql.selectFiltered schema table filters = .ok command →
    select command w = .ok reader wr →
    schema.tables.find? (fun entry => entry.1 == table) = some (table, columns) →
    PostgresResult.Counted reader columns count wr w3 →
    PostgresResult.Metadata reader ("_nyxis_id" :: columns).zipIdx w3 w4 →
    PostgresResult.Rows reader (List.range ("_nyxis_id" :: columns).length) (List.range count.toNat) fetched w4 w' →
    W w' ∧ ∀ (uid : EntityUID) (row : Row), PostgresSnapshot.CellRows table columns fetched uid row ↔
      (uid.ty = table ∧ Cedar.Data.Map.find? full uid = some row ∧ Filter.matchesAll filters row = true)
  point : ∀ (uid : EntityUID) command w reader wr columns count w3 w4 fetched w',
    W w →
    PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
    select command w = .ok reader wr →
    schema.tables.find? (fun entry => entry.1 == uid.ty) = some (uid.ty, columns) →
    PostgresResult.Counted reader columns count wr w3 →
    PostgresResult.Metadata reader ("_nyxis_id" :: columns).zipIdx w3 w4 →
    PostgresResult.Rows reader (List.range ("_nyxis_id" :: columns).length) (List.range count.toNat) fetched w4 w' →
    W w' ∧ ∀ (u : EntityUID) (row : Row), PostgresSnapshot.CellRows uid.ty columns fetched u row ↔
      (u = uid ∧ Cedar.Data.Map.find? full uid = some row)

/-- **The premise on the cells gives the premise on the rows.** `ReadsSnapshot` follows from `ReadsCells`: a
    successful real `PostgresResult.extract` made exactly the Reader calls `ReadsCells` speaks of
    (`PostgresResult.extract_extracted`), and the rows a successful real `PostgresSnapshot.tableRows` returns are the
    rows the fetched cells denote (`PostgresSnapshot.tableRows_mem_iff`). So every theorem of this file that takes
    `ReadsSnapshot` holds under `ReadsCells`. Not stated: that `ReadsCells` holds of any `select`; the converse. -/
theorem ReadsCells.readsSnapshot {schema : Authz.Schema} {select : Select} {full : Store}
    {W : Void IO.RealWorld → Prop} (h : ReadsCells schema select full W) : ReadsSnapshot schema select full W where
  tables := h.tables
  filtered := by
    intro table filters command w reader wr result w' rows hW hg hs he hr
    obtain ⟨_, columns, count, _, w3, w4, _, hf, hcnt, hm, hrows, _, _⟩ :=
      PostgresResult.extract_extracted schema table reader result wr w' he
    obtain ⟨hW', hiff⟩ :=
      h.filtered table filters command w reader wr columns count w3 w4 result.rows w' hW hg hs hf hcnt hm hrows
    obtain ⟨columns', hf', hmem⟩ := PostgresSnapshot.tableRows_mem_iff schema table result rows hr
    rw [hf] at hf'
    cases hf'
    exact ⟨hW', fun uid row => (hmem uid row).trans (hiff uid row)⟩
  point := by
    intro uid command w reader wr result w' rows hW hg hs he hr
    obtain ⟨_, columns, count, _, w3, w4, _, hf, hcnt, hm, hrows, _, _⟩ :=
      PostgresResult.extract_extracted schema uid.ty reader result wr w' he
    obtain ⟨hW', hiff⟩ :=
      h.point uid command w reader wr columns count w3 w4 result.rows w' hW hg hs hf hcnt hm hrows
    obtain ⟨columns', hf', hmem⟩ := PostgresSnapshot.tableRows_mem_iff schema uid.ty result rows hr
    rw [hf] at hf'
    cases hf'
    exact ⟨hW', fun u row => (hmem u row).trans (hiff u row)⟩

/-- One acquisition step from record `k` in world `w` to record `out` in world `w'` keeps
    the world inside `W` and the record consistent with `full`. -/
def KeepsConsistent (full : Store) (W : Void IO.RealWorld → Prop)
    (k : Known) (w : Void IO.RealWorld) (out : Known) (w' : Void IO.RealWorld) : Prop :=
  W w → k.Consistent full → W w' ∧ out.Consistent full

theorem KeepsConsistent.refl (full : Store) (W : Void IO.RealWorld → Prop)
    (k : Known) (w : Void IO.RealWorld) : KeepsConsistent full W k w k w :=
  fun hW hc => ⟨hW, hc⟩

theorem KeepsConsistent.trans {full : Store} {W : Void IO.RealWorld → Prop}
    {a b c : Known} {wa wb wc : Void IO.RealWorld}
    (hab : KeepsConsistent full W a wa b wb) (hbc : KeepsConsistent full W b wb c wc) :
    KeepsConsistent full W a wa c wc :=
  fun hW hc => hbc (hab hW hc).1 (hab hW hc).2

/-- Replacing the rows of a consistent record by rows that, per entity, either search as
    before or search to the row of `full`, keeps the searchable rows and every recorded
    filter consistent. Handles the same key being fetched more than once: whichever fetch
    wins the search, it returns the row of `full`. -/
theorem consistent_overlay {k : Known} {full : Store} (hc : k.Consistent full) (rows' : Store)
    (h : ∀ uid, Cedar.Data.Map.find? rows' uid = Cedar.Data.Map.find? k.rows uid ∨
      ∃ row, Cedar.Data.Map.find? rows' uid = some row ∧ Cedar.Data.Map.find? full uid = some row) :
    (∀ uid row, Cedar.Data.Map.find? rows' uid = some row → Cedar.Data.Map.find? full uid = some row) ∧
    (∀ tf ∈ k.fetched, Nyxis.Materials.RowsAgree rows' full tf.1 tf.2) := by
  have ha : ∀ uid row, Cedar.Data.Map.find? rows' uid = some row →
      Cedar.Data.Map.find? full uid = some row := by
    intro uid row hf
    rcases h uid with he | ⟨r, hr, hfull⟩
    · exact hc.1 uid row (by rw [← he]; exact hf)
    · rw [hr] at hf
      cases hf
      exact hfull
  refine ⟨ha, ?_⟩
  intro tf htf kv
  rw [Nyxis.Materials.mem_matchingRows_iff, Nyxis.Materials.mem_matchingRows_iff]
  constructor
  · rintro ⟨hf, hm⟩
    exact ⟨ha _ _ hf, hm⟩
  · rintro ⟨hf, hm⟩
    have hk : Cedar.Data.Map.find? k.rows ⟨tf.1, kv.1⟩ = some kv.2 :=
      ((Nyxis.Materials.mem_matchingRows_iff k.rows tf.1 tf.2 kv).mp ((hc.2.2 tf htf kv).mpr
        ((Nyxis.Materials.mem_matchingRows_iff full tf.1 tf.2 kv).mpr ⟨hf, hm⟩))).1
    refine ⟨?_, hm⟩
    rcases h ⟨tf.1, kv.1⟩ with he | ⟨r, hr, hfull⟩
    · rw [he]
      exact hk
    · rw [hfull] at hf
      cases hf
      exact hr

/-- An actual table fetch keeps the record consistent with the snapshot: the decoded rows
    are rows of `full`, so they agree with any row already searchable under the same key,
    and the newly recorded filter has exactly its matching rows of `full` searchable. -/
theorem loadTable_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (k : Known) (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadTable schema select k table filters w = .ok out w') :
    KeepsConsistent full W k w out w' := by
  rcases loadTable_success schema select k table filters w w' out h with
    ⟨_, rfl, rfl⟩ | ⟨_, command, reader, wm, result, rows, hg, hs, he, hr, rfl⟩
  · exact .refl _ _ _ _
  · intro hW hc
    obtain ⟨hW', hrows⟩ := hsnap.filtered table filters command w reader wm result w' rows hW hg hs he hr
    refine ⟨hW', ?_⟩
    have hfind : ∀ uid, Cedar.Data.Map.find? (Cedar.Data.Map.make (rows ++ k.rows.toList)) uid =
        match rows.find? (fun entry => entry.1 == uid) with
        | some entry => some entry.2
        | none => Cedar.Data.Map.find? k.rows uid := by
      intro uid
      rw [Cedar.Data.Map.make_find?_eq_list_find?, List.find?_append]
      cases hf : rows.find? (fun entry => entry.1 == uid) with
      | none => exact (Nyxis.Materials.map_find?_eq_list_find? k.rows uid).symm
      | some entry => rfl
    have hfirst : ∀ uid entry, rows.find? (fun entry => entry.1 == uid) = some entry →
        Cedar.Data.Map.find? full uid = some entry.2 := by
      intro uid entry hx
      have huid : entry.1 = uid := by simpa using List.find?_some hx
      have hm : (entry.1, entry.2) ∈ rows := List.mem_of_find?_eq_some hx
      exact huid ▸ ((hrows entry.1 entry.2).mp hm).2.1
    have hover : ∀ uid,
        Cedar.Data.Map.find? (Cedar.Data.Map.make (rows ++ k.rows.toList)) uid =
          Cedar.Data.Map.find? k.rows uid ∨
        ∃ row, Cedar.Data.Map.find? (Cedar.Data.Map.make (rows ++ k.rows.toList)) uid = some row ∧
          Cedar.Data.Map.find? full uid = some row := by
      intro uid
      rw [hfind uid]
      cases hx : rows.find? (fun entry => entry.1 == uid) with
      | none => exact .inl rfl
      | some entry => exact .inr ⟨entry.2, rfl, hfirst uid entry hx⟩
    obtain ⟨ha, hf⟩ := consistent_overlay hc _ hover
    refine ⟨ha, hc.2.1, ?_⟩
    intro tf htf
    rcases List.mem_cons.mp htf with rfl | hk
    · intro kv
      rw [Nyxis.Materials.mem_matchingRows_iff, Nyxis.Materials.mem_matchingRows_iff]
      constructor
      · rintro ⟨hf', hm⟩
        exact ⟨ha _ _ hf', hm⟩
      · rintro ⟨hfull, hm⟩
        refine ⟨?_, hm⟩
        have hmem : ((⟨table, kv.1⟩ : EntityUID), kv.2) ∈ rows :=
          (hrows ⟨table, kv.1⟩ kv.2).mpr ⟨rfl, hfull, hm⟩
        show Cedar.Data.Map.find? (Cedar.Data.Map.make (rows ++ k.rows.toList)) ⟨table, kv.1⟩ = some kv.2
        rw [hfind]
        cases hx : rows.find? (fun entry => entry.1 == (⟨table, kv.1⟩ : EntityUID)) with
        | none =>
          have hno := List.find?_eq_none.mp hx _ hmem
          simp at hno
        | some entry =>
          have hrow := hfirst _ entry hx
          rw [hfull] at hrow
          exact congrArg some (Option.some.inj hrow).symm
    · exact hf tf hk

/-- Consistency composes through any actual fold whose every successful step keeps it. -/
theorem foldlM_consistent {α : Type} (full : Store) (W : Void IO.RealWorld → Prop)
    (f : Known → α → IO Known)
    (hstep : ∀ k a w w' out, f k a w = .ok out w' → KeepsConsistent full W k w out w')
    (l : List α) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : l.foldlM f k w = .ok out w') : KeepsConsistent full W k w out w' := by
  induction l generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _ _ _ _
  | cons a l ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      exact (hstep k a w wm mid hs).trans (ih mid wm h)
    · cases h

/-- An actual point lookup keeps the record consistent with the snapshot: a non-table
    type has no row in `full`, a primary-key read decoded to zero rows means `full` has
    no such row, a singleton result is the row of `full`, and the membership fetches are
    table fetches. -/
theorem lookup_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (k : Known) (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : lookup schema select k uid w = .ok out w') : KeepsConsistent full W k w out w' := by
  rcases lookup_success schema select k uid w w' out h with
    ⟨_, rfl, rfl⟩ | ⟨_, ⟨hnt, rfl, rfl⟩ | ⟨_, mid, wm, hm, hp⟩⟩
  · exact .refl _ _ _ _
  · intro hW hc
    refine ⟨hW, hc.1, ?_, hc.2.2⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hk
    · exact hsnap.tables _ hnt
    · exact hc.2.1 u hk
  · have tail : KeepsConsistent full W mid wm out w' :=
      foldlM_consistent full W
        (fun k (m : Nyxis.Materials.Membership) => loadTable schema select k m.table (m.filterOf uid))
        (fun k m w w' out hs =>
          loadTable_consistent schema select hsnap k m.table (m.filterOf uid) w w' out hs)
        _ mid wm w' out hm
    refine KeepsConsistent.trans ?_ tail
    rcases hp with ⟨_, rfl, rfl⟩ |
      ⟨_, command, reader, wn, result, rows, hg, hs, he, hr, ⟨rfl, rfl⟩ | ⟨row, rfl, rfl⟩⟩
    · exact .refl _ _ _ _
    · intro hW hc
      obtain ⟨hW', hrows⟩ := hsnap.point uid command w reader wn result wm [] hW hg hs he hr
      refine ⟨hW', hc.1, ?_, hc.2.2⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hk
      · cases hfull : Cedar.Data.Map.find? full u with
        | none => rfl
        | some row =>
          have hno := (hrows u row).mpr ⟨rfl, hfull⟩
          cases hno
      · exact hc.2.1 u hk
    · intro hW hc
      obtain ⟨hW', hrows⟩ :=
        hsnap.point uid command w reader wn result wm [(uid, row)] hW hg hs he hr
      have hfull : Cedar.Data.Map.find? full uid = some row :=
        ((hrows uid row).mp List.mem_cons_self).2
      have hover : ∀ u,
          Cedar.Data.Map.find? (k.rows.put uid.ty uid.eid row) u = Cedar.Data.Map.find? k.rows u ∨
          ∃ r, Cedar.Data.Map.find? (k.rows.put uid.ty uid.eid row) u = some r ∧
            Cedar.Data.Map.find? full u = some r := by
        intro u
        rw [Nyxis.Materials.find?_put]
        split
        · rename_i hu
          have hu' : u = uid := hu
          exact .inr ⟨row, rfl, hu' ▸ hfull⟩
        · exact .inl rfl
      obtain ⟨ha, hf⟩ := consistent_overlay hc _ hover
      exact ⟨hW', ha, hc.2.1, hf⟩

/-- Consistency through the actual bounded operation closure. -/
theorem closeOp_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation)
    (level fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeOp schema select principal generated action op level fuel k w = .ok out w') :
    KeepsConsistent full W k w out w' := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _ _ _ _
  | succ fuel ih =>
    rw [closeOp.eq_2] at h
    cases hm : missing schema k principal generated action op level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .refl _ _ _ _
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        exact (foldlM_consistent full W (lookup schema select)
          (lookup_consistent schema select hsnap) _ k w wm mid hs).trans (ih mid wm h)
      · cases h

/-- Consistency through the actual bounded list closure. -/
theorem closeList_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (table : Table) (keys : List Key) (level fuel : Nat) (k : Known)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : closeList schema select principal generated action table keys level fuel k w = .ok out w') :
    KeepsConsistent full W k w out w' := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _ _ _ _
  | succ fuel ih =>
    rw [closeList.eq_2] at h
    cases hm : missingList schema k principal generated action table keys level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact .refl _ _ _ _
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        exact (foldlM_consistent full W (lookup schema select)
          (lookup_consistent schema select hsnap) _ k w wm mid hs).trans (ih mid wm h)
      · cases h

/-- Consistency through the actual uniqueness acquisition. -/
theorem loadUnique_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (k : Known) (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadUnique schema select k op w = .ok out w') : KeepsConsistent full W k w out w' :=
  foldlM_consistent full W
    (fun k (tf : Table × List Filter) => loadTable schema select k tf.1 tf.2)
    (fun k tf w w' out hs => loadTable_consistent schema select hsnap k tf.1 tf.2 w w' out hs)
    _ k w w' out h

/-- Consistency through the actual reference acquisition. -/
theorem loadReferences_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (k : Known) (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadReferences schema select k op w = .ok out w') : KeepsConsistent full W k w out w' := by
  unfold loadReferences at h
  cases hr : op.newRow k.rows with
  | none =>
    simp only [hr] at h
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _ _ _ _
  | some proposed =>
    rcases proposed with ⟨t, proposedKey, new⟩
    simp only [hr] at h
    refine foldlM_consistent full W _ ?_ _ k w w' out h
    intro k o w w' out hs
    cases o with
    | none =>
      change EST.Out.ok k w = EST.Out.ok out w' at hs
      cases hs
      exact .refl _ _ _ _
    | some uid => exact lookup_consistent schema select hsnap k uid w w' out hs

/-- Consistency through one actual inner cascade body. -/
theorem cascadeReference_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (uid : EntityUID) (r : Reference) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : ForInStep (Known × List (Table × Key)))
    (h : cascadeReference schema select uid r s w = .ok out w') :
    ∃ s', out = .yield s' ∧ KeepsConsistent full W s.1 w s'.1 w' := by
  unfold cascadeReference at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i mid wm hs
    have keeps := loadTable_consistent schema select hsnap s.1 r.table
      (Reference.filterOf r.column uid) w wm mid hs
    cases hd : r.onDelete <;> simp only [hd] at h <;> cases h
    all_goals exact ⟨_, rfl, keeps⟩
  · cases h

/-- Consistency composes through any actual for-loop over records paired with a frontier,
    when every successful body yields and keeps it. -/
theorem forIn_consistent {α : Type} (full : Store) (W : Void IO.RealWorld → Prop)
    (f : α → Known × List (Table × Key) → IO (ForInStep (Known × List (Table × Key))))
    (hstep : ∀ a s w w' step, f a s w = .ok step w' →
      ∃ s', step = .yield s' ∧ KeepsConsistent full W s.1 w s'.1 w')
    (l : List α) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known × List (Table × Key))
    (h : (forIn l s f : IO _) w = .ok out w') : KeepsConsistent full W s.1 w out.1 w' := by
  induction l generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.ok out w' at h
    cases h
    exact .refl _ _ _ _
  | cons a l ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      rcases hstep a s w wm step hs with ⟨mid, rfl, keeps⟩
      exact keeps.trans (ih mid wm h)
    · cases h

/-- Consistency through one actual outer cascade body. -/
theorem cascadeFrontier_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (entry : Table × Key) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : ForInStep (Known × List (Table × Key)))
    (h : cascadeFrontier schema select entry s w = .ok out w') :
    ∃ s', out = .yield s' ∧ KeepsConsistent full W s.1 w s'.1 w' := by
  unfold cascadeFrontier at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i mid wr hi
    change EST.Out.ok (.yield mid) wr = EST.Out.ok out w' at h
    cases h
    exact ⟨mid, rfl, forIn_consistent full W _
      (cascadeReference_consistent schema select hsnap ⟨entry.1, entry.2⟩) _ s w _ mid hi⟩
  · cases h

/-- Consistency through the actual bounded cascade acquisition. -/
theorem loadCascade_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known)
    (h : loadCascade schema select fuel k frontier w = .ok out w') :
    KeepsConsistent full W k w out w' := by
  induction fuel generalizing k frontier w with
  | zero =>
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    exact .refl _ _ _ _
  | succ fuel ih =>
    rw [loadCascade.eq_2] at h
    change (do
      let s ← forIn frontier (k, []) (cascadeFrontier schema select)
      if s.2.isEmpty then pure s.1 else loadCascade schema select fuel s.1 s.2 : IO Known) w = .ok out w' at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      have round : KeepsConsistent full W k w mid.1 wm :=
        forIn_consistent full W (cascadeFrontier schema select)
          (cascadeFrontier_consistent schema select hsnap) frontier (k, []) w wm mid hs
      cases hn : mid.2.isEmpty with
      | true =>
        simp only [hn, ite_true] at h
        change EST.Out.ok mid.1 wm = EST.Out.ok out w' at h
        cases h
        exact round
      | false =>
        simp only [hn, Bool.false_eq_true, ite_false] at h
        exact round.trans (ih mid.1 mid.2 wm h)
    · cases h

/-- Consistency through the actual integrity acquisition (uniqueness, references and, for
    a delete, the cascade), composed along the actual binds. -/
theorem loadIntegrity_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (k : Known) (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadIntegrity schema select k op w = .ok out w') : KeepsConsistent full W k w out w' := by
  unfold loadIntegrity at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i unique wu hu
    change EST.bind _ _ wu = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i references wr hr
      have upto : KeepsConsistent full W k w references wr :=
        (loadUnique_consistent schema select hsnap k op w wu unique hu).trans
          (loadReferences_consistent schema select hsnap unique op wu wr references hr)
      cases op with
      | delete t deleted =>
        exact upto.trans (loadCascade_consistent schema select hsnap (Authz.cascadeFuel schema)
          references [(t, deleted)] wr w' out h)
      | read t target | insert t target new | update t target new =>
        change EST.Out.ok references wr = EST.Out.ok out w' at h
        cases h
        exact upto
    · cases h
  · cases h

/-- Consistency through the actual deletion-plan fold. -/
theorem deletePlanFold_consistent (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (principal : Principal) (generated : Generated) (level : Nat)
    (entries : List (EntityUID × Table × Key)) (k : Known)
    (w w' : Void IO.RealWorld) (out : Known)
    (h : (entries.foldlM (fun k e =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k) k : IO Known) w = .ok out w') :
    KeepsConsistent full W k w out w' :=
  foldlM_consistent full W
    (fun k (e : EntityUID × Table × Key) =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k)
    (fun k e w w' out hs => closeOp_consistent schema select hsnap principal generated e.1
      (.delete e.2.1 e.2.2) level (level + 1) k w w' out hs)
    entries k w w' out h

/-- The record returned by the actual complete `load` is consistent with the snapshot
    (`Known.Consistent`): every searchable row is that row of `full`, every entity marked
    absent has no row in `full`, and for every recorded filter the searchable matching rows
    are exactly the matching rows of `full`. The premises are normal termination, that the
    starting world satisfies `W`, and `ReadsSnapshot` (each successful core-generated SELECT
    issued inside `W` decodes to the rows of `full` and stays inside `W`). The assembly of
    the record across all fetches, including repeated fetches of the same key and the order
    of the binds, is proved from the actual code; that the external DB behind `select`
    satisfies `ReadsSnapshot` is not proved and stays a trusted premise. The statement does
    not assert completeness of the acquisition or sufficient fuel (the caller checks those
    with `Authz.coversStep` and `Authz.coversFilters`). -/
theorem load_consistent (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w') :
    W w' ∧ out.Consistent full := by
  suffices keeps : KeepsConsistent full W Known.empty w out w' by
    have hempty : Known.empty.Consistent full := by
      refine ⟨?_, ?_, ?_⟩
      · intro uid row hf
        cases hf
      · intro uid hu
        cases hu
      · intro tf htf
        cases htf
    exact keeps hW hempty
  unfold load at h
  cases he : schema.effectOf action with
  | none =>
    simp only [he] at h
    change EST.Out.ok Known.empty w = EST.Out.ok out w' at h
    cases h
    exact .refl _ _ _ _
  | some effect =>
    simp only [he] at h
    cases hk : effect.kind
    case list =>
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i fetched wf hl
        change EST.bind _ _ wf = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i base wb hb
          exact ((loadTable_consistent schema select hsnap Known.empty effect.table query.filters
              w wf fetched hl).trans
            (lookup_consistent schema select hsnap fetched principal.uid wf wb base hb)).trans
            (closeList_consistent schema select hsnap principal generated action effect.table _ _ _
              base wb w' out h)
        · cases h
      · cases h
    all_goals
      simp only [hk] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i base wb hb
        change EST.bind _ _ wb = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i target wt ht
          change EST.bind _ _ wt = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i integrity wi hi
            change EST.bind _ _ wi = .ok out w' at h
            unfold EST.bind at h
            split at h
            · rename_i closed wc hc
              exact ((((lookup_consistent schema select hsnap Known.empty principal.uid w wb base hb).trans
                (lookup_consistent schema select hsnap base _ wb wt target ht)).trans
                (loadIntegrity_consistent schema select hsnap target _ wt wi integrity hi)).trans
                (closeOp_consistent schema select hsnap principal generated action _ _ _
                  integrity wi wc closed hc)).trans
                (deletePlanFold_consistent schema select hsnap principal generated _ _ closed wc w' out h)
            · cases h
          · cases h
        · cases h
      · cases h

/-! ## What the whole `load` establishes for the coverage check

Compositions of the theorems above over the actual `load`: for a list, for an external effect, and for the operation
half of the check of a read, insert or update, the returned record passes the run-time check. Under `ReadsSnapshot`
(with the starting IO state in its world predicate), membership rows declared only for tables and, for an operation or
an external effect, its target's type declared in the type environment, there is no alternative, because the closure
loops close within their rounds (`load_list_covers`, `load_coversOp_of_snapshot`,
`load_external_covers_of_snapshot`). With normal termination as the only premise about the fetch (the target's type
declared in the type environment and, for `load_coversOp`, a declared effect that is not a list and an operation that
is not a delete), the check of an external effect and the operation half of the check of a read, insert or update hold
unless the operation closure of that call used all of its rounds, from the record and the IO state its `loadIntegrity`
returned to those `load` returned (`load_external_covers`, `load_coversOp`); for a list no such form is stated (the
candidate keys are computed before the closure).
Deletes are in later sections; the constraint half (`Authz.coversIntegrity`) of a read, insert or update is in the
next section. -/

/-- **Answers are stable under one snapshot.** If `out` keeps every answer of `k` and both are consistent with the
    same snapshot, an entity whose presence `k` knows searches to the same result in `out` (the same row, or none). -/
theorem Grows.find?_eq {k out : Known} {full : Store} (hg : Grows k out) (hk : k.Consistent full)
    (ho : out.Consistent full) {uid : EntityUID} (hd : k.decided uid = true) :
    Cedar.Data.Map.find? out.rows uid = Cedar.Data.Map.find? k.rows uid := by
  rw [Known.find?_eq_of_decided ho (hg.decided hd), Known.find?_eq_of_decided hk hd]

/-- Under the same premises, the rows matching a filter recorded in `k` are the same in `k` and in `out`. -/
theorem Grows.rowsAgree {k out : Known} {full : Store} (hg : Grows k out) (hk : k.Consistent full)
    (ho : out.Consistent full) {tf : Table × List Filter} (htf : tf ∈ k.fetched) :
    Nyxis.Materials.RowsAgree k.rows out.rows tf.1 tf.2 :=
  fun kv => (hk.2.2 tf htf kv).trans (ho.2.2 tf (hg.fetched tf htf) kv).symm

/-! ## The rounds of the closure loops suffice

The closure loops run `level + 1` rounds. The theorems below show that, while every SELECT reads one snapshot, this is
enough: after round `i` every entity reachable from the request within `i` steps has an answer, because each round
answers every entity reachable within `level` steps on the record of that round and, under one snapshot, the entities
already answered do not change afterwards. Nothing is reachable within 0 steps, so the `level + 1` rounds suffice
(`closeOp_complete`, `closeList_complete` with `i = 0`).
Two premises are taken here: `ReadsSnapshot` (about the external DB and the core's
decoding of its answers) and that membership rows are declared only for tables (about the schema value; a type that is
not a table but that the type environment declares and that has a membership declaration may stay unanswered, since
`lookup` records it as absent and fetches no membership rows for it, and the run-time check then refuses a request that
reaches it; this is read from the definitions and not stated by a theorem). The second follows from a
successful `PostgresShape.validateSchema` (`memberships_of_validated`, at the end of this file). -/

/-- Under one snapshot, an entity that `k` has an answer for is the same entity (the same row, the same membership
    rows, or no entity) in the decision's entities built from `k` and from a record that keeps every answer of `k`. -/
theorem Grows.entities_find? {k out : Known} {full : Store} (hg : Grows k out) (hk : k.Consistent full)
    (ho : out.Consistent full) (ts : Cedar.Validation.Schema) (pc : Nyxis.Materials.ParentColumns)
    (mc : Nyxis.Materials.MembershipColumns) {u : EntityUID} (hu : k.knows ts mc u = true) :
    (Nyxis.Materials.entities ts pc mc k.rows).find? u = (Nyxis.Materials.entities ts pc mc out.rows).find? u := by
  simp only [Known.knows, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hu
  apply Nyxis.Materials.entities_find?_eq
  · intro htab
    rcases hu with hno | ⟨hd, _⟩
    · rw [hno] at htab; cases htab
    · exact (hg.find?_eq hk ho hd).symm
  · intro htab m hm
    rcases hu with hno | ⟨_, hcm⟩
    · rw [hno] at htab; cases htab
    · simp only [Known.coversMemberships, List.all_eq_true, List.contains_iff_mem] at hcm
      exact hg.rowsAgree hk ho (hcm m hm)

/-- The same for the decision's entities of an operation (`Authz.judgementEntities`). For an insert these depend on
    whether the target row exists, so the presence of the target row has to be known in `k`. -/
theorem Grows.judgementEntities_find? {k out : Known} {full : Store} (hg : Grows k out)
    (hk : k.Consistent full) (ho : out.Consistent full) (schema : Authz.Schema) (principal : Principal)
    (op : Operation) (hd : k.decided op.target = true) {u : EntityUID}
    (hu : k.knows schema.types schema.memberships u = true) :
    (judgementEntities schema principal k.rows op).find? u
      = (judgementEntities schema principal out.rows op).find? u := by
  cases op with
  | insert t key row =>
    have ht : out.rows.find? t key = k.rows.find? t key := hg.find?_eq hk ho hd
    simp only [judgementEntities, ht]
    split
    · simp only [Known.knows, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hu
      apply Nyxis.Materials.entities_find?_eq
      · intro htab
        rw [Nyxis.Materials.find?_put, Nyxis.Materials.find?_put]
        split
        · rfl
        · rcases hu with hno | ⟨hd', _⟩
          · rw [hno] at htab; cases htab
          · exact (hg.find?_eq hk ho hd').symm
      · intro htab m hm
        rcases hu with hno | ⟨_, hcm⟩
        · rw [hno] at htab; cases htab
        · simp only [Known.coversMemberships, List.all_eq_true, List.contains_iff_mem] at hcm
          exact hg.rowsAgree hk ho (hcm m hm)
    · exact hg.entities_find? hk ho _ _ _ hu
  | _ => exact hg.entities_find? hk ho _ _ _ hu

/-- After an actual point lookup the record has an answer for the entity, whatever its type: for a table this is
    `lookup_knows`; a type that is not a table is recorded as absent, and has an answer when no membership rows are
    declared for it (`hmt`, a premise about the schema value). -/
theorem lookup_knows_any (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (out : Known)
    (h : lookup schema select k uid w = .ok out w')
    (hmt : isTable schema uid.ty = false → (schema.memberships.lookup uid.ty).getD [] = []) :
    out.knows schema.types schema.memberships uid = true := by
  cases ht : isTable schema uid.ty with
  | true => exact lookup_knows schema select k uid w w' out h ht
  | false =>
    rcases lookup_success schema select k uid w w' out h with ⟨hk, rfl, _⟩ | ⟨_, ⟨_, rfl, _⟩ | ⟨ht', _⟩⟩
    · exact hk
    · simp [Known.knows, Known.decided, Known.coversMemberships, hmt ht]
    · rw [ht] at ht'; cases ht'

/-- After the actual fold of point lookups, the record has an answer for every entity of the list. `hmt`: membership
    rows are declared only for tables (a premise about the schema value; `memberships_of_validated` derives it from the
    schema check). -/
theorem lookupFold_knows (schema : Authz.Schema) (select : Select)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (uids : List EntityUID) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : uids.foldlM (lookup schema select) k w = .ok out w') :
    ∀ u ∈ uids, out.knows schema.types schema.memberships u = true := by
  induction uids generalizing k w with
  | nil => intro u hu; cases hu
  | cons uid uids ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (foldlM_grows (lookup schema select)
          (fun k a w w' out hs => lookup_grows schema select k a w w' out hs) _ mid wm w' out h).knows _ _
          (lookup_knows_any schema select k u w wm mid hs (hmt _))
      · exact ih mid wm h u hu
    · cases h

/-- **The rounds of the operation closure suffice (general form).** While every SELECT reads one snapshot, if the
    record `k` has an answer for every entity reachable within `i` steps and the actual `closeOp` runs `fuel` rounds
    with `level < i + fuel`, the returned record has no unanswered entity within `level` steps. Each round answers
    every entity reachable within `level` steps on the current record, earlier answers do not change under one
    snapshot (`Grows.judgementEntities_find?`), so each round closes one more level (`Materials.closedAt_step`). -/
theorem closeOp_complete (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation) (level : Nat) :
    ∀ (fuel i : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known),
      closeOp schema select principal generated action op level fuel k w = .ok out w' →
      W w → k.Consistent full → k.decided op.target = true → level < i + fuel →
      (∀ u ∈ Entities.sliceAtLevel.sliceAtLevel (judgementEntities schema principal k.rows op)
          (judgementRequest schema principal generated action op).sliceEUIDs i,
        k.knows schema.types schema.memberships u = true) →
      missing schema out principal generated action op level = [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro i k w w' out h hW hc hd hlt hP
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    refine (missing_eq_nil_iff schema k principal generated action op level).mpr ?_
    unfold Nyxis.Materials.closedAt
    exact Cedar.Data.Set.all_eq_true.mpr fun u hu =>
      hP u (Nyxis.Materials.reach_mono _ level i _ (by omega) u hu)
  | succ fuel ih =>
    intro i k w w' out h hW hc hd hlt hP
    rw [closeOp.eq_2] at h
    cases hm : missing schema k principal generated action op level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact hm
    | cons uid uids =>
      have hil : i < level := by
        rcases Nat.lt_or_ge i level with h1 | h1
        · exact h1
        · have hnil : missing schema k principal generated action op level = [] := by
            refine (missing_eq_nil_iff schema k principal generated action op level).mpr ?_
            unfold Nyxis.Materials.closedAt
            exact Cedar.Data.Set.all_eq_true.mpr fun u hu =>
              hP u (Nyxis.Materials.reach_mono _ level i _ h1 u hu)
          rw [hnil] at hm
          cases hm
      rw [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        have g := foldlM_grows (lookup schema select)
          (fun k a w w' out hs => lookup_grows schema select k a w w' out hs) _ k w wm mid hs
        have c := foldlM_consistent full W (lookup schema select)
          (lookup_consistent schema select hsnap) _ k w wm mid hs hW hc
        have hkn := lookupFold_knows schema select hmt _ k w wm mid hs
        apply ih (i + 1) mid wm w' out h c.1 c.2 (g.decided hd) (by omega)
        refine Nyxis.Materials.closedAt_step _ _ _ _ _ level i hil hP
          (fun u hu => g.judgementEntities_find? hc c.2 schema principal op hd hu) ?_
        intro u hu
        cases hku : k.knows schema.types schema.memberships u with
        | true => exact g.knows _ _ hku
        | false =>
          apply hkn
          rw [← hm]
          simp only [missing, List.mem_filter, Cedar.Data.Set.toList, Cedar.Data.Set.mem_elts_iff_mem_set, hku,
            Bool.not_false, and_true]
          exact hu
      · cases h


/-- **The rounds of the list closure suffice (general form).** The same for the actual `closeList`, for the read of
    every candidate key together. -/
theorem closeList_complete (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key)
    (level : Nat) :
    ∀ (fuel i : Nat) (k : Known) (w w' : Void IO.RealWorld) (out : Known),
      closeList schema select principal generated action table keys level fuel k w = .ok out w' →
      W w → k.Consistent full → level < i + fuel →
      (∀ key ∈ keys, ∀ u ∈ Entities.sliceAtLevel.sliceAtLevel
          (Nyxis.Materials.entities schema.types schema.parents schema.memberships k.rows)
          (judgementRequest schema principal generated action (.read table key)).sliceEUIDs i,
        k.knows schema.types schema.memberships u = true) →
      missingList schema out principal generated action table keys level = [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro i k w w' out h hW hc hlt hP
    change EST.Out.ok k w = EST.Out.ok out w' at h
    cases h
    refine (missingList_eq_nil_iff schema k principal generated action table keys level).mpr ?_
    intro key hkey
    unfold Nyxis.Materials.closedAt
    exact Cedar.Data.Set.all_eq_true.mpr fun u hu =>
      hP key hkey u (Nyxis.Materials.reach_mono _ level i _ (by omega) u hu)
  | succ fuel ih =>
    intro i k w w' out h hW hc hlt hP
    rw [closeList.eq_2] at h
    cases hm : missingList schema k principal generated action table keys level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.ok out w' at h
      cases h
      exact hm
    | cons uid uids =>
      have hil : i < level := by
        rcases Nat.lt_or_ge i level with h1 | h1
        · exact h1
        · have hnil : missingList schema k principal generated action table keys level = [] := by
            refine (missingList_eq_nil_iff schema k principal generated action table keys level).mpr ?_
            intro key hkey
            unfold Nyxis.Materials.closedAt
            exact Cedar.Data.Set.all_eq_true.mpr fun u hu =>
              hP key hkey u (Nyxis.Materials.reach_mono _ level i _ h1 u hu)
          rw [hnil] at hm
          cases hm
      rw [hm] at h
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i mid wm hs
        have g := foldlM_grows (lookup schema select)
          (fun k a w w' out hs => lookup_grows schema select k a w w' out hs) _ k w wm mid hs
        have c := foldlM_consistent full W (lookup schema select)
          (lookup_consistent schema select hsnap) _ k w wm mid hs hW hc
        have hkn := lookupFold_knows schema select hmt _ k w wm mid hs
        apply ih (i + 1) mid wm w' out h c.1 c.2 (by omega)
        intro key hkey
        refine Nyxis.Materials.closedAt_step _ _ _ _ _ level i hil (hP key hkey)
          (fun u hu => g.entities_find? hc c.2 _ _ _ hu) ?_
        intro u hu
        cases hku : k.knows schema.types schema.memberships u with
        | true => exact g.knows _ _ hku
        | false =>
          apply hkn
          rw [← hm]
          simp only [missingList, List.mem_filter, Cedar.Data.Set.toList, Cedar.Data.Set.mem_elts_iff_mem_set,
            Cedar.Data.Set.mem_make, List.mem_flatMap, hku, Bool.not_false, and_true]
          exact ⟨key, hkey, hu⟩
      · cases h

/-- **The operation closure closes within `level + 1` rounds.** If the actual `closeOp`, run with the level and the
    `level + 1` rounds `load` passes it, terminates normally while every SELECT reads one snapshot (`ReadsSnapshot`, a
    premise about the external DB and the core's decoding of its answers), from a record consistent with that snapshot that knows whether the target row
    exists, then the returned record passes the run-time check `Authz.coversOp`. The start is level 0, where nothing
    is reachable. Premises that are not derived here: `ReadsSnapshot`, and `hmt` (membership rows are declared only
    for tables). -/
theorem closeOp_covers_of_snapshot (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation)
    (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeOp schema select principal generated action op
      ((Nyxis.Materials.levelOf policies schema.types).getD 0)
      ((Nyxis.Materials.levelOf policies schema.types).getD 0 + 1) k w = .ok out w')
    (hW : W w) (hc : k.Consistent full) (hd : k.decided op.target = true) :
    coversOp schema policies out principal generated action op = true := by
  have hnil := closeOp_complete schema select hsnap hmt principal generated action op _ _ 0 k w w' out h hW hc hd
    (by omega) (fun u hu => by
      simp only [Entities.sliceAtLevel.sliceAtLevel] at hu
      exact absurd hu (Cedar.Data.Set.not_mem_empty u))
  have hdo := (closeOp_grows schema select principal generated action op _ _ k w w' out h).decided hd
  have hcl := (missing_eq_nil_iff schema out principal generated action op _).mp hnil
  unfold coversOp
  cases hl : Nyxis.Materials.levelOf policies schema.types with
  | none => simp [hdo]
  | some level =>
    rw [hl] at hcl
    simp only [Option.getD_some] at hcl
    simp [hcl, hdo]

/-- **The list closure closes within `level + 1` rounds.** Under the same premises, if the candidate keys contain
    every fetched row of the table that matches the query's filters, the record the actual `closeList` returns passes
    the list's coverage check `Authz.coversList`. -/
theorem closeList_covers_of_snapshot (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key)
    (query : ListQuery) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : closeList schema select principal generated action table keys
      ((Nyxis.Materials.levelOf policies schema.types).getD 0)
      ((Nyxis.Materials.levelOf policies schema.types).getD 0 + 1) k w = .ok out w')
    (hW : W w) (hc : k.Consistent full)
    (hkeys : ∀ kv ∈ Authz.matchingRows out.rows table query.filters, kv.1 ∈ keys) :
    coversList schema policies out principal generated action table query = true := by
  have hnil := closeList_complete schema select hsnap hmt principal generated action table keys _ _ 0 k w w' out
    h hW hc (by omega) (fun key _ u hu => by
      simp only [Entities.sliceAtLevel.sliceAtLevel] at hu
      exact absurd hu (Cedar.Data.Set.not_mem_empty u))
  have hcl := (missingList_eq_nil_iff schema out principal generated action table keys _).mp hnil
  rw [coversList_eq, List.all_eq_true]
  intro kv hkv
  have hfind := ((Nyxis.Materials.mem_matchingRows_iff out.rows table query.filters kv).mp hkv).1
  have hcov : coversOp schema policies out principal generated action (.read table kv.1)
      = out.decided ⟨table, kv.1⟩ := by
    have hk1 := hcl kv.1 (hkeys kv hkv)
    unfold coversOp
    cases hl : Nyxis.Materials.levelOf policies schema.types with
    | none => simp [Operation.target]
    | some level =>
      rw [hl] at hk1
      simp only [Option.getD_some] at hk1
      simp [Operation.target, judgementEntities, hk1]
  rw [hcov]
  simp [Known.decided, hfind]

/-- **A list passes the coverage check.** If the actual `load` terminates normally for a list while every SELECT
    reads one snapshot (`ReadsSnapshot`, a premise about the external DB and the core's decoding of its answers), and membership rows are declared only for
    tables (`hmt`, a premise about the schema value), the returned record passes the run-time check
    `Authz.coversStep`. The candidate keys computed before the closure are the keys of the matching rows of the
    returned record, because the query's filter is recorded and recorded filters keep their rows (`Grows.rowsAgree`),
    and the list closure closes within its `level + 1` rounds (`closeList_covers_of_snapshot`). -/
theorem load_list_covers (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind = .list) :
    coversStep schema policies out principal generated action key values query = true := by
  have hempty : Known.empty.Consistent full := by
    refine ⟨?_, ?_, ?_⟩
    · intro uid row hf
      cases hf
    · intro uid hu
      cases hu
    · intro tf htf
      cases htf
  unfold load at h
  simp only [he, hk] at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i fetched wf hl
    change EST.bind _ _ wf = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i base wb hb
      have c1 := loadTable_consistent schema select hsnap Known.empty effect.table query.filters w wf fetched hl
        hW hempty
      have c2 := lookup_consistent schema select hsnap fetched principal.uid wf wb base hb c1.1 c1.2
      have c3 := closeList_consistent schema select hsnap principal generated action effect.table _ _ _
        base wb w' out h c2.1 c2.2
      have g2 := lookup_grows schema select fetched principal.uid wf wb base hb
      have g3 := closeList_grows schema select principal generated action effect.table _ _ _ base wb w' out h
      have hrec : (effect.table, query.filters) ∈ base.fetched :=
        g2.fetched _ (List.contains_iff_mem.mp (loadTable_recorded schema select _ _ _ w wf fetched hl))
      have hagree := g3.rowsAgree c2.2 c3.2 hrec
      have hc := closeList_covers_of_snapshot schema policies select hsnap hmt principal generated action
        effect.table _ query base wb w' out h c2.1 c2.2
        (fun kv hkv => List.mem_map.mpr ⟨kv, (hagree kv).mpr hkv, rfl⟩)
      unfold coversStep
      simp only [he, hk]
      exact hc
    · cases h
  · cases h

/-- An operation other than a delete has an empty deletion plan. -/
theorem deletePlan_nil_of_not_delete (schema : Authz.Schema) (store : Store) (op : Operation)
    (hop : ∀ t key, op ≠ .delete t key) : Authz.deletePlan schema store op = [] := by
  cases op <;> first | rfl | exact absurd rfl (hop _ _)

/-- **The operation's coverage check passes unless the closure ran out of rounds.** If the actual `load` terminates
    normally for an action whose declared effect is not a list and whose operation is not a delete, and the type of
    the operation's target is declared in the type environment, then either the returned record passes
    `Authz.coversOp` for that operation, or the operation closure of this run used all of its `level + 1` rounds:
    the two point lookups (the principal, then the target) and the integrity fetch of this call terminated normally,
    each from the IO state the one before left and the first from the state `w` the call started with, and the
    rounds (`Exhausted`) start from the record and the state that integrity fetch returned and end with the record
    and the state `load` returned. Normal termination is the only premise about the fetch
    (`load_coversOp_of_snapshot` removes the second branch under one snapshot). A delete is not covered: the
    closures of its deletion plan run after the closure of the operation. `Authz.coversIntegrity` is not stated
    either. -/
theorem load_coversOp (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind ≠ .list)
    (hop : ∀ t k, Operation.ofEffect effect key values ≠ .delete t k)
    (hty : (schema.types.ets.find? (Operation.ofEffect effect key values).target.ty).isSome = true) :
    coversOp schema policies out principal generated action (Operation.ofEffect effect key values) = true ∨
    ∃ base wb target wt start ws,
      lookup schema select Known.empty principal.uid w = .ok base wb ∧
      lookup schema select base (Operation.ofEffect effect key values).target wb = .ok target wt ∧
      loadIntegrity schema select target (Operation.ofEffect effect key values) wt = .ok start ws ∧
      Exhausted schema select (fun k => missing schema k principal generated action
        (Operation.ofEffect effect key values) ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        ((Nyxis.Materials.levelOf policies schema.types).getD 0 + 1) start ws out w' := by
  have hdec := load_target_decided schema policies select principal generated action key values query
    w w' out effect h he hk hty
  unfold load at h
  simp only [he] at h
  cases hkind : effect.kind
  case list => exact absurd hkind hk
  all_goals
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i base wb hb
      change EST.bind _ _ wb = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i target wt ht
        change EST.bind _ _ wt = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i integrity wi hi
          change EST.bind _ _ wi = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i closed wc hc
            dsimp only at h
            rw [deletePlan_nil_of_not_delete schema closed.rows _ hop] at h
            change EST.Out.ok closed wc = EST.Out.ok out w' at h
            cases h
            rcases closeOp_closed schema policies select principal generated action _ _ integrity wi _ _ hc
              with hcl | hx
            · exact .inl (by rw [hcl]; exact hdec)
            · exact .inr ⟨base, wb, target, wt, integrity, wi, hb, ht, hi, hx⟩
          · cases h
        · cases h
      · cases h
    · cases h

/-- **An external effect passes the coverage check unless the closure ran out of rounds.** For an action whose
    declared effect is an external effect (upload, download, mail, call), under the same premises, either the
    returned record passes `Authz.coversStep`, or the operation closure of this run used all of its rounds, in the
    form `load_coversOp` states it
    (`load_external_covers_of_snapshot` removes the second branch under one snapshot). -/
theorem load_external_covers (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hx : effect.kind.isExternal = true)
    (hty : (schema.types.ets.find? (Operation.ofEffect effect key values).target.ty).isSome = true) :
    coversStep schema policies out principal generated action key values query = true ∨
    ∃ base wb target wt start ws,
      lookup schema select Known.empty principal.uid w = .ok base wb ∧
      lookup schema select base (Operation.ofEffect effect key values).target wb = .ok target wt ∧
      loadIntegrity schema select target (Operation.ofEffect effect key values) wt = .ok start ws ∧
      Exhausted schema select (fun k => missing schema k principal generated action
        (Operation.ofEffect effect key values) ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        ((Nyxis.Materials.levelOf policies schema.types).getD 0 + 1) start ws out w' := by
  have hk : effect.kind ≠ .list := by intro hl; rw [hl] at hx; cases hx
  have hop : ∀ t k, Operation.ofEffect effect key values ≠ .delete t k := by
    intro t k
    unfold Operation.ofEffect
    cases hkind : effect.kind <;> simp [hkind, EffectKind.isExternal] at hx ⊢
    split <;> simp
  rcases load_coversOp schema policies select principal generated action key values query w w' out effect
    h he hk hop hty with hc | hx'
  · left
    unfold coversStep
    cases hkind : effect.kind <;> simp [hkind, EffectKind.isExternal] at hx <;> simp only [he, hkind] <;> exact hc
  · exact .inr hx'

/-- **The operation's coverage check passes.** If the actual `load` terminates normally for an action whose declared
    effect is not a list and whose operation is not a delete, while every SELECT reads one snapshot (`ReadsSnapshot`,
    a premise about the external DB and the core's decoding of its answers), membership rows are declared only for tables (`hmt`), and the type of the
    operation's target is declared in the type environment, the returned record passes `Authz.coversOp` for that
    operation: the operation closure closes within its `level + 1` rounds (`closeOp_covers_of_snapshot`).
    `Authz.coversIntegrity` is not stated here (`load_write_covers`), and a delete is in `load_delete_covers`. -/
theorem load_coversOp_of_snapshot (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind ≠ .list)
    (hop : ∀ t k, Operation.ofEffect effect key values ≠ .delete t k)
    (hty : (schema.types.ets.find? (Operation.ofEffect effect key values).target.ty).isSome = true) :
    coversOp schema policies out principal generated action (Operation.ofEffect effect key values) = true := by
  have hempty : Known.empty.Consistent full := by
    refine ⟨?_, ?_, ?_⟩
    · intro uid row hf
      cases hf
    · intro uid hu
      cases hu
    · intro tf htf
      cases htf
  unfold load at h
  simp only [he] at h
  cases hkind : effect.kind
  case list => exact absurd hkind hk
  all_goals
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i base wb hb
      change EST.bind _ _ wb = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i target wt ht
        change EST.bind _ _ wt = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i integrity wi hi
          change EST.bind _ _ wi = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i closed wc hc
            dsimp only at h
            rw [deletePlan_nil_of_not_delete schema closed.rows _ hop] at h
            change EST.Out.ok closed wc = EST.Out.ok out w' at h
            cases h
            have c1 := lookup_consistent schema select hsnap Known.empty principal.uid w wb base hb hW hempty
            have c2 := lookup_consistent schema select hsnap base _ wb wt target ht c1.1 c1.2
            have c3 := loadIntegrity_consistent schema select hsnap target _ wt wi integrity hi c2.1 c2.2
            exact closeOp_covers_of_snapshot schema policies select hsnap hmt principal generated action _
              integrity wi _ _ hc c3.1 c3.2
              ((loadIntegrity_grows schema select target _ wt wi integrity hi).decided
                (lookup_decided schema select base _ wb wt target ht hty))
          · cases h
        · cases h
      · cases h
    · cases h

/-- **An external effect passes the coverage check.** For an action whose declared effect is an external effect
    (upload, download, mail, call), under the premises of `load_coversOp_of_snapshot`, the returned record passes
    `Authz.coversStep`. -/
theorem load_external_covers_of_snapshot (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hx : effect.kind.isExternal = true)
    (hty : (schema.types.ets.find? (Operation.ofEffect effect key values).target.ty).isSome = true) :
    coversStep schema policies out principal generated action key values query = true := by
  have hk : effect.kind ≠ .list := by intro hl; rw [hl] at hx; cases hx
  have hop : ∀ t k, Operation.ofEffect effect key values ≠ .delete t k := by
    intro t k
    unfold Operation.ofEffect
    cases hkind : effect.kind <;> simp [hkind, EffectKind.isExternal] at hx ⊢
    split <;> simp
  have hc := load_coversOp_of_snapshot schema policies select hsnap hmt principal generated action key values query
    w w' out effect hW h he hk hop hty
  unfold coversStep
  cases hkind : effect.kind <;> simp [hkind, EffectKind.isExternal] at hx <;> simp only [he, hkind] <;> exact hc

/-! ## The constraint half of the coverage check for operations other than a delete

For a read, insert or update the constraint checks look at the row the operation places: the uniqueness filters and
the referenced entities are computed from it before the fetch, and the run-time checks compute them again on the
returned rows. Under one snapshot the placed row is the same in both (the presence of the target row is known and
known answers are stable), so the record `load` returns passes `Authz.coversFilters` and `Authz.coversReferences`,
and with `load_coversOp_of_snapshot` the whole of `Authz.coversStep`. Deletes (the cascade plan and its closures) are
in later sections. -/

/-- Every table and filters the actual filter fold is given is recorded as fetched in the record it returns: the
    fetch of that pair records it (`loadTable_recorded`) and the later fetches keep it (`Grows`). -/
theorem filterFold_recorded (schema : Authz.Schema) (select : Select)
    (tfs : List (Table × List Filter)) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : tfs.foldlM (fun k tf => loadTable schema select k tf.1 tf.2) k w = .ok out w') :
    ∀ tf ∈ tfs, tf ∈ out.fetched := by
  induction tfs generalizing k w with
  | nil => intro tf htf; cases htf
  | cons a tfs ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      intro tf htf
      rcases List.mem_cons.mp htf with rfl | ht
      · have hg : Grows mid out :=
          foldlM_grows
            (fun k (tf : Table × List Filter) => loadTable schema select k tf.1 tf.2)
            (fun k tf w w' out hs => loadTable_grows schema select k tf.1 tf.2 w w' out hs)
            _ mid wm w' out h
        exact hg.fetched _ (List.contains_iff_mem.mp (loadTable_recorded schema select k _ _ w wm mid hs))
      · exact ih mid wm h tf ht
    · cases h

/-- The actual reference fold leaves the presence of every looked-up entity known, when the type environment
    declares the entity's type. -/
theorem referenceFold_decided (schema : Authz.Schema) (select : Select)
    (uids : List (Option EntityUID)) (k : Known) (w w' : Void IO.RealWorld) (out : Known)
    (h : (uids.foldlM (fun k o =>
      match o with
      | some uid => lookup schema select k uid
      | none => pure k) k : IO Known) w = .ok out w')
    (hty : ∀ uid, some uid ∈ uids → (schema.types.ets.find? uid.ty).isSome = true) :
    ∀ uid, some uid ∈ uids → out.decided uid = true := by
  have hstep : ∀ (k : Known) (o : Option EntityUID) w w' out,
      (match o with
        | some uid => lookup schema select k uid
        | none => pure k : IO Known) w = .ok out w' → Grows k out := by
    intro k o w w' out hs
    cases o with
    | none =>
      change EST.Out.ok k w = EST.Out.ok out w' at hs
      cases hs
      exact .refl _
    | some uid => exact lookup_grows schema select k uid w w' out hs
  induction uids generalizing k w with
  | nil => intro uid hu; cases hu
  | cons a uids ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      intro uid hu
      rcases List.mem_cons.mp hu with ha | ht
      · subst ha
        have hg : Grows mid out := foldlM_grows _ hstep _ mid wm w' out h
        exact hg.decided (lookup_decided schema select k uid w wm mid hs (hty uid (List.mem_cons_self ..)))
      · exact ih mid wm h (fun u hu' => hty u (List.mem_cons_of_mem _ hu')) uid ht
    · cases h

/-- A non-delete operation's integrity acquisition is the uniqueness fetch followed by the reference lookups. -/
theorem loadIntegrity_of_not_delete (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadIntegrity schema select k op w = .ok out w') (hop : ∀ t key, op ≠ .delete t key) :
    ∃ unique wu, loadUnique schema select k op w = .ok unique wu ∧
      loadReferences schema select unique op wu = .ok out w' := by
  unfold loadIntegrity at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i unique wu hu
    change EST.bind _ _ wu = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i references wr hr
      cases op with
      | delete t deleted => exact absurd rfl (hop t deleted)
      | read t target | insert t target new | update t target new =>
        change EST.Out.ok references wr = EST.Out.ok out w' at h
        cases h
        exact ⟨unique, wu, hu, hr⟩
    · cases h
  · cases h

/-- A non-delete operation has no delete filters. -/
theorem deleteFilters_nil_of_not_delete (schema : Authz.Schema) (store : Store) (op : Operation)
    (hop : ∀ t key, op ≠ .delete t key) : Authz.deleteFilters schema store op = [] := by
  cases op <;> first | rfl | exact absurd rfl (hop _ _)

/-- An entity among `referencedUIDs` has the target type of a reference declaration. -/
theorem referencedUIDs_target (schema : Authz.Schema) (table : Table) (new : Row) (uid : EntityUID)
    (h : some uid ∈ Authz.referencedUIDs schema table new) :
    ∃ r ∈ schema.constraints.references, uid.ty = r.target := by
  simp only [Authz.referencedUIDs, List.mem_filterMap, List.mem_filter] at h
  obtain ⟨r, ⟨hr, _⟩, hv⟩ := h
  refine ⟨r, hr, ?_⟩
  split at hv
  · cases hv
  · rename_i u _
    simp only [Option.some.injEq] at hv
    split at hv
    · rename_i hty
      cases hv
      exact eq_of_beq hty
    · cases hv
  · simp at hv

/-- **The constraint half for an operation that is not a delete, on the records of the actual fetches.** Let
    `target` know whether the operation's target row exists, `unique` and `references` be the records the actual
    uniqueness and reference acquisitions return from it, and `out` keep every answer of `references`. If `target`,
    `unique` and `out` are consistent with one snapshot, then every filter of `Authz.integrityFilters` computed on
    the rows of `out` is recorded as fetched in `out`, and `out` passes `Authz.coversReferences`. The row the
    operation places is the same in all of these records (`Authz.newRow_eq`), so the filters and the referenced
    entities computed before the fetch are those computed on the returned rows. `href`: the type environment
    declares the target type of every reference declaration (a premise about the schema value, not derived here). -/
theorem integrity_covers_of_not_delete (schema : Authz.Schema) (select : Select)
    {full : Store} (op : Operation) (hop : ∀ t key, op ≠ .delete t key)
    (target unique references out : Known) (wt wu wr : Void IO.RealWorld)
    (hu : loadUnique schema select target op wt = .ok unique wu)
    (hr : loadReferences schema select unique op wu = .ok references wr)
    (hg : Grows references out)
    (ct : target.Consistent full) (cu : unique.Consistent full) (co : out.Consistent full)
    (hd : target.decided op.target = true)
    (href : ∀ r ∈ schema.constraints.references, (schema.types.ets.find? r.target).isSome = true) :
    (∀ tf ∈ Authz.integrityFilters schema out.rows op, tf ∈ out.fetched) ∧
    Authz.coversReferences schema out op = true := by
  have gu := loadUnique_grows schema select target op wt wu unique hu
  have gr := loadReferences_grows schema select unique op wu wr references hr
  have hdu := gu.decided hd
  have hdo := hg.decided (gr.decided hdu)
  have nt := Authz.newRow_eq target full op ct hd
  have nu := Authz.newRow_eq unique full op cu hdu
  have no := Authz.newRow_eq out full op co hdo
  refine ⟨?_, ?_⟩
  · intro tf htf
    simp only [Authz.integrityFilters, deleteFilters_nil_of_not_delete schema out.rows op hop,
      List.append_nil] at htf
    have heq : Authz.uniqueFilters schema out.rows op = Authz.uniqueFilters schema target.rows op := by
      simp only [Authz.uniqueFilters, no, nt]
    rw [heq] at htf
    exact hg.fetched _ (gr.fetched _ (filterFold_recorded schema select _ target wt wu unique hu tf htf))
  · unfold Authz.coversReferences
    rw [no, ← nu]
    unfold loadReferences at hr
    cases hn : op.newRow unique.rows with
    | none => rfl
    | some proposed =>
      rcases proposed with ⟨t, pk, new⟩
      simp only [hn] at hr
      simp only [List.all_eq_true]
      intro o ho
      cases o with
      | none => rfl
      | some uid =>
        have := referenceFold_decided schema select _ unique wu wr references hr
          (fun u hu' => by
            obtain ⟨r, hr', hty⟩ := referencedUIDs_target schema t new u hu'
            rw [hty]; exact href r hr') uid ho
        exact hg.decided this

/-- **The filter check and the reference check pass for an operation that is not a delete.** If the actual `load`
    terminates normally for an action whose declared effect is not a list and whose operation is not a delete, while
    every SELECT reads one snapshot (`ReadsSnapshot`, a premise about the external DB and the core's decoding of its answers), then the returned record
    passes the run-time check `Authz.coversFilters` (for a read, insert or update: the filters of the uniqueness
    check, computed on the returned rows, are recorded as fetched) and `Authz.coversReferences` (the presence of the
    rows the placed row refers to is known). There is no alternative: these two do not depend on the closure rounds.
    Premises about the schema value, not derived here: the type environment declares the type of the operation's
    target (`hty`) and the target type of every reference declaration (`href`). A delete is not covered. -/
theorem load_integrity_covers (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind ≠ .list)
    (hop : ∀ t k, Operation.ofEffect effect key values ≠ .delete t k)
    (hty : (schema.types.ets.find? (Operation.ofEffect effect key values).target.ty).isSome = true)
    (href : ∀ r ∈ schema.constraints.references, (schema.types.ets.find? r.target).isSome = true) :
    Authz.coversFilters schema out action key values query = true ∧
    Authz.coversReferences schema out (Operation.ofEffect effect key values) = true := by
  have hwf := load_rows_wellFormed schema policies select principal generated action key values query w w' out h
  have co := (load_consistent schema policies select hsnap principal generated action key values query
    w w' out hW h).2
  have hempty : Known.empty.Consistent full := by
    refine ⟨?_, ?_, ?_⟩
    · intro uid row hf
      cases hf
    · intro uid hu
      cases hu
    · intro tf htf
      cases htf
  have core : (∀ tf ∈ Authz.integrityFilters schema out.rows (Operation.ofEffect effect key values),
      tf ∈ out.fetched) ∧
      Authz.coversReferences schema out (Operation.ofEffect effect key values) = true := by
    unfold load at h
    simp only [he] at h
    cases hkind : effect.kind
    case list => exact absurd hkind hk
    all_goals
      change EST.bind _ _ w = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i base wb hb
        change EST.bind _ _ wb = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i target wt ht
          change EST.bind _ _ wt = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i integrity wi hi
            change EST.bind _ _ wi = .ok out w' at h
            unfold EST.bind at h
            split at h
            · rename_i closed wc hc
              dsimp only at h
              rw [deletePlan_nil_of_not_delete schema closed.rows _ hop] at h
              change EST.Out.ok closed wc = EST.Out.ok out w' at h
              cases h
              have c1 := lookup_consistent schema select hsnap Known.empty principal.uid w wb base hb hW hempty
              have c2 := lookup_consistent schema select hsnap base _ wb wt target ht c1.1 c1.2
              obtain ⟨unique, wu, hu, hr⟩ := loadIntegrity_of_not_delete schema select target _ wt wi integrity hi hop
              have c3 := loadUnique_consistent schema select hsnap target _ wt wu unique hu c2.1 c2.2
              exact integrity_covers_of_not_delete schema select _ hop target unique integrity _ wt wu wi hu hr
                (closeOp_grows schema select principal generated action _ _ _ integrity wi _ _ hc)
                c2.2 c3.2 co (lookup_decided schema select base _ wb wt target ht hty) href
            · cases h
          · cases h
        · cases h
      · cases h
  refine ⟨?_, core.2⟩
  unfold Authz.coversFilters Authz.rowFilters
  rw [hwf, Bool.true_and]
  simp only [he, List.all_eq_true, List.contains_iff_mem]
  cases hkind : effect.kind
  case list => exact absurd hkind hk
  all_goals first
    | exact core.1
    | (intro tf htf; cases htf)

/-- **A read, insert or update passes both run-time checks.** Under the premises of `load_integrity_covers`, and if
    membership rows are declared only for tables (`hmt`), the record the actual `load` returns passes both
    `Authz.coversStep` (the operation's `coversOp` and `Authz.coversIntegrity`; the deletion plan of such an operation
    is empty) and `Authz.coversFilters`. A delete is in `load_delete_covers`. -/
theorem load_write_covers (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind ≠ .list)
    (hop : ∀ t k, Operation.ofEffect effect key values ≠ .delete t k)
    (hty : (schema.types.ets.find? (Operation.ofEffect effect key values).target.ty).isSome = true)
    (href : ∀ r ∈ schema.constraints.references, (schema.types.ets.find? r.target).isSome = true) :
    coversStep schema policies out principal generated action key values query = true ∧
      Authz.coversFilters schema out action key values query = true := by
  have hi := load_integrity_covers schema policies select hsnap principal generated action key values query
    w w' out effect hW h he hk hop hty href
  have hc := load_coversOp_of_snapshot schema policies select hsnap hmt principal generated action key values query
    w w' out effect hW h he hk hop hty
  refine ⟨?_, hi.1⟩
  have hint : Authz.coversIntegrity schema policies out principal generated action
      (Operation.ofEffect effect key values) = true := by
    unfold Authz.coversIntegrity
    simp only [deletePlan_nil_of_not_delete schema out.rows _ hop, Authz.coversCascade,
      Known.removeAll, List.foldl_nil, hi.2, hc, Bool.and_self]
  unfold coversStep
  simp only [he]
  cases hkind : effect.kind
  case list => exact absurd hkind hk
  all_goals first
    | exact hc
    | (simp only [hc, hint, Bool.and_self])

/-! ## The filter check of a delete

For a delete, the filters the constraint check looks at are those of the rows that refer to each removed row
(`Authz.deleteFilters`), and the removed rows are computed from the returned record by `Authz.cascadePlan`. The theorems
below relate the actual `loadCascade` to that plan under one snapshot: every round records the filters of its frontier,
and its next frontier is exactly the rows of the snapshot that refer to the frontier through a `cascade` declaration.
So the returned record passes `Authz.coversFilters`, unless the snapshot holds a chain of `Authz.cascadeFuel` cascade
references below the deleted row (`CascadeChain`, a statement about the snapshot, not about the run). That a schema
value passing `Authz.cascadeBounded` has no such chain is in the next section (`not_cascadeChain_of_bounded`); that
declarations without a cycle pass `Authz.cascadeBounded` is not stated. The closure half of the check of a delete
(`Authz.coversIntegrity`) is in `load_delete_coversStep`. -/

/-- Every filter the delete check looks at for the row `entry` is recorded in `k`: for each declaration that refers
    to the row's table, the filter of the rows referring to that row. -/
def RefsFetched (schema : Authz.Schema) (k : Known) (entry : Table × Key) : Prop :=
  ∀ r ∈ schema.constraints.references, r.target = entry.1 →
    (r.table, Reference.filterOf r.column ⟨entry.1, entry.2⟩) ∈ k.fetched

/-- `child` is a row of `full` that refers to the row `entry` through a `cascade` declaration. -/
def CascadeChild (schema : Authz.Schema) (full : Store) (entry child : Table × Key) : Prop :=
  ∃ r ∈ schema.constraints.references, r.target = entry.1 ∧ (∃ action, r.onDelete = .cascade action) ∧
    ∃ kv ∈ Authz.referencing full r ⟨entry.1, entry.2⟩, child = (r.table, kv.1)

/-- A chain of `n` cascade references in `full` below the row `entry`. -/
inductive CascadeChain (schema : Authz.Schema) (full : Store) : Nat → Table × Key → Prop where
  | zero (entry) : CascadeChain schema full 0 entry
  | step {n entry child} : CascadeChild schema full entry child → CascadeChain schema full n child →
      CascadeChain schema full (n + 1) entry

/-- The filters of the row `entry` and of every row of its cascade plan with `fuel` steps, computed on the rows of
    `k`, are recorded in `k`. -/
def CascadeCovered (schema : Authz.Schema) (k : Known) (fuel : Nat) (entry : Table × Key) : Prop :=
  RefsFetched schema k entry ∧
    ∀ e ∈ Authz.cascadePlan schema k.rows fuel entry.1 entry.2, RefsFetched schema k (e.2.1, e.2.2)

/-- One step of the plan, read on a record consistent with the snapshot: a row of the plan with `fuel + 1` steps
    is a cascade child in the snapshot, or a row of the plan with `fuel` steps of such a child. -/
theorem cascadePlan_child (schema : Authz.Schema) {full : Store} (k : Known) (hc : k.Consistent full)
    (fuel : Nat) (entry : Table × Key) (hf : RefsFetched schema k entry)
    (e : EntityUID × Table × Key)
    (he : e ∈ Authz.cascadePlan schema k.rows (fuel + 1) entry.1 entry.2) :
    ∃ child, CascadeChild schema full entry child ∧
      (e ∈ Authz.cascadePlan schema k.rows fuel child.1 child.2 ∨ (e.2.1, e.2.2) = child) := by
  simp only [Authz.cascadePlan, List.mem_flatMap] at he
  obtain ⟨r, hr, he⟩ := he
  have hr' := List.mem_filter.mp hr
  have ht : r.target = entry.1 := by simpa using hr'.2
  cases hod : r.onDelete with
  | restrict => simp [hod] at he
  | cascade action =>
    simp only [hod, List.mem_flatMap, List.mem_append, List.mem_singleton] at he
    obtain ⟨kv, hkv, he⟩ := he
    have hfull : kv ∈ Authz.referencing full r ⟨entry.1, entry.2⟩ :=
      (hc.2.2 _ (hf r hr'.1 ht) kv).mp hkv
    refine ⟨(r.table, kv.1), ⟨r, hr'.1, ht, ⟨action, hod⟩, kv, hfull, rfl⟩, ?_⟩
    rcases he with he | he
    · exact .inl he
    · exact .inr (by rw [he])

/-- The actual inner loop of one cascade round, under one snapshot: the filter of every declaration it was given is
    recorded, and the frontier it returns is the one it was given plus exactly the rows of the snapshot that refer
    to `uid` through a `cascade` declaration of the list. -/
theorem cascadeReferences_covers (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (uid : EntityUID) (rs : List Reference) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known × List (Table × Key))
    (h : (forIn rs s (cascadeReference schema select uid) : IO _) w = .ok out w')
    (hW : W w) (hc : s.1.Consistent full) :
    W w' ∧ out.1.Consistent full ∧ Grows s.1 out.1 ∧
    (∀ r ∈ rs, (r.table, Reference.filterOf r.column uid) ∈ out.1.fetched) ∧
    (∀ child, child ∈ out.2 ↔ child ∈ s.2 ∨
      ∃ r ∈ rs, (∃ action, r.onDelete = .cascade action) ∧
        ∃ kv ∈ Authz.referencing full r uid, child = (r.table, kv.1)) := by
  induction rs generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.ok out w' at h
    cases h
    exact ⟨hW, hc, .refl _, fun _ hr => (by cases hr), fun child => (by simp)⟩
  | cons r rs ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      have hstep : ∃ mid, step = .yield (mid, cascadeNext r uid mid s.2) ∧
          loadTable schema select s.1 r.table (Reference.filterOf r.column uid) w = .ok mid wm := by
        unfold cascadeReference at hs
        change EST.bind _ _ w = .ok step wm at hs
        unfold EST.bind at hs
        split at hs
        · rename_i mid wl hl
          cases hd : r.onDelete <;> simp only [hd] at hs <;> cases hs
          all_goals exact ⟨mid, by simp [cascadeNext, hd], hl⟩
        · cases hs
      obtain ⟨mid, rfl, hl⟩ := hstep
      have c1 := loadTable_consistent schema select hsnap s.1 r.table _ w wm mid hl hW hc
      have g1 := loadTable_grows schema select s.1 r.table _ w wm mid hl
      have hrec : (r.table, Reference.filterOf r.column uid) ∈ mid.fetched :=
        List.contains_iff_mem.mp (loadTable_recorded schema select s.1 r.table _ w wm mid hl)
      obtain ⟨hW', hc', g2, hfetched, hnext⟩ := ih (mid, cascadeNext r uid mid s.2) wm h c1.1 c1.2
      refine ⟨hW', hc', g1.trans g2, ?_, ?_⟩
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact g2.fetched _ hrec
        · exact hfetched r' hr'
      · intro child
        rw [hnext child]
        have hmid : ∀ kv, kv ∈ Authz.referencing mid.rows r uid ↔ kv ∈ Authz.referencing full r uid :=
          fun kv => c1.2.2.2 _ hrec kv
        constructor
        · rintro (hm | ⟨r', hr', hcas, kv, hkv, rfl⟩)
          · unfold cascadeNext at hm
            cases hd : r.onDelete with
            | restrict =>
              simp only [hd] at hm
              exact .inl hm
            | cascade action =>
              simp only [hd, List.mem_append, List.mem_map] at hm
              rcases hm with hm | ⟨kv, hkv, rfl⟩
              · exact .inl hm
              · exact .inr ⟨r, List.mem_cons_self, ⟨action, hd⟩, kv, (hmid kv).mp hkv, rfl⟩
          · exact .inr ⟨r', List.mem_cons_of_mem _ hr', hcas, kv, hkv, rfl⟩
        · rintro (hm | ⟨r', hr', hcas, kv, hkv, rfl⟩)
          · left
            unfold cascadeNext
            cases hd : r.onDelete with
            | restrict => exact hm
            | cascade action => exact List.mem_append_left _ hm
          · rcases List.mem_cons.mp hr' with rfl | hr'
            · left
              obtain ⟨action, hd⟩ := hcas
              unfold cascadeNext
              simp only [hd]
              exact List.mem_append_right _ (List.mem_map.mpr ⟨kv, (hmid kv).mpr hkv, rfl⟩)
            · exact .inr ⟨r', hr', hcas, kv, hkv, rfl⟩
    · cases h

/-- The actual outer loop of one cascade round, under one snapshot: the filters of every frontier row are
    recorded, and the frontier it returns is the one it was given plus exactly the cascade children, in the
    snapshot, of the frontier rows. -/
theorem cascadeFrontier_covers (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (entries : List (Table × Key)) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known × List (Table × Key))
    (h : (forIn entries s (cascadeFrontier schema select) : IO _) w = .ok out w')
    (hW : W w) (hc : s.1.Consistent full) :
    W w' ∧ out.1.Consistent full ∧ Grows s.1 out.1 ∧
    (∀ entry ∈ entries, RefsFetched schema out.1 entry) ∧
    (∀ child, child ∈ out.2 ↔ child ∈ s.2 ∨ ∃ entry ∈ entries, CascadeChild schema full entry child) := by
  induction entries generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.ok out w' at h
    cases h
    exact ⟨hW, hc, .refl _, fun _ he => (by cases he), fun child => (by simp)⟩
  | cons entry entries ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      unfold cascadeFrontier at hs
      change EST.bind _ _ w = .ok step wm at hs
      unfold EST.bind at hs
      split at hs
      · rename_i mid wr hi
        change EST.Out.ok (.yield mid) wr = EST.Out.ok step wm at hs
        cases hs
        obtain ⟨hW₁, hc₁, g₁, hf₁, hn₁⟩ := cascadeReferences_covers schema select hsnap
          ⟨entry.1, entry.2⟩ _ s w wm mid hi hW hc
        obtain ⟨hW', hc', g₂, hf₂, hn₂⟩ := ih mid wm h hW₁ hc₁
        refine ⟨hW', hc', g₁.trans g₂, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · intro r hr ht
            exact g₂.fetched _ (hf₁ r (List.mem_filter.mpr ⟨hr, by simpa using ht⟩))
          · exact hf₂ e he
        · intro child
          rw [hn₂ child, hn₁ child]
          constructor
          · rintro ((hm | ⟨r, hr, hcas, kv, hkv, rfl⟩) | ⟨e, he, hch⟩)
            · exact .inl hm
            · have hr' := List.mem_filter.mp hr
              exact .inr ⟨entry, List.mem_cons_self, r, hr'.1, by simpa using hr'.2, hcas, kv, hkv, rfl⟩
            · exact .inr ⟨e, List.mem_cons_of_mem _ he, hch⟩
          · rintro (hm | ⟨e, he, hch⟩)
            · exact .inl (.inl hm)
            · rcases List.mem_cons.mp he with rfl | he
              · obtain ⟨r, hr, ht, hcas, kv, hkv, rfl⟩ := hch
                exact .inl (.inr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using ht⟩, hcas, kv, hkv, rfl⟩)
              · exact .inr ⟨e, he, hch⟩
      · cases hs
    · cases h

/-- **The cascade fetch records the filters of the whole plan, or the snapshot holds a chain of `fuel` cascade
    references.** If the actual `loadCascade` terminates normally under one snapshot, then for every record `fin`
    that keeps the answers of the returned record and is consistent with the same snapshot, either the filters of
    every frontier row and of every row of its cascade plan (computed on the rows of `fin`, with any number of
    steps) are recorded in `fin`, or some frontier row has a chain of `fuel` cascade references below it in the
    snapshot. -/
theorem loadCascade_covers (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key))
    (w w' : Void IO.RealWorld) (out : Known)
    (h : loadCascade schema select fuel k frontier w = .ok out w')
    (hW : W w) (hc : k.Consistent full)
    (fin : Known) (hg : Grows out fin) (hfin : fin.Consistent full) :
    (∀ entry ∈ frontier, ∀ j, CascadeCovered schema fin j entry) ∨
    ∃ entry ∈ frontier, CascadeChain schema full fuel entry := by
  induction fuel generalizing k frontier w with
  | zero =>
    cases frontier with
    | nil => exact .inl (fun _ he => by cases he)
    | cons entry rest => exact .inr ⟨entry, List.mem_cons_self, .zero _⟩
  | succ fuel ih =>
    rw [loadCascade.eq_2] at h
    change (do
      let s ← forIn frontier (k, []) (cascadeFrontier schema select)
      if s.2.isEmpty then pure s.1 else loadCascade schema select fuel s.1 s.2 : IO Known) w = .ok out w' at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i mid wm hs
      obtain ⟨hW₁, hc₁, _, hf₁, hn₁⟩ := cascadeFrontier_covers schema select hsnap frontier (k, []) w wm mid hs hW hc
      have hnext : ∀ child, child ∈ mid.2 ↔ ∃ entry ∈ frontier, CascadeChild schema full entry child := by
        intro child
        rw [hn₁ child]
        simp
      cases hn : mid.2.isEmpty with
      | true =>
        simp only [hn, ite_true] at h
        change EST.Out.ok mid.1 wm = EST.Out.ok out w' at h
        cases h
        left
        intro entry hentry j
        have hroot : RefsFetched schema fin entry := fun r hr ht => hg.fetched _ (hf₁ entry hentry r hr ht)
        refine ⟨hroot, ?_⟩
        intro e he
        cases j with
        | zero => simp [Authz.cascadePlan] at he
        | succ j =>
          obtain ⟨child, hch, _⟩ := cascadePlan_child schema fin hfin j entry hroot e he
          have : child ∈ mid.2 := (hnext child).mpr ⟨entry, hentry, hch⟩
          rw [List.isEmpty_iff.mp hn] at this
          cases this
      | false =>
        simp only [hn, Bool.false_eq_true, ite_false] at h
        have gout := loadCascade_grows schema select fuel mid.1 mid.2 wm w' out h
        rcases ih mid.1 mid.2 wm h hW₁ hc₁ with hcov | ⟨child, hchild, hchain⟩
        · left
          intro entry hentry j
          have hroot : RefsFetched schema fin entry :=
            fun r hr ht => hg.fetched _ (gout.fetched _ (hf₁ entry hentry r hr ht))
          refine ⟨hroot, ?_⟩
          intro e he
          cases j with
          | zero => simp [Authz.cascadePlan] at he
          | succ j =>
            obtain ⟨child, hch, hrest⟩ := cascadePlan_child schema fin hfin j entry hroot e he
            have hmem : child ∈ mid.2 := (hnext child).mpr ⟨entry, hentry, hch⟩
            rcases hrest with hin | heq
            · exact (hcov child hmem j).2 e hin
            · rw [heq]
              exact (hcov child hmem j).1
        · obtain ⟨entry, hentry, hch⟩ := (hnext child).mp hchild
          exact .inr ⟨entry, hentry, .step hch hchain⟩
    · cases h

/-- The actual integrity acquisition of a delete ends with the cascade fetch from the deleted row: the conclusion
    of `loadCascade_covers` for the frontier of that one row and `Authz.cascadeFuel` steps. -/
theorem loadIntegrity_delete_covers (schema : Authz.Schema) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (k : Known) (t : Table) (key : Key) (w w' : Void IO.RealWorld) (out : Known)
    (h : loadIntegrity schema select k (.delete t key) w = .ok out w')
    (hW : W w) (hc : k.Consistent full)
    (fin : Known) (hg : Grows out fin) (hfin : fin.Consistent full) :
    (∀ j, CascadeCovered schema fin j (t, key)) ∨
    CascadeChain schema full (Authz.cascadeFuel schema) (t, key) := by
  generalize hop : Operation.delete t key = op at h
  unfold loadIntegrity at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i unique wu hu
    change EST.bind _ _ wu = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i references wr hr
      have c1 := loadUnique_consistent schema select hsnap k _ w wu unique hu hW hc
      have c2 := loadReferences_consistent schema select hsnap unique _ wu wr references hr c1.1 c1.2
      subst hop
      rcases loadCascade_covers schema select hsnap (Authz.cascadeFuel schema) references [(t, key)] wr w' out h
        c2.1 c2.2 fin hg hfin with hcov | ⟨entry, hentry, hchain⟩
      · exact .inl (hcov (t, key) List.mem_cons_self)
      · rw [List.mem_singleton.mp hentry] at hchain
        exact .inr hchain
    · cases h
  · cases h

/-- **A delete passes the filter check unless the snapshot holds a chain of `cascadeFuel` cascade references.** If
    the actual `load` terminates normally for an action whose declared effect is a delete, while every SELECT reads
    one snapshot (`ReadsSnapshot`, a premise about the external DB and the core's decoding of its answers), then either the returned record passes the
    run-time check `Authz.coversFilters` (for every removed row computed on the returned rows — the deleted row and
    each row of its cascade plan — the filter of the rows referring to it is recorded as fetched), or the snapshot
    holds a chain of `Authz.cascadeFuel` cascade references below the deleted row. For a schema value passing
    `Authz.cascadeBounded` the chain is excluded (`load_delete_coversFilters_of_bounded`); `Authz.coversStep` of a
    delete is `load_delete_coversStep`. -/
theorem load_delete_coversFilters (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind = .delete) :
    Authz.coversFilters schema out action key values query = true ∨
    CascadeChain schema full (Authz.cascadeFuel schema) (effect.table, key) := by
  have hwf := load_rows_wellFormed schema policies select principal generated action key values query w w' out h
  have co := (load_consistent schema policies select hsnap principal generated action key values query
    w w' out hW h).2
  have hempty : Known.empty.Consistent full := by
    refine ⟨?_, ?_, ?_⟩
    · intro uid row hf
      cases hf
    · intro uid hu
      cases hu
    · intro tf htf
      cases htf
  have hop : Operation.ofEffect effect key values = .delete effect.table key := by
    simp [Operation.ofEffect, hk]
  have core : (∀ j, CascadeCovered schema out j (effect.table, key)) ∨
      CascadeChain schema full (Authz.cascadeFuel schema) (effect.table, key) := by
    unfold load at h
    simp only [he, hk, hop] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i base wb hb
      change EST.bind _ _ wb = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i target wt ht
        change EST.bind _ _ wt = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i integrity wi hi
          change EST.bind _ _ wi = .ok out w' at h
          unfold EST.bind at h
          split at h
          · rename_i closed wc hc
            have c1 := lookup_consistent schema select hsnap Known.empty principal.uid w wb base hb hW hempty
            have c2 := lookup_consistent schema select hsnap base _ wb wt target ht c1.1 c1.2
            exact loadIntegrity_delete_covers schema select hsnap target effect.table key wt wi integrity hi
              c2.1 c2.2 out
              ((closeOp_grows schema select principal generated action _ _ _ integrity wi wc closed hc).trans
                (deletePlanFold_grows schema select principal generated _ _ closed wc w' out h)) co
          · cases h
        · cases h
      · cases h
    · cases h
  rcases core with hcov | hchain
  · left
    unfold Authz.coversFilters Authz.rowFilters
    rw [hwf, Bool.true_and]
    simp only [he, hk, hop, List.all_eq_true, List.contains_iff_mem]
    intro tf htf
    simp only [Authz.integrityFilters, Authz.uniqueFilters, Operation.newRow, List.nil_append,
      Authz.deleteFilters, Authz.deletedRows, List.mem_flatMap, List.mem_map] at htf
    obtain ⟨tk, htk, r, hr, rfl⟩ := htf
    have hr' := List.mem_filter.mp hr
    have ht : r.target = tk.1 := by simpa using hr'.2
    have hcv := hcov (Authz.cascadeFuel schema)
    rcases List.mem_cons.mp htk with rfl | htk
    · exact hcv.1 r hr'.1 ht
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp htk
      exact hcv.2 e he' r hr'.1 ht
  · exact .inr hchain

/-! ## The cascade does not use all of its steps

A chain of cascade references over rows follows `cascade` declarations, each referring to the table of the previous
one. So a chain of `n` references below a row gives a run of `n` declarations from the row's table
(`Authz.cascadeDeep`), and a schema value that passes the check `Authz.cascadeBounded` — which
`PostgresShape.validateSchema` requires of every deployed schema — has no chain of `Authz.cascadeFuel` references in
any store. This removes the second branch of `load_delete_coversFilters`. -/

/-- A chain of `n` cascade references below a row, in any store, follows `n` `cascade` declarations from the row's
    table. -/
theorem cascadeChain_deep (schema : Authz.Schema) (full : Store) (n : Nat) (entry : Table × Key)
    (h : CascadeChain schema full n entry) : Authz.cascadeDeep schema entry.1 n = true := by
  induction h with
  | zero entry => rfl
  | @step n entry child hch _ ih =>
    obtain ⟨r, hr, ht, ⟨action, hod⟩, kv, -, rfl⟩ := hch
    unfold Authz.cascadeDeep
    refine List.any_eq_true.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [ht]⟩, ?_⟩
    simp only [hod]
    exact ih

/-- For a schema value that passes `Authz.cascadeBounded`, no store holds a chain of `Authz.cascadeFuel` cascade
    references below any row. -/
theorem not_cascadeChain_of_bounded (schema : Authz.Schema) (full : Store) (entry : Table × Key)
    (hb : Authz.cascadeBounded schema = true) :
    ¬ CascadeChain schema full (Authz.cascadeFuel schema) entry := by
  intro h
  have hdeep := cascadeChain_deep schema full _ entry h
  unfold Authz.cascadeFuel at h
  cases h with
  | step hch _ =>
    obtain ⟨r, hr, ht, -⟩ := hch
    have := List.all_eq_true.mp hb r hr
    rw [ht, hdeep] at this
    cases this

/-- **A delete passes the filter check.** If the actual `load` terminates normally for an action whose declared
    effect is a delete, while every SELECT reads one snapshot (`ReadsSnapshot`, a premise about the external DB and the core's decoding of its answers), and
    the schema value passes `Authz.cascadeBounded` (a check of the declarations that `PostgresShape.validateSchema`
    makes), then the returned record passes the run-time check `Authz.coversFilters`. `Authz.coversStep` of a delete
    is `load_delete_coversStep`; both checks together are `load_delete_covers`. -/
theorem load_delete_coversFilters_of_bounded (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind = .delete)
    (hb : Authz.cascadeBounded schema = true) :
    Authz.coversFilters schema out action key values query = true := by
  rcases load_delete_coversFilters schema policies select hsnap principal generated action key values query
    w w' out effect hW h he hk with hcov | hchain
  · exact hcov
  · exact absurd hchain (not_cascadeChain_of_bounded schema full _ hb)

/-! ## The closures of a delete

For a delete, `load` takes the closure of the operation, computes the deletion plan on the record at that point, and
takes the closure of the delete of each plan row in turn. The run-time check computes the plan on the returned record.
The theorems below show, under one snapshot, for a schema value that passes `Authz.cascadeBounded`, whose type
environment declares the target table and whose membership rows are declared only for tables, that some record
whose answers the returned record keeps (in the proof, the one the operation closure returned; the statement does not
name it) has the plan computed on the returned record, and that each closure, once established, is kept by the later
fetches, so the returned record
passes `Authz.coversOp` for the delete and for the delete of every plan row (each closure closes within its rounds).
The check on the records after the removals (`Authz.coversCascade`, `Known.removeAll`) is in the next section. -/

/-- A fold over a list that terminates normally passed through each of its elements: the fold of the elements before
    `a` ended in some record, the step for `a` ran on that record, and the fold of the remaining elements ran on the
    result. -/
theorem foldlM_split {α : Type} (f : Known → α → IO Known) (a : α) :
    ∀ (l : List α) (k : Known) (w w' : Void IO.RealWorld) (out : Known),
      (l.foldlM f k : IO Known) w = .ok out w' → a ∈ l →
      ∃ l₁ l₂ start ws mid wm, l = l₁ ++ a :: l₂ ∧ (l₁.foldlM f k : IO Known) w = .ok start ws ∧
        f start a ws = .ok mid wm ∧ (l₂.foldlM f mid : IO Known) wm = .ok out w' := by
  intro l
  induction l with
  | nil => intro k w w' out _ ha; cases ha
  | cons b l ih =>
    intro k w w' out h ha
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i next wn hn
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨[], l, k, w, next, wn, rfl, rfl, hn, h⟩
      · obtain ⟨l₁, l₂, start, ws, mid, wm, rfl, hp, hs, ht⟩ := ih next wn w' out h ha
        refine ⟨b :: l₁, l₂, start, ws, mid, wm, rfl, ?_, hs, ht⟩
        simp only [List.foldlM_cons]
        change EST.bind _ _ w = _
        unfold EST.bind
        rw [hn]
        exact hp
    · cases h

/-- **The cascade plan does not change once its filters are recorded.** If `b` keeps every answer of `a`, both are
    consistent with one snapshot, the rows of `a` are well-formed, and `a` records the filters of the row `entry` and
    of every row of its plan
    (`CascadeCovered`), the plan computed on the rows of `a` is the plan computed on the rows of `b`. -/
theorem cascadePlan_stable (schema : Authz.Schema) {full : Store} (a b : Known)
    (ha : a.Consistent full) (hb : b.Consistent full) (hg : Grows a b)
    (hwa : a.rows.wellFormed = true) (fuel : Nat) (entry : Table × Key)
    (hcov : CascadeCovered schema a fuel entry) :
    Authz.cascadePlan schema a.rows fuel entry.1 entry.2 = Authz.cascadePlan schema b.rows fuel entry.1 entry.2 := by
  have hwb := hg.wellFormed hwa
  have agree : ∀ e : Table × Key, RefsFetched schema a e → ∀ r ∈ schema.constraints.references, r.target = e.1 →
      Authz.referencing a.rows r ⟨e.1, e.2⟩ = Authz.referencing b.rows r ⟨e.1, e.2⟩ := by
    intro e hf r hr ht
    exact Nyxis.Materials.matchingRows_eq_of_agree (Cedar.Data.Map.wellFormed_correct.mp hwa)
      (Cedar.Data.Map.wellFormed_correct.mp hwb) (hg.rowsAgree ha hb (hf r hr ht))
  exact Authz.cascadePlan_eq schema a.rows b.rows fuel entry.1 entry.2 (agree entry hcov.1)
    (fun e he => agree (e.2.1, e.2.2) (hcov.2 e he))


/-- Every row of a cascade plan is a row of the state the plan was computed on. -/
theorem cascadePlan_found (schema : Authz.Schema) (s : Store) :
    ∀ (fuel : Nat) (t : Table) (k : Key), ∀ e ∈ Authz.cascadePlan schema s fuel t k,
      (Cedar.Data.Map.find? s ⟨e.2.1, e.2.2⟩).isSome = true
  | 0, _, _, e, he => by simp [Authz.cascadePlan] at he
  | fuel + 1, t, k, e, he => by
    simp only [Authz.cascadePlan, List.mem_flatMap] at he
    obtain ⟨r, -, he⟩ := he
    cases hod : r.onDelete with
    | restrict => simp [hod] at he
    | cascade action =>
      simp only [hod, List.mem_flatMap, List.mem_append, List.mem_singleton] at he
      obtain ⟨kv, hkv, he⟩ := he
      rcases he with he | he
      · exact cascadePlan_found schema s fuel r.table kv.1 e he
      · rw [he]
        have := ((Nyxis.Materials.mem_matchingRows_iff s r.table _ kv).mp hkv).1
        simp only [this, Option.isSome_some]

/-- **A closure is kept by later fetches under one snapshot.** If `out` keeps every answer of `k`, both are
    consistent with the same snapshot, and every entity reachable from the request on the rows of `k` has an answer
    in `k` (`Materials.closedAt`), the same holds on the rows of `out`: the reachable entities have the same rows
    and the same membership rows in both, so the reachable set is the same (`Materials.reach_eq`). -/
theorem Grows.closedAt {k out : Known} {full : Store} (hg : Grows k out) (hk : k.Consistent full)
    (ho : out.Consistent full) (ts : Cedar.Validation.Schema) (pc : Nyxis.Materials.ParentColumns)
    (mc : Nyxis.Materials.MembershipColumns) (req : Request) (level : Nat)
    (h : Nyxis.Materials.closedAt (Nyxis.Materials.entities ts pc mc k.rows) (k.knows ts mc) req level = true) :
    Nyxis.Materials.closedAt (Nyxis.Materials.entities ts pc mc out.rows) (out.knows ts mc) req level = true := by
  have hs := Nyxis.Materials.closedAt_spec h
  have hfind : ∀ u ∈ Entities.sliceAtLevel.sliceAtLevel (Nyxis.Materials.entities ts pc mc k.rows)
      req.sliceEUIDs level,
      (Nyxis.Materials.entities ts pc mc k.rows).find? u = (Nyxis.Materials.entities ts pc mc out.rows).find? u := by
    intro u hu
    have hkn := hs u hu
    simp only [Known.knows, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hkn
    apply Nyxis.Materials.entities_find?_eq
    · intro htab
      rcases hkn with hno | ⟨hd, _⟩
      · rw [hno] at htab; cases htab
      · exact (hg.find?_eq hk ho hd).symm
    · intro htab m hm
      rcases hkn with hno | ⟨_, hcm⟩
      · rw [hno] at htab; cases htab
      · simp only [Known.coversMemberships, List.all_eq_true, List.contains_iff_mem] at hcm
        exact hg.rowsAgree hk ho (hcm m hm)
  unfold Nyxis.Materials.closedAt
  rw [← Nyxis.Materials.reach_eq _ _ _ level hfind]
  exact Cedar.Data.Set.all_eq_true.mpr fun u hu => hg.knows ts mc (hs u hu)

/-- Under the same premises, the run-time check `Authz.coversOp` of an operation other than an insert that passes
    on `k` passes on `out`. (For an insert the decision's entities include the proposed row; not stated.) -/
theorem Grows.coversOp {k out : Known} {full : Store} (hg : Grows k out) (hk : k.Consistent full)
    (ho : out.Consistent full) (schema : Authz.Schema) (policies : Policies) (principal : Principal)
    (generated : Generated) (action : EntityUID) (op : Operation) (hni : ∀ t key row, op ≠ .insert t key row)
    (h : Authz.coversOp schema policies k principal generated action op = true) :
    Authz.coversOp schema policies out principal generated action op = true := by
  have je : ∀ s, judgementEntities schema principal s op
      = Nyxis.Materials.entities schema.types schema.parents schema.memberships s := by
    intro s
    cases op <;> first | rfl | exact absurd rfl (hni _ _ _)
  unfold Authz.coversOp at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨hg.decided h.1, ?_⟩
  have h2 := h.2
  cases hl : Nyxis.Materials.levelOf policies schema.types with
  | none => rfl
  | some level =>
    rw [hl] at h2
    simp only [je] at h2 ⊢
    exact hg.closedAt hk ho _ _ _ _ _ h2

/-- **What the closure loops of a delete establish, stage by stage.** If the actual `load` terminates normally for
    an action whose declared effect is a delete, while every SELECT reads one snapshot (`ReadsSnapshot`, a premise
    about the external DB and the core's decoding of its answers), the schema value passes `Authz.cascadeBounded`, and the target table is declared in the
    type environment, then there is a record `closed` (in the proof, the one the closure of the operation returned, whose plan is the
    list the actual fold iterates; the statement gives it by existence and does not name it) such that:
    the returned record keeps every answer of `closed`; the deletion plan computed on the rows of `closed`
    is the plan computed on the returned rows, the one the run-time check uses;
    `closed` passes `Authz.coversOp` for the delete; and for every row of the plan there is an intermediate record
    (in the proof, the one the closure of that row returned) that passes `Authz.coversOp` for the delete of that row. Each closure
    closes within its `level + 1` rounds (`closeOp_covers_of_snapshot`; `hmt`: membership rows are declared only for
    tables). -/
theorem load_delete_closures (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind = .delete)
    (hb : Authz.cascadeBounded schema = true)
    (hty : (schema.types.ets.find? effect.table).isSome = true) :
    ∃ closed, Grows closed out ∧ closed.Consistent full ∧
      Authz.deletePlan schema closed.rows (.delete effect.table key)
        = Authz.deletePlan schema out.rows (.delete effect.table key) ∧
      coversOp schema policies closed principal generated action (.delete effect.table key) = true ∧
      ∀ e ∈ Authz.deletePlan schema out.rows (.delete effect.table key),
        ∃ mid, Grows closed mid ∧ Grows mid out ∧ mid.Consistent full ∧
          coversOp schema policies mid principal generated e.1 (.delete e.2.1 e.2.2) = true := by
  have co := (load_consistent schema policies select hsnap principal generated action key values query
    w w' out hW h).2
  have hempty : Known.empty.Consistent full := by
    refine ⟨?_, ?_, ?_⟩
    · intro uid row hf
      cases hf
    · intro uid hu
      cases hu
    · intro tf htf
      cases htf
  have hwfe : Known.empty.rows.wellFormed = true :=
    Cedar.Data.Map.wellFormed_correct.mpr Cedar.Data.Map.wf_empty
  have hop : Operation.ofEffect effect key values = .delete effect.table key := by
    simp [Operation.ofEffect, hk]
  unfold load at h
  simp only [he, hk, hop] at h
  change EST.bind _ _ w = .ok out w' at h
  unfold EST.bind at h
  split at h
  · rename_i base wb hb'
    change EST.bind _ _ wb = .ok out w' at h
    unfold EST.bind at h
    split at h
    · rename_i target wt ht
      change EST.bind _ _ wt = .ok out w' at h
      unfold EST.bind at h
      split at h
      · rename_i integrity wi hi
        change EST.bind _ _ wi = .ok out w' at h
        unfold EST.bind at h
        split at h
        · rename_i closed wc hc
          dsimp only at h
          have c1 := lookup_consistent schema select hsnap Known.empty principal.uid w wb base hb' hW hempty
          have c2 := lookup_consistent schema select hsnap base _ wb wt target ht c1.1 c1.2
          have c3 := loadIntegrity_consistent schema select hsnap target _ wt wi integrity hi c2.1 c2.2
          have c4 := closeOp_consistent schema select hsnap principal generated action _ _ _
            integrity wi wc closed hc c3.1 c3.2
          have g4 := closeOp_grows schema select principal generated action _ _ _ integrity wi wc closed hc
          have gout := deletePlanFold_grows schema select principal generated _ _ closed wc w' out h
          have hwc : closed.rows.wellFormed = true :=
            g4.wellFormed ((loadIntegrity_grows schema select target _ wt wi integrity hi).wellFormed
              ((lookup_grows schema select _ _ wb wt target ht).wellFormed
                ((lookup_grows schema select _ _ w wb base hb').wellFormed hwfe)))
          have hcov : ∀ j, CascadeCovered schema closed j (effect.table, key) := by
            rcases loadIntegrity_delete_covers schema select hsnap target effect.table key wt wi integrity hi
              c2.1 c2.2 closed g4 c4.2 with hcov | hchain
            · exact hcov
            · exact absurd hchain (not_cascadeChain_of_bounded schema full _ hb)
          have hplan : Authz.deletePlan schema closed.rows (.delete effect.table key)
              = Authz.deletePlan schema out.rows (.delete effect.table key) := by
            simp only [Authz.deletePlan, Authz.cascadePlanOf]
            rw [cascadePlan_stable schema closed out c4.2 co gout hwc (Authz.cascadeFuel schema)
              (effect.table, key) (hcov _)]
          refine ⟨closed, gout, c4.2, hplan, ?_, ?_⟩
          · exact closeOp_covers_of_snapshot schema policies select hsnap hmt principal generated action _
              integrity wi _ _ hc c3.1 c3.2
              ((loadIntegrity_grows schema select target _ wt wi integrity hi).decided
                (lookup_decided schema select base _ wb wt target ht hty))
          · intro e hmem
            rw [← hplan] at hmem
            obtain ⟨l₁, l₂, start, ws, mid, wm, hl, hp, hs, ht'⟩ := foldlM_split _ e _ closed wc w' out h hmem
            have gp := deletePlanFold_grows schema select principal generated _ l₁ closed wc ws start hp
            have cp := deletePlanFold_consistent schema select hsnap principal generated _ l₁ closed wc ws start hp
              c4.1 c4.2
            have gs := closeOp_grows schema select principal generated e.1 _ _ _ start ws wm mid hs
            have cs := closeOp_consistent schema select hsnap principal generated e.1 _ _ _
              start ws wm mid hs cp.1 cp.2
            have gt := deletePlanFold_grows schema select principal generated _ l₂ mid wm w' out ht'
            refine ⟨mid, gp.trans gs, gt, cs.2, ?_⟩
            refine closeOp_covers_of_snapshot schema policies select hsnap hmt principal generated e.1 _
              start ws _ _ hs cp.1 cp.2 (gp.decided ?_)
            have hfound := cascadePlan_found schema closed.rows _ _ _ e (Authz.mem_dedupePlan _ _ hmem)
            simp only [Known.decided, Operation.target, hfound, Bool.true_or]
        · cases h
      · cases h
    · cases h
  · cases h


/-- **The closures of a delete hold on the returned record, before any removal.** Under the premises of
    `load_delete_closures`, the record the actual `load` returns passes `Authz.coversOp` for the delete itself and
    for the delete of every row of the deletion plan computed on the returned rows. This is not yet
    `Authz.coversStep` of a delete: the run-time check evaluates the delete of each plan row on the record after
    removing the previous plan rows (`Authz.coversCascade`) and the delete itself after removing all of them
    (`Known.removeAll`); `load_delete_coversStep` derives that from this theorem. -/
theorem load_delete_coversOp (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind = .delete)
    (hb : Authz.cascadeBounded schema = true)
    (hty : (schema.types.ets.find? effect.table).isSome = true) :
    coversOp schema policies out principal generated action (.delete effect.table key) = true ∧
    ∀ e ∈ Authz.deletePlan schema out.rows (.delete effect.table key),
      coversOp schema policies out principal generated e.1 (.delete e.2.1 e.2.2) = true := by
  have co := (load_consistent schema policies select hsnap principal generated action key values query
    w w' out hW h).2
  obtain ⟨closed, gout, cc, -, hop, hplan⟩ := load_delete_closures schema policies select hsnap hmt principal
    generated action key values query w w' out effect hW h he hk hb hty
  refine ⟨?_, ?_⟩
  · exact gout.coversOp cc co schema policies principal generated action _ (by intro _ _ _ hh; cases hh) hop
  · intro e hmem
    obtain ⟨mid, -, gm, cm, hcl⟩ := hplan e hmem
    exact gm.coversOp cm co schema policies principal generated e.1 _ (by intro _ _ _ hh; cases hh) hcl

/-! ## The run-time check of a delete

The run-time check of a delete (`Authz.coversStep`) evaluates the delete of each plan row on the record after removing
the previous plan rows and the delete itself after removing all of them. Removing a row keeps a closure
(`Authz.closedAt_remove`), so the closures on the returned record (`load_delete_coversOp`) give the whole check. -/

/-- **A delete passes the run-time check.** If the actual `load` terminates normally for an action whose declared
    effect is a delete, while every SELECT reads one snapshot (`ReadsSnapshot`, a premise about the external DB and the core's decoding of its answers),
    membership rows are declared only for tables (`hmt`), the schema value passes `Authz.cascadeBounded`, and the
    target table is declared in the type environment, then the returned record passes `Authz.coversStep` — including
    the checks on the records after the removals (`Authz.coversCascade`, `Known.removeAll`). -/
theorem load_delete_coversStep (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind = .delete)
    (hb : Authz.cascadeBounded schema = true)
    (hty : (schema.types.ets.find? effect.table).isSome = true) :
    coversStep schema policies out principal generated action key values query = true := by
  obtain ⟨hop, hplan⟩ := load_delete_coversOp schema policies select hsnap hmt principal generated action key values
    query w w' out effect hW h he hk hb hty
  have hofe : Operation.ofEffect effect key values = .delete effect.table key := by
    simp [Operation.ofEffect, hk]
  unfold Authz.coversStep
  simp only [he, hk, hofe, Bool.and_eq_true]
  exact ⟨hop, Authz.coversIntegrity_delete schema policies out principal generated action _ _ hop hplan⟩

/-- **Both run-time checks of a delete.** Under the premises of `load_delete_coversStep`, the returned record passes
    `Authz.coversStep` and `Authz.coversFilters` — the two checks `PostgresRun.runStaged` makes before deciding. -/
theorem load_delete_covers (schema : Authz.Schema) (policies : Policies) (select : Select)
    {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hmt : ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [])
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) (hk : effect.kind = .delete)
    (hb : Authz.cascadeBounded schema = true)
    (hty : (schema.types.ets.find? effect.table).isSome = true) :
    coversStep schema policies out principal generated action key values query = true ∧
      Authz.coversFilters schema out action key values query = true :=
  ⟨load_delete_coversStep schema policies select hsnap hmt principal generated action key values query
      w w' out effect hW h he hk hb hty,
    load_delete_coversFilters_of_bounded schema policies select hsnap principal generated action
      key values query w w' out effect hW h he hk hb⟩

/-! ## The premises about the schema value follow from `validateSchema`

The coverage theorems above take premises about the schema value: membership rows are declared only for tables (`hmt`),
the type environment declares the operation's table (`hty`) and the target of every reference declaration (`href`), and
`Authz.cascadeBounded`. `PostgresShape.validateSchema` checks `Authz.cascadeBounded` and
`PostgresShape.declaredOnTables` and compares every table with the type environment, so its success gives all of them. -/

/-- For a schema value that passes `PostgresShape.validateSchema`, membership rows are declared only for tables: the
    premise `hmt` of the theorems above. -/
theorem memberships_of_validated (shape : PostgresShape.Shape) (schema : Authz.Schema)
    (hv : PostgresShape.validateSchema shape schema = .ok ()) :
    ∀ ty, isTable schema ty = false → (schema.memberships.lookup ty).getD [] = [] :=
  fun ty ht => PostgresShape.declaredOnTables_memberships schema
    (PostgresShape.validateSchema_declaredOnTables shape schema hv) ty ht

/-- For a schema value that passes `PostgresShape.validateSchema`, the type environment declares the table of every
    declared action's effect: the premise `hty` of the theorems above. -/
theorem effect_typed_of_validated (shape : PostgresShape.Shape) (schema : Authz.Schema)
    (hv : PostgresShape.validateSchema shape schema = .ok ())
    (action : EntityUID) (effect : Db.Effect) (he : schema.effectOf action = some effect) :
    (schema.types.ets.find? effect.table).isSome = true :=
  PostgresShape.validateSchema_table_typed shape schema hv _
    (PostgresShape.declaredOnTables_effect schema
      (PostgresShape.validateSchema_declaredOnTables shape schema hv) action effect he)

/-- For a schema value that passes `PostgresShape.validateSchema`, the type environment declares the target of every
    reference declaration: the premise `href` of the theorems above. -/
theorem references_typed_of_validated (shape : PostgresShape.Shape) (schema : Authz.Schema)
    (hv : PostgresShape.validateSchema shape schema = .ok ()) :
    ∀ r ∈ schema.constraints.references, (schema.types.ets.find? r.target).isSome = true :=
  fun r hr => PostgresShape.validateSchema_table_typed shape schema hv _
    (PostgresShape.declaredOnTables_reference schema
      (PostgresShape.validateSchema_declaredOnTables shape schema hv) r hr)

/-- **Both run-time checks pass for every declared effect.** If the schema value passed `PostgresShape.validateSchema`
    (the check every deployment carries a proof of) and the actual `load` terminates normally for an action with a
    declared effect while every SELECT reads one snapshot (`ReadsSnapshot`, a premise about the external DB and the core's decoding of its answers), then
    the returned record passes `Authz.coversStep` and `Authz.coversFilters` — the two checks `PostgresRun.runStaged`
    makes before deciding. The effect may be a list, an external effect, a read, an insert, an update or a delete.
    Not stated here: that `load` terminates normally, and anything about a run in which SELECTs read different
    snapshots. -/
theorem load_covers_of_validated (shape : PostgresShape.Shape) (schema : Authz.Schema) (policies : Policies)
    (select : Select) {full : Store} {W : Void IO.RealWorld → Prop} (hsnap : ReadsSnapshot schema select full W)
    (hv : PostgresShape.validateSchema shape schema = .ok ())
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (out : Known) (effect : Db.Effect) (hW : W w)
    (h : load schema policies select principal generated action key values query w = .ok out w')
    (he : schema.effectOf action = some effect) :
    coversStep schema policies out principal generated action key values query = true ∧
      Authz.coversFilters schema out action key values query = true := by
  have hmt := memberships_of_validated shape schema hv
  have hty := effect_typed_of_validated shape schema hv action effect he
  have href := references_typed_of_validated shape schema hv
  have hb := PostgresShape.validateSchema_cascadeBounded shape schema hv
  have hty' : (schema.types.ets.find? (Operation.ofEffect effect key values).target.ty).isSome = true := by
    rw [ofEffect_target]; exact hty
  by_cases hl : effect.kind = .list
  · exact ⟨load_list_covers schema policies select hsnap hmt principal generated action key values query
        w w' out effect hW h he hl,
      load_coversFilters schema policies select principal generated action key values query w w' out h
        (fun e he' => by rw [he] at he'; cases he'; exact .inl hl)⟩
  · by_cases hx : effect.kind.isExternal = true
    · exact ⟨load_external_covers_of_snapshot schema policies select hsnap hmt principal generated action key values
          query w w' out effect hW h he hx hty',
        load_coversFilters schema policies select principal generated action key values query w w' out h
          (fun e he' => by rw [he] at he'; cases he'; exact .inr hx)⟩
    · by_cases hd : effect.kind = .delete
      · exact load_delete_covers schema policies select hsnap hmt principal generated action key values query
          w w' out effect hW h he hd hb hty
      · refine load_write_covers schema policies select hsnap hmt principal generated action key values query
          w w' out effect hW h he hl ?_ hty' href
        intro t k
        unfold Operation.ofEffect
        cases hkind : effect.kind <;> simp [hkind, EffectKind.isExternal] at hd hx ⊢

/-! ## The SELECTs `load` hands to the boundary, whether it succeeds or fails

The theorems above describe a `load` that terminated normally. The ones below hold for every `load`, including one that
ended in an error part-way: its result — the fetched record or the error, and the IO state it ends in — is a function
of the boundary's answers to core-generated SELECTs only. -/

/-- The commands the acquisition of decision materials hands to the boundary: the core-generated filtered SELECT of one
    table (`PostgresSql.selectFiltered`), or the core-generated primary-key read of one entity
    (`PostgresSql.operation` of a `read`). -/
def Acquires (schema : Authz.Schema) (command : PostgresSql.Command) : Prop :=
  (∃ table filters, PostgresSql.selectFiltered schema table filters = .ok command) ∨
  (∃ uid : EntityUID, PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command)

/-- Two boundaries that are the same IO action on every command the acquisition generates. On any other command they
    may differ arbitrarily. -/
def Agree (schema : Authz.Schema) (select select' : Select) : Prop :=
  ∀ command, Acquires schema command → select command = select' command

theorem loadTable_agree (schema : Authz.Schema) (select select' : Select) (h : Agree schema select select') :
    loadTable schema select = loadTable schema select' := by
  funext k table filters
  unfold loadTable
  cases hg : PostgresSql.selectFiltered schema table filters with
  | error e => rfl
  | ok command => simp only [h command (.inl ⟨table, filters, hg⟩)]

theorem loadMemberships_agree (schema : Authz.Schema) (select select' : Select) (h : Agree schema select select') :
    loadMemberships schema select = loadMemberships schema select' := by
  funext k uid
  unfold loadMemberships
  rw [loadTable_agree schema select select' h]

theorem lookup_agree (schema : Authz.Schema) (select select' : Select) (h : Agree schema select select') :
    lookup schema select = lookup schema select' := by
  funext k uid
  unfold lookup
  rw [loadMemberships_agree schema select select' h]
  cases hg : PostgresSql.operation schema (.read uid.ty uid.eid) with
  | error e => rfl
  | ok command => simp only [h command (.inr ⟨uid, hg⟩)]

theorem closeOp_agree (schema : Authz.Schema) (select select' : Select) (h : Agree schema select select')
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation) (level fuel : Nat) :
    closeOp schema select principal generated action op level fuel =
      closeOp schema select' principal generated action op level fuel := by
  induction fuel with
  | zero => funext k; rfl
  | succ fuel ih =>
    funext k
    simp only [closeOp, lookup_agree schema select select' h, ih]

theorem closeList_agree (schema : Authz.Schema) (select select' : Select) (h : Agree schema select select')
    (principal : Principal) (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key)
    (level fuel : Nat) :
    closeList schema select principal generated action table keys level fuel =
      closeList schema select' principal generated action table keys level fuel := by
  induction fuel with
  | zero => funext k; rfl
  | succ fuel ih =>
    funext k
    simp only [closeList, lookup_agree schema select select' h, ih]

theorem loadUnique_agree (schema : Authz.Schema) (select select' : Select) (h : Agree schema select select') :
    loadUnique schema select = loadUnique schema select' := by
  funext k op
  unfold loadUnique
  rw [loadTable_agree schema select select' h]

theorem loadReferences_agree (schema : Authz.Schema) (select select' : Select) (h : Agree schema select select') :
    loadReferences schema select = loadReferences schema select' := by
  funext k op
  unfold loadReferences
  rw [lookup_agree schema select select' h]

theorem loadCascade_agree (schema : Authz.Schema) (select select' : Select) (h : Agree schema select select')
    (fuel : Nat) : loadCascade schema select fuel = loadCascade schema select' fuel := by
  induction fuel with
  | zero => funext k frontier; rfl
  | succ fuel ih =>
    funext k frontier
    simp only [loadCascade, loadTable_agree schema select select' h, ih]

theorem loadIntegrity_agree (schema : Authz.Schema) (select select' : Select) (h : Agree schema select select') :
    loadIntegrity schema select = loadIntegrity schema select' := by
  funext k op
  unfold loadIntegrity
  rw [loadUnique_agree schema select select' h, loadReferences_agree schema select select' h]
  simp only [loadCascade_agree schema select select' h]

/-- The actual `load` depends on the boundary only through its answers to core-generated SELECTs. If two boundaries are
    the same IO action on every command that is the core-generated filtered SELECT of some table or the core-generated
    primary-key read of some entity (`Acquires`), then `load` over one and `load` over the other are the same IO
    action: from every IO state they end alike — in the same fetched record or in the same error, and in the same IO
    state. No premise about termination: this covers a `load` that failed part-way as much as one that succeeded.
    Not stated: how many SELECTs a failed `load` issued before failing, or in which order (the traces above state that
    for normal termination), and what PostgreSQL does with a SELECT. -/
theorem load_agree (schema : Authz.Schema) (policies : Policies) (select select' : Select)
    (h : Agree schema select select') (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) :
    load schema policies select principal generated action key values query =
      load schema policies select' principal generated action key values query := by
  unfold load
  simp only [loadTable_agree schema select select' h, lookup_agree schema select select' h,
    loadIntegrity_agree schema select select' h, closeOp_agree schema select select' h,
    closeList_agree schema select select' h]

open Classical in
/-- The same boundary, except that it refuses — without calling the given one — every command that is not a
    core-generated SELECT of the acquisition. Used only to state `load_confined` and, through
    `PostgresRun.confinedDriver`, `PostgresRun.runStaged_confined` / `process_confined`; nothing executes it. -/
noncomputable def confined (schema : Authz.Schema) (select : Select) : Select := fun command =>
  if Acquires schema command then select command else invalid

theorem confined_agree (schema : Authz.Schema) (select : Select) : Agree schema select (confined schema select) := by
  intro command hc
  unfold confined
  simp only [hc, ↓reduceIte]

/-- The actual `load` never needs the boundary for anything but a core-generated SELECT, on any path. Replacing the
    boundary by the one that refuses every other command without issuing it (`confined`) changes nothing: `load` is the
    same IO action, so a `load` that ended in an error ends in the same error and the same IO state over the refusing
    boundary, and so does one that succeeded. This is an equality of IO actions, not a trace: it does not state
    which commands a `load` handed to the boundary. -/
theorem load_confined (schema : Authz.Schema) (policies : Policies) (select : Select) (principal : Principal)
    (generated : Generated) (action : EntityUID) (key : Key) (values : Row) (query : ListQuery) :
    load schema policies select principal generated action key values query =
      load schema policies (confined schema select) principal generated action key values query :=
  load_agree schema policies select _ (confined_agree schema select) principal generated action key values query

/-- The text of every command of the acquisition is read by `PostgresSql.ReadUnreserved`: outside its quoted names
    it has no `.` other than one directly after a quoted name, and no name written directly after `"public".` is the
    name of one of nyxis's reserved tables. From the generators' own theorems
    (`PostgresSql.selectFiltered_readUnreserved`, `PostgresSql.operation_readUnreserved`); the premise is only that
    the command is one of `Acquires`. -/
theorem Acquires.readUnreserved {schema : Authz.Schema} {command : PostgresSql.Command}
    (h : Acquires schema command) : PostgresSql.ReadUnreserved command.sql := by
  rcases h with ⟨table, filters, h⟩ | ⟨uid, h⟩
  · exact PostgresSql.selectFiltered_readUnreserved _ _ _ _ h
  · exact PostgresSql.operation_readUnreserved _ _ _ h

/-- `load_agree` with the commands named by their texts alone: if two boundaries are the same IO action on every
    command whose text is read by `PostgresSql.ReadUnreserved`, then `load` over one and `load` over the other are the
    same IO action. So the actual `load`, on any path, depends on the boundary only through its answers to commands
    with such a text. This is an equality of IO actions, not a record of calls, and it is about the reading of
    `PostgresSql.lean`, not PostgreSQL's reading of the text. -/
theorem load_readUnreserved (schema : Authz.Schema) (policies : Policies) (select select' : Select)
    (h : ∀ command, PostgresSql.ReadUnreserved command.sql → select command = select' command)
    (principal : Principal) (generated : Generated) (action : EntityUID) (key : Key) (values : Row)
    (query : ListQuery) :
    load schema policies select principal generated action key values query =
      load schema policies select' principal generated action key values query :=
  load_agree schema policies select select' (fun command hc => h command hc.readUnreserved) principal generated
    action key values query

/-! ## Where a failed fetch step stopped

`load_confined` says that `load` is the same IO action over `confined`, the boundary that refuses every command that
is not a core-generated SELECT of the acquisition; it says
neither which commands a failed `load` handed to its boundary nor where it stopped. The theorems
below state that for the three innermost steps — the fetch of one table, the membership fetches of one entity, and the
point lookup of one entity: a step that ended with an error stopped at one place, with the error of the
boundary's SELECT, of the extraction of its result, or the fixed refusal of this file, and nothing after that place
ran. After them come the three folds over those steps (the point lookups of a list of entities, the uniqueness
fetches and the reference lookups): a failed fold stopped at one element, after the elements before it
completed in order. Then the closure loops and the deletion-plan fold over them: a failed loop stopped in one
round, after the rounds before it completed (`ClosureFailed`), and a failed deletion-plan fold in the closure of
one entry. Last come the cascade fetches: a failed cascade acquisition stopped in one step, after the steps
before it completed (`CascadeFailed`), in the inner loop of one frontier entry, at the fetch for one
reference declaration. At the end `loadIntegrity` and `load` itself compose them: a failed integrity acquisition
stopped in one of its three acquisitions (`IntegrityFailed`), and a failed `load` in one stage, after
the stages before it completed (`LoadFailed`). That the place, element, round, step or stage is one only is not stated
by these predicates and existence theorems: it is stated for the named forms (the `to_at` theorems with the
`At.unique` / `stop_unique` theorems at the end of this file). -/

/-- Where a table fetch that ended with an error stopped. The filter was not recorded yet, and one of: the
    SELECT could not be generated (the fixed error, the IO state unchanged, the boundary not called); the boundary's
    SELECT failed (its error); the extraction of the Reader it returned failed (`PostgresResult.ExtractFailed`); or
    the extracted result did not decode to rows (the fixed error, from the state the extraction left). -/
inductive LoadTableFailed (schema : Authz.Schema) (select : Select) (k : Known) (table : Table)
    (filters : List Filter) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | generate (err) :
      k.fetched.contains (table, filters) = false →
      PostgresSql.selectFiltered schema table filters = .error err →
      e = IO.userError "Invalid PostgreSQL materials acquisition" → w' = w →
      LoadTableFailed schema select k table filters w e w'
  | select (command) :
      k.fetched.contains (table, filters) = false →
      PostgresSql.selectFiltered schema table filters = .ok command →
      select command w = .error e w' →
      LoadTableFailed schema select k table filters w e w'
  | extract (command reader wm) :
      k.fetched.contains (table, filters) = false →
      PostgresSql.selectFiltered schema table filters = .ok command →
      select command w = .ok reader wm →
      PostgresResult.ExtractFailed schema table reader wm e w' →
      LoadTableFailed schema select k table filters w e w'
  | decode (command reader wm result err) :
      k.fetched.contains (table, filters) = false →
      PostgresSql.selectFiltered schema table filters = .ok command →
      select command w = .ok reader wm →
      PostgresResult.extract schema table reader wm = .ok result w' →
      PostgresSnapshot.tableRows schema table result = .error err →
      e = IO.userError "Invalid PostgreSQL materials acquisition" →
      LoadTableFailed schema select k table filters w e w'

/-- If the actual table fetch ends with an error, it stopped at one place of `LoadTableFailed`. In particular
    a fetch whose filter is already recorded does not fail, the boundary was called at most once and only with the
    core-generated SELECT for exactly this table and these filters, and no record was returned. That the place
    is one only is stated for the named form `LoadTableFailed.At` (`loadTable_error_unique` below), and every case
    of this predicate is a named place (`LoadTableFailed.to_at`, at the end of this file). What the external DB did is not stated. -/
theorem loadTable_error (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadTable schema select k table filters w = .error e w') :
    LoadTableFailed schema select k table filters w e w' := by
  unfold loadTable at h
  split at h
  · change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  · rename_i hc
    have hc' : k.fetched.contains (table, filters) = false := Bool.eq_false_iff.mpr hc
    cases hg : PostgresSql.selectFiltered schema table filters with
    | error err =>
      simp only [hg] at h
      change EST.Out.error _ w = EST.Out.error e w' at h
      cases h
      exact .generate err hc' hg rfl rfl
    | ok command =>
      simp only [hg] at h
      change EST.bind _ _ w = .error e w' at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hs | ⟨reader, wm, hs, h2⟩
      · exact .select command hc' hg hs
      · change EST.bind _ _ wm = .error e w' at h2
        rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with he | ⟨result, wn, he, h3⟩
        · exact .extract command reader wm hc' hg hs
            (PostgresResult.extract_error schema table reader wm w' e he)
        · cases hr : PostgresSnapshot.tableRows schema table result with
          | error err =>
            simp only [hr] at h3
            change EST.Out.error _ wn = EST.Out.error e w' at h3
            cases h3
            exact .decode command reader wm result err hc' hg hs he hr rfl
          | ok rows =>
            simp only [hr] at h3
            change EST.Out.ok _ _ = EST.Out.error _ _ at h3
            cases h3

/-- Where a fold of membership fetches that ended with an error stopped: at the fetch for one declaration,
    after the fetches for the declarations before it completed in order (`MembershipTrace`), with that one fetch's
    failure (`LoadTableFailed`). No fetch was made for a declaration after it. -/
def MembershipsFailed (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (ms : List Nyxis.Materials.Membership) (k : Known) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop :=
  ∃ before m after mid wm, ms = before ++ m :: after ∧
    MembershipTrace schema select uid before k w mid wm ∧
    LoadTableFailed schema select mid m.table (m.filterOf uid) wm e w'

/-- If the actual membership fold ends with an error, it stopped at one declaration (`MembershipsFailed`). -/
theorem membershipFold_error (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (ms : List Nyxis.Materials.Membership) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : ms.foldlM (fun k m => loadTable schema select k m.table (m.filterOf uid)) k w = .error e w') :
    MembershipsFailed schema select uid ms k w e w' := by
  unfold MembershipsFailed
  induction ms generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | cons m ms ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
    · exact ⟨[], m, ms, k, w, rfl, .nil _ _,
        loadTable_error schema select k m.table (m.filterOf uid) w w' e h1⟩
    · obtain ⟨before, m', after, mid', wk, hxs, htrace, hfail⟩ := ih mid wm h2
      refine ⟨m :: before, m', after, mid', wk, by rw [hxs]; rfl, ?_, hfail⟩
      rcases loadTable_success schema select k m.table (m.filterOf uid) w wm mid hs with
        ⟨hc, hmid, hw⟩ | ⟨hc, command, reader, wr, result, rows, hg, hselect, he, hr, hmid⟩
      · rw [hmid, hw] at htrace
        exact .cached hc htrace
      · rw [hmid] at htrace
        exact .fetched hc hg hselect he hr htrace

/-- If the actual membership acquisition of one entity ends with an error, it stopped at one of the schema's
    declarations for that entity's type, after the fetches for the declarations before it. -/
theorem loadMemberships_error (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadMemberships schema select k uid w = .error e w') :
    MembershipsFailed schema select uid ((schema.memberships.lookup uid.ty).getD []) k w e w' :=
  membershipFold_error schema select uid _ k w w' e h

/-- Where the primary-key read of a point lookup that ended with an error stopped. One of: the read could not
    be generated (the fixed error, the IO state unchanged, the boundary not called); the boundary's SELECT failed (its
    error); the extraction of the Reader it returned failed (`PostgresResult.ExtractFailed`); the extracted result did
    not decode to rows; or the decoded rows were neither no row nor exactly one row with the requested primary key
    (the last two: the fixed error, from the state the extraction left). -/
inductive PointReadFailed (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | generate (err) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .error err →
      e = IO.userError "Invalid PostgreSQL materials acquisition" → w' = w →
      PointReadFailed schema select uid w e w'
  | select (command) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
      select command w = .error e w' →
      PointReadFailed schema select uid w e w'
  | extract (command reader wm) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
      select command w = .ok reader wm →
      PostgresResult.ExtractFailed schema uid.ty reader wm e w' →
      PointReadFailed schema select uid w e w'
  | decode (command reader wm result err) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
      select command w = .ok reader wm →
      PostgresResult.extract schema uid.ty reader wm = .ok result w' →
      PostgresSnapshot.tableRows schema uid.ty result = .error err →
      e = IO.userError "Invalid PostgreSQL materials acquisition" →
      PointReadFailed schema select uid w e w'
  | shape (command reader wm result rows) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
      select command w = .ok reader wm →
      PostgresResult.extract schema uid.ty reader wm = .ok result w' →
      PostgresSnapshot.tableRows schema uid.ty result = .ok rows →
      rows ≠ [] → (∀ row, rows ≠ [(uid, row)]) →
      e = IO.userError "Invalid PostgreSQL materials acquisition" →
      PointReadFailed schema select uid w e w'

/-- If the actual point lookup ends with an error, the entity was not answered yet and its type is a table, and the
    lookup stopped at one place: at the primary-key read (`PointReadFailed`; only when the row's existence was
    undecided, and then the membership fetches did not run), or at the membership fetches (`MembershipsFailed`) that
    follow either the already decided record or a completed and checked primary-key read. So a lookup of an entity
    that is already answered, or whose type is not a table, does not fail. That the place is one only is stated for the
    named form `LookupFailed.At` (`lookup_error_unique` below), and every case of this predicate is a named place
    (`LookupFailed.to_at`, at the end of this file).
    What the external DB did is not stated. -/
theorem lookup_error (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : lookup schema select k uid w = .error e w') :
    k.knows schema.types schema.memberships uid = false ∧ isTable schema uid.ty = true ∧
    ((k.decided uid = false ∧ PointReadFailed schema select uid w e w') ∨
     (∃ mid wm,
       MembershipsFailed schema select uid ((schema.memberships.lookup uid.ty).getD []) mid wm e w' ∧
       ((k.decided uid = true ∧ mid = k ∧ wm = w) ∨
        (k.decided uid = false ∧ ∃ command reader wn result rows,
          PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
          select command w = .ok reader wn ∧
          PostgresResult.extract schema uid.ty reader wn = .ok result wm ∧
          PostgresSnapshot.tableRows schema uid.ty result = .ok rows ∧
          ((rows = [] ∧ mid = { k with absent := uid :: k.absent }) ∨
           (∃ row, rows = [(uid, row)] ∧ mid = { k with rows := k.rows.put uid.ty uid.eid row })))))) := by
  unfold lookup at h
  split at h
  · change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  · rename_i hk
    split at h
    · change EST.Out.ok _ w = EST.Out.error e w' at h
      cases h
    · rename_i ht
      refine ⟨Bool.eq_false_iff.mpr hk, by simpa using ht, ?_⟩
      split at h
      · rename_i hd
        have hm : loadMemberships schema select k uid w = .error e w' := h
        exact .inr ⟨k, w, loadMemberships_error schema select k uid w w' e hm, .inl ⟨hd, rfl, rfl⟩⟩
      · rename_i hd
        have hd' : k.decided uid = false := Bool.eq_false_iff.mpr hd
        cases hg : PostgresSql.operation schema (.read uid.ty uid.eid) with
        | error err =>
          simp only [hg] at h
          change EST.Out.error _ w = EST.Out.error e w' at h
          cases h
          exact .inl ⟨hd', .generate err hg rfl rfl⟩
        | ok command =>
          simp only [hg] at h
          change EST.bind _ _ w = .error e w' at h
          rcases (IOTrace.bind_error _ _ _ _ _).mp h with hs | ⟨reader, wn, hs, h2⟩
          · exact .inl ⟨hd', .select command hg hs⟩
          · change EST.bind _ _ wn = .error e w' at h2
            rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with he | ⟨result, wm, he, h3⟩
            · exact .inl ⟨hd', .extract command reader wn hg hs
                (PostgresResult.extract_error schema uid.ty reader wn w' e he)⟩
            · cases hr : PostgresSnapshot.tableRows schema uid.ty result with
              | error err =>
                simp only [hr] at h3
                change EST.Out.error _ wm = EST.Out.error e w' at h3
                cases h3
                exact .inl ⟨hd', .decode command reader wn result err hg hs he hr rfl⟩
              | ok rows =>
                simp only [hr] at h3
                cases rows with
                | nil =>
                  have hm : loadMemberships schema select { k with absent := uid :: k.absent } uid wm =
                      .error e w' := h3
                  exact .inr ⟨_, wm, loadMemberships_error schema select _ uid wm w' e hm,
                    .inr ⟨hd', command, reader, wn, result, [], rfl, hs, he, hr, .inl ⟨rfl, rfl⟩⟩⟩
                | cons pair rest =>
                  rcases pair with ⟨u, row⟩
                  cases rest with
                  | cons next tail =>
                    change EST.Out.error _ wm = EST.Out.error e w' at h3
                    cases h3
                    exact .inl ⟨hd', .shape command reader wn result _ hg hs he hr
                      (by simp) (fun r hh => by simp at hh) rfl⟩
                  | nil =>
                    dsimp only at h3
                    split at h3
                    · rename_i hu
                      have hu' : u = uid := by simpa using hu
                      rw [hu'] at hr
                      have hm : loadMemberships schema select
                          { k with rows := k.rows.put uid.ty uid.eid row } uid wm = .error e w' := h3
                      exact .inr ⟨_, wm, loadMemberships_error schema select _ uid wm w' e hm,
                        .inr ⟨hd', command, reader, wn, result, [(uid, row)], rfl, hs, he, hr,
                          .inr ⟨row, rfl, rfl⟩⟩⟩
                    · rename_i hu
                      change EST.Out.error _ wm = EST.Out.error e w' at h3
                      cases h3
                      exact .inl ⟨hd', .shape command reader wn result _ hg hs he hr
                        (by simp)
                        (fun r hh => hu (by
                          have hpair := (Prod.mk.inj (List.cons.inj hh).1).1
                          simp [hpair]))
                        rfl⟩

/-- Where a point lookup that ended with an error stopped: the conclusion of `lookup_error`, as one name for the
    folds below. The entity was not answered yet and its type is a table, and the lookup stopped either at the
    primary-key read (`PointReadFailed`) or at the membership fetches (`MembershipsFailed`) that follow the already
    decided record or a completed and checked primary-key read. -/
def LookupFailed (schema : Authz.Schema) (select : Select) (k : Known) (uid : EntityUID)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  k.knows schema.types schema.memberships uid = false ∧ isTable schema uid.ty = true ∧
  ((k.decided uid = false ∧ PointReadFailed schema select uid w e w') ∨
   (∃ mid wm,
     MembershipsFailed schema select uid ((schema.memberships.lookup uid.ty).getD []) mid wm e w' ∧
     ((k.decided uid = true ∧ mid = k ∧ wm = w) ∨
      (k.decided uid = false ∧ ∃ command reader wn result rows,
        PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
        select command w = .ok reader wn ∧
        PostgresResult.extract schema uid.ty reader wn = .ok result wm ∧
        PostgresSnapshot.tableRows schema uid.ty result = .ok rows ∧
        ((rows = [] ∧ mid = { k with absent := uid :: k.absent }) ∨
         (∃ row, rows = [(uid, row)] ∧ mid = { k with rows := k.rows.put uid.ty uid.eid row }))))))

/-- Where a fold of point lookups that ended with an error stopped: at the lookup of one entity of the list,
    after the lookups of the entities before it completed in order (`LookupTrace`), with that one lookup's failure
    (`LookupFailed`). No lookup was made for an entity after it. -/
def LookupsFailed (schema : Authz.Schema) (select : Select) (uids : List EntityUID) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before uid after mid wm, uids = before ++ uid :: after ∧
    LookupTrace schema select before k w mid wm ∧
    LookupFailed schema select mid uid wm e w'

/-- If the actual point-lookup fold ends with an error, it stopped at one entity (`LookupsFailed`). This is
    the fold a round of the closure loops runs (`closeOp_error` and `closeList_error` below build on it). -/
theorem lookupFold_error (schema : Authz.Schema) (select : Select)
    (uids : List EntityUID) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : uids.foldlM (lookup schema select) k w = .error e w') :
    LookupsFailed schema select uids k w e w' := by
  unfold LookupsFailed
  induction uids generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | cons uid uids ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
    · exact ⟨[], uid, uids, k, w, rfl, .nil _ _, lookup_error schema select k uid w w' e h1⟩
    · obtain ⟨before, uid', after, mid', wk, hxs, htrace, hfail⟩ := ih mid wm h2
      exact ⟨uid :: before, uid', after, mid', wk, by rw [hxs]; rfl,
        .cons (lookup_step schema select k uid w wm mid hs) htrace, hfail⟩

/-- Where a fold of table fetches that ended with an error stopped: at the fetch for one table/filter pair of
    the list, after the fetches for the pairs before it completed in order (`FilterTrace`), with that one fetch's
    failure (`LoadTableFailed`). No fetch was made for a pair after it. -/
def FiltersFailed (schema : Authz.Schema) (select : Select) (tfs : List (Table × List Filter)) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before tf after mid wm, tfs = before ++ tf :: after ∧
    FilterTrace schema select before k w mid wm ∧
    LoadTableFailed schema select mid tf.1 tf.2 wm e w'

/-- If the actual table/filter fold ends with an error, it stopped at one pair (`FiltersFailed`). -/
theorem filterFold_error (schema : Authz.Schema) (select : Select)
    (tfs : List (Table × List Filter)) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : tfs.foldlM (fun k tf => loadTable schema select k tf.1 tf.2) k w = .error e w') :
    FiltersFailed schema select tfs k w e w' := by
  unfold FiltersFailed
  induction tfs generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | cons tf tfs ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
    · exact ⟨[], tf, tfs, k, w, rfl, .nil _ _, loadTable_error schema select k tf.1 tf.2 w w' e h1⟩
    · obtain ⟨before, tf', after, mid', wk, hxs, htrace, hfail⟩ := ih mid wm h2
      refine ⟨tf :: before, tf', after, mid', wk, by rw [hxs]; rfl, ?_, hfail⟩
      rcases loadTable_success schema select k tf.1 tf.2 w wm mid hs with
        ⟨hc, hmid, hw⟩ | ⟨hc, command, reader, wr, result, rows, hg, hselect, he, hr, hmid⟩
      · rw [hmid, hw] at htrace
        exact .cached hc htrace
      · rw [hmid] at htrace
        exact .fetched hc hg hselect he hr htrace

/-- If the actual uniqueness acquisition ends with an error, it stopped at one of the filters computed once
    from the input rows and the operation (`Authz.uniqueFilters`), after the fetches for the filters before it. -/
theorem loadUnique_error (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadUnique schema select k op w = .error e w') :
    FiltersFailed schema select (Authz.uniqueFilters schema k.rows op) k w e w' :=
  filterFold_error schema select _ k w w' e h

/-- Where a fold of reference lookups that ended with an error stopped: at the lookup of one present UID of
    the list, after the entries before it were handled in order (`ReferenceTrace`: an absent optional UID is skipped,
    a present one is looked up), with that one lookup's failure (`LookupFailed`). No lookup was made for an entry
    after it. -/
def ReferencesFailed (schema : Authz.Schema) (select : Select) (uids : List (Option EntityUID)) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before uid after mid wm, uids = before ++ some uid :: after ∧
    ReferenceTrace schema select before k w mid wm ∧
    LookupFailed schema select mid uid wm e w'

/-- If the actual optional-UID fold ends with an error, it stopped at one present UID
    (`ReferencesFailed`). -/
theorem referenceFold_error (schema : Authz.Schema) (select : Select)
    (uids : List (Option EntityUID)) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : (uids.foldlM (fun k o => match o with
      | some uid => lookup schema select k uid
      | none => pure k) k : IO Known) w = .error e w') :
    ReferencesFailed schema select uids k w e w' := by
  unfold ReferencesFailed
  induction uids generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | cons o uids ih =>
    cases o with
    | none =>
      simp only [List.foldlM_cons] at h
      obtain ⟨before, uid', after, mid', wk, hxs, htrace, hfail⟩ := ih k w h
      exact ⟨none :: before, uid', after, mid', wk, by rw [hxs]; rfl, .skipped htrace, hfail⟩
    | some uid =>
      simp only [List.foldlM_cons] at h
      change EST.bind _ _ w = .error e w' at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
      · exact ⟨[], uid, uids, k, w, rfl, .nil _ _, lookup_error schema select k uid w w' e h1⟩
      · obtain ⟨before, uid', after, mid', wk, hxs, htrace, hfail⟩ := ih mid wm h2
        exact ⟨some uid :: before, uid', after, mid', wk, by rw [hxs]; rfl,
          .lookedUp (lookup_step schema select k uid w wm mid hs) htrace, hfail⟩

/-- If the actual reference acquisition ends with an error, the operation proposes a row, and the acquisition stopped
    at one of the present UIDs computed once from that row (`Authz.referencedUIDs`), after the entries before
    it. So an operation that proposes no row does not fail here. -/
theorem loadReferences_error (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadReferences schema select k op w = .error e w') :
    ∃ t key new, op.newRow k.rows = some (t, key, new) ∧
      ReferencesFailed schema select (Authz.referencedUIDs schema t new) k w e w' := by
  unfold loadReferences at h
  cases hr : op.newRow k.rows with
  | none =>
    simp only [hr] at h
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | some row =>
    rcases row with ⟨t, key, new⟩
    simp only [hr] at h
    exact ⟨t, key, new, rfl, referenceFold_error schema select _ k w w' e h⟩

/-- Where a closure loop that ended with an error stopped. A loop with no rounds left does not fail, and neither does
    a round that finds nothing unanswered, so there is no constructor for them. `here`: the round found unanswered
    entities (`pending k`, recomputed from the record of that round) and its fold of point lookups failed
    (`LookupsFailed`). `later`: the round's lookups all completed in order (`LookupTrace`) and the loop failed in a
    later round, started from the record and the IO state that round left, with one round less. So the rounds before
    the failed one completed, one round failed, and no round ran after it. -/
inductive ClosureFailed (schema : Authz.Schema) (select : Select) (pending : Known → List EntityUID) :
    Nat → Known → Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop where
  | here {fuel k w uid uids e w'} :
      pending k = uid :: uids →
      LookupsFailed schema select (uid :: uids) k w e w' →
      ClosureFailed schema select pending (fuel + 1) k w e w'
  | later {fuel k w uid uids mid wm e w'} :
      pending k = uid :: uids →
      LookupTrace schema select (uid :: uids) k w mid wm →
      ClosureFailed schema select pending fuel mid wm e w' →
      ClosureFailed schema select pending (fuel + 1) k w e w'

/-- A failed closure loop failed in the lookup fold of one round: there is a record and an IO state at which the
    unanswered entities were not empty and the fold over exactly those entities failed. This forgets the rounds
    before it, which `ClosureFailed` keeps. -/
theorem ClosureFailed.round {schema : Authz.Schema} {select : Select} {pending : Known → List EntityUID}
    {fuel : Nat} {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ClosureFailed schema select pending fuel k w e w') :
    ∃ mid wm, pending mid ≠ [] ∧ LookupsFailed schema select (pending mid) mid wm e w' := by
  induction h with
  | here hm hf =>
    rename_i k w uid uids e w'
    exact ⟨k, w, by rw [hm]; exact List.cons_ne_nil _ _, by rw [hm]; exact hf⟩
  | later _ _ _ ih => exact ih

/-- If the actual operation-closure recursion ends with an error, it stopped in one round
    (`ClosureFailed`, with the unanswered entities `missing` recomputed per round). -/
theorem closeOp_error (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation)
    (level fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : closeOp schema select principal generated action op level fuel k w = .error e w') :
    ClosureFailed schema select (fun k => missing schema k principal generated action op level)
      fuel k w e w' := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | succ fuel ih =>
    rw [closeOp.eq_2] at h
    cases hm : missing schema k principal generated action op level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.error e w' at h
      cases h
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .error e w' at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
      · exact .here hm (lookupFold_error schema select _ k w w' e h1)
      · exact .later hm (lookupFold_success schema select _ k w wm mid hs) (ih mid wm h2)

/-- If the actual list-closure recursion ends with an error, it stopped in one round (`ClosureFailed`, with
    the union `missingList` for the fixed candidate keys recomputed per round). -/
theorem closeList_error (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (table : Table) (keys : List Key) (level fuel : Nat) (k : Known)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : closeList schema select principal generated action table keys level fuel k w = .error e w') :
    ClosureFailed schema select
      (fun k => missingList schema k principal generated action table keys level) fuel k w e w' := by
  induction fuel generalizing k w with
  | zero =>
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | succ fuel ih =>
    rw [closeList.eq_2] at h
    cases hm : missingList schema k principal generated action table keys level with
    | nil =>
      simp only [hm] at h
      change EST.Out.ok k w = EST.Out.error e w' at h
      cases h
    | cons uid uids =>
      simp only [hm] at h
      change EST.bind _ _ w = .error e w' at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
      · exact .here hm (lookupFold_error schema select _ k w w' e h1)
      · exact .later hm (lookupFold_success schema select _ k w wm mid hs) (ih mid wm h2)

/-- Where a deletion-plan fold that ended with an error stopped: in the closure of one entry of the supplied
    plan, after the closures of the entries before it completed in order (`DeletePlanTrace`), with that one closure's
    failure (`ClosureFailed`, for that entry's action and delete target). No closure ran for an entry after it. -/
def DeletePlanFailed (schema : Authz.Schema) (select : Select) (principal : Principal) (generated : Generated)
    (level : Nat) (entries : List (EntityUID × Table × Key)) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before entry after mid wm, entries = before ++ entry :: after ∧
    DeletePlanTrace schema select principal generated level before k w mid wm ∧
    ClosureFailed schema select
      (fun k => missing schema k principal generated entry.1 (.delete entry.2.1 entry.2.2) level)
      (level + 1) mid wm e w'

/-- If the actual deletion-plan fold ends with an error, it stopped in the closure of one entry
    (`DeletePlanFailed`). It does not assert that the supplied plan contains every required deletion. -/
theorem deletePlanFold_error (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (level : Nat)
    (entries : List (EntityUID × Table × Key)) (k : Known)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : (entries.foldlM (fun k e =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k) k : IO Known) w
        = .error e w') :
    DeletePlanFailed schema select principal generated level entries k w e w' := by
  unfold DeletePlanFailed
  induction entries generalizing k w with
  | nil =>
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | cons entry entries ih =>
    simp only [List.foldlM_cons] at h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
    · exact ⟨[], entry, entries, k, w, rfl, .nil _ _,
        closeOp_error schema select principal generated entry.1
          (.delete entry.2.1 entry.2.2) level (level + 1) k w w' e h1⟩
    · obtain ⟨before, entry', after, mid', wk, hxs, htrace, hfail⟩ := ih mid wm h2
      exact ⟨entry :: before, entry', after, mid', wk, by rw [hxs]; rfl,
        .cons (closeOp_success schema select principal generated entry.1
          (.delete entry.2.1 entry.2.2) level (level + 1) k w wm mid hs) htrace, hfail⟩

/-- If the actual body of the inner cascade loop ends with an error, its one table fetch — the rows referencing `uid`
    through the declaration `r` — failed (`LoadTableFailed`), from the record the body was given. Computing the next
    frontier from a fetched record does not fail. -/
theorem cascadeReference_error (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (r : Reference) (s : Known × List (Table × Key)) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : cascadeReference schema select uid r s w = .error e w') :
    LoadTableFailed schema select s.1 r.table (Reference.filterOf r.column uid) w e w' := by
  unfold cascadeReference at h
  change EST.bind _ _ w = .error e w' at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨k, wm, _, h2⟩
  · exact loadTable_error schema select s.1 r.table (Reference.filterOf r.column uid) w w' e h1
  · cases hd : r.onDelete <;> simp only [hd] at h2 <;>
      (change EST.Out.ok _ _ = EST.Out.error _ _ at h2; cases h2)

/-- Where the inner cascade loop of one removed row that ended with an error stopped: at the fetch for one of
    the given reference declarations, after the fetches for the declarations before it completed in order with their
    frontier extensions (`CascadeReferencesTrace`), with that one fetch's failure (`LoadTableFailed`). No fetch was
    made for a declaration after it. -/
def CascadeReferencesFailed (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (rs : List Reference) (s : Known × List (Table × Key))
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before r after mid wm, rs = before ++ r :: after ∧
    CascadeReferencesTrace schema select uid before s w mid wm ∧
    LoadTableFailed schema select mid.1 r.table (Reference.filterOf r.column uid) wm e w'

/-- If the actual inner cascade for-loop ends with an error, it stopped at one declaration
    (`CascadeReferencesFailed`). -/
theorem cascadeReferences_error (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (rs : List Reference) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : (forIn rs s (cascadeReference schema select uid) : IO _) w = .error e w') :
    CascadeReferencesFailed schema select uid rs s w e w' := by
  unfold CascadeReferencesFailed
  induction rs generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.error e w' at h
    cases h
  | cons r rs ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨step, wm, hs, h2⟩
    · exact ⟨[], r, rs, s, w, rfl, .nil _ _, cascadeReference_error schema select uid r s w w' e h1⟩
    · rcases cascadeReference_success schema select uid r s.1 s.2 w wm step hs with ⟨mid, trace, rfl⟩
      obtain ⟨before, r', after, mid', wk, hxs, htrace, hfail⟩ := ih _ wm h2
      exact ⟨r :: before, r', after, mid', wk, by rw [hxs]; rfl, .cons trace htrace, hfail⟩

/-- Where the outer cascade loop of one step that ended with an error stopped: in the inner loop of one entry
    of the frontier, after the inner loops of the entries before it completed in order (`CascadeFrontierTrace`), with
    that one inner loop's failure (`CascadeReferencesFailed`, over the declarations targeting that entry's table). No
    fetch was made for an entry after it. -/
def CascadeFrontierFailed (schema : Authz.Schema) (select : Select)
    (entries : List (Table × Key)) (s : Known × List (Table × Key))
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before entry after mid wm, entries = before ++ entry :: after ∧
    CascadeFrontierTrace schema select before s w mid wm ∧
    CascadeReferencesFailed schema select ⟨entry.1, entry.2⟩
      (schema.constraints.references.filter (·.target == entry.1)) mid wm e w'

/-- If the actual outer cascade for-loop ends with an error, it stopped in the inner loop of one frontier
    entry (`CascadeFrontierFailed`). -/
theorem cascadeFrontier_error (schema : Authz.Schema) (select : Select)
    (entries : List (Table × Key)) (s : Known × List (Table × Key))
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : (forIn entries s (cascadeFrontier schema select) : IO _) w = .error e w') :
    CascadeFrontierFailed schema select entries s w e w' := by
  unfold CascadeFrontierFailed
  induction entries generalizing s w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.error e w' at h
    cases h
  | cons entry entries ih =>
    simp only [List.forIn_cons] at h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨step, wm, hs, h2⟩
    · unfold cascadeFrontier at h1
      change EST.bind _ _ w = .error e w' at h1
      rcases (IOTrace.bind_error _ _ _ _ _).mp h1 with hi | ⟨mid, wr, _, h3⟩
      · exact ⟨[], entry, entries, s, w, rfl, .nil _ _,
          cascadeReferences_error schema select _ _ s w w' e hi⟩
      · change EST.Out.ok _ _ = EST.Out.error _ _ at h3
        cases h3
    · unfold cascadeFrontier at hs
      change EST.bind _ _ w = .ok step wm at hs
      unfold EST.bind at hs
      split at hs
      · rename_i mid wr hi
        change EST.Out.ok (.yield mid) wr = EST.Out.ok step wm at hs
        cases hs
        obtain ⟨before, entry', after, mid', wk, hxs, htrace, hfail⟩ := ih mid wm h2
        exact ⟨entry :: before, entry', after, mid', wk, by rw [hxs]; rfl,
          .cons (cascadeReferences_success schema select _ _ s w wm mid hi) htrace, hfail⟩
      · cases hs

/-- Where a cascade acquisition that ended with an error stopped. An acquisition with no steps left does not fail, and
    neither does the choice between stopping and continuing after a step, so there is no constructor for them.
    `here`: the outer loop of this step, started with an empty next frontier, failed (`CascadeFrontierFailed`).
    `later`: the outer loop of this step completed (`CascadeFrontierTrace`), the next frontier it produced was not
    empty, and the acquisition failed in a later step, started from the record, that frontier and the IO state this
    step left, with one step less. So the steps before the failed one completed, one step failed, and no step
    ran after it. -/
inductive CascadeFailed (schema : Authz.Schema) (select : Select) :
    Nat → Known → List (Table × Key) → Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop where
  | here {fuel k frontier w e w'} :
      CascadeFrontierFailed schema select frontier (k, []) w e w' →
      CascadeFailed schema select (fuel + 1) k frontier w e w'
  | later {fuel k frontier w mid next wm e w'} :
      CascadeFrontierTrace schema select frontier (k, []) w (mid, next) wm →
      next.isEmpty = false →
      CascadeFailed schema select fuel mid next wm e w' →
      CascadeFailed schema select (fuel + 1) k frontier w e w'

/-- A failed cascade acquisition failed in the outer loop of one step: there are a record, a frontier and an IO state
    at which that loop, started with an empty next frontier, failed. This forgets the steps before it, which
    `CascadeFailed` keeps. -/
theorem CascadeFailed.round {schema : Authz.Schema} {select : Select}
    {fuel : Nat} {k : Known} {frontier : List (Table × Key)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : CascadeFailed schema select fuel k frontier w e w') :
    ∃ mid step wm, CascadeFrontierFailed schema select step (mid, []) wm e w' := by
  induction h with
  | here hf => exact ⟨_, _, _, hf⟩
  | later _ _ _ ih => exact ih

/-- If the actual bounded cascade acquisition ends with an error, it stopped in one step (`CascadeFailed`). -/
theorem loadCascade_error (schema : Authz.Schema) (select : Select)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key))
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadCascade schema select fuel k frontier w = .error e w') :
    CascadeFailed schema select fuel k frontier w e w' := by
  induction fuel generalizing k frontier w with
  | zero =>
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | succ fuel ih =>
    rw [loadCascade.eq_2] at h
    change (do
      let s ← forIn frontier (k, []) (cascadeFrontier schema select)
      if s.2.isEmpty then pure s.1 else loadCascade schema select fuel s.1 s.2 : IO Known) w = .error e w' at h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
    · exact .here (cascadeFrontier_error schema select frontier (k, []) w w' e h1)
    · have trace := cascadeFrontier_success schema select frontier (k, []) w wm mid hs
      have h2' : (if mid.2.isEmpty then pure mid.1 else loadCascade schema select fuel mid.1 mid.2 : IO Known) wm
          = .error e w' := h2
      cases hn : mid.2.isEmpty with
      | true =>
        simp only [hn, ite_true] at h2'
        change EST.Out.ok mid.1 wm = EST.Out.error e w' at h2'
        cases h2'
      | false =>
        simp only [hn, Bool.false_eq_true, ite_false] at h2'
        exact .later trace hn (ih mid.1 mid.2 wm h2')

/-- A completed integrity acquisition: the conclusion of `loadIntegrity_success`, as one name for `LoadFailed`
    below. The uniqueness fetches completed (`FilterTrace`), then the reference lookups for the row the operation
    proposes in the record they left (`ReferenceTrace`; nothing when no row is proposed), then, only for a delete,
    the cascade fetches (`CascadeTrace`). -/
def IntegrityDone (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation)
    (w : Void IO.RealWorld) (out : Known) (w' : Void IO.RealWorld) : Prop :=
  ∃ unique wu references wr,
    FilterTrace schema select (Authz.uniqueFilters schema k.rows op) k w unique wu ∧
    ((op.newRow unique.rows = none ∧ references = unique ∧ wr = wu) ∨
      (∃ t key new, op.newRow unique.rows = some (t, key, new) ∧
        ReferenceTrace schema select (Authz.referencedUIDs schema t new)
          unique wu references wr)) ∧
    (match op with
    | .delete t key =>
      CascadeTrace schema select (Authz.cascadeFuel schema) references [(t, key)] wr out w'
    | _ => out = references ∧ w' = wr)

/-- Where an integrity acquisition that ended with an error stopped: in one of its three acquisitions, after
    the ones before it completed along the actual binds. `unique`: the uniqueness fetches failed (`FiltersFailed`).
    `references`: the uniqueness fetches completed, the operation proposes a row in the record they left, and the
    reference lookups for that row failed (`ReferencesFailed`). `cascade`: the uniqueness fetches and the reference
    acquisition completed, the operation is a delete, and the cascade acquisition, started from the record the
    reference acquisition left with the deleted row as its frontier, failed (`CascadeFailed`). An operation that is
    not a delete does not fail after its reference acquisition. -/
inductive IntegrityFailed (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | unique :
      FiltersFailed schema select (Authz.uniqueFilters schema k.rows op) k w e w' →
      IntegrityFailed schema select k op w e w'
  | references {unique wu t key new} :
      FilterTrace schema select (Authz.uniqueFilters schema k.rows op) k w unique wu →
      op.newRow unique.rows = some (t, key, new) →
      ReferencesFailed schema select (Authz.referencedUIDs schema t new) unique wu e w' →
      IntegrityFailed schema select k op w e w'
  | cascade {unique wu references wr t key} :
      FilterTrace schema select (Authz.uniqueFilters schema k.rows op) k w unique wu →
      ((op.newRow unique.rows = none ∧ references = unique ∧ wr = wu) ∨
        (∃ t key new, op.newRow unique.rows = some (t, key, new) ∧
          ReferenceTrace schema select (Authz.referencedUIDs schema t new) unique wu references wr)) →
      op = .delete t key →
      CascadeFailed schema select (Authz.cascadeFuel schema) references [(t, key)] wr e w' →
      IntegrityFailed schema select k op w e w'

/-- If the actual integrity acquisition ends with an error, it stopped in one of its three acquisitions
    (`IntegrityFailed`). -/
theorem loadIntegrity_error (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadIntegrity schema select k op w = .error e w') :
    IntegrityFailed schema select k op w e w' := by
  unfold loadIntegrity at h
  change EST.bind _ _ w = .error e w' at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨unique, wu, hu, h2⟩
  · exact .unique (loadUnique_error schema select k op w w' e h1)
  · have tu := loadUnique_success schema select k op w wu unique hu
    change EST.bind _ _ wu = .error e w' at h2
    rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with h3 | ⟨references, wr, hr, h4⟩
    · obtain ⟨t, key, new, hn, hf⟩ := loadReferences_error schema select unique op wu w' e h3
      exact .references tu hn hf
    · have tr := loadReferences_success schema select unique op wu wr references hr
      cases op with
      | delete t key =>
        exact .cascade tu tr rfl
          (loadCascade_error schema select (Authz.cascadeFuel schema) references [(t, key)] wr w' e h4)
      | read t key | insert t key row | update t key row =>
        change EST.Out.ok references wr = EST.Out.error e w' at h4
        cases h4

/-- Where a `load` that ended with an error stopped: in one stage, after the stages before it completed
    along the actual binds, and no stage ran after it. An action with no declared effect does not fail, so every
    constructor names the declared effect. For a list: the fetch of the target table with the query filters
    (`listFetch`), the lookup of the principal (`listPrincipal`), or the list closure for the candidate keys computed
    from the record those two left (`listClosure`). For any other effect: the lookup of the principal (`principal`),
    the lookup of the operation's target (`target`), the integrity acquisition (`integrity`), the operation closure
    (`closure`), or the deletion-plan fold over the plan computed from the record the operation closure left
    (`deletePlan`). -/
inductive LoadFailed (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | listFetch {effect} :
      schema.effectOf action = some effect → effect.kind = .list →
      LoadTableFailed schema select Known.empty effect.table query.filters w e w' →
      LoadFailed schema policies select principal generated action key values query w e w'
  | listPrincipal {effect fetched wf} :
      schema.effectOf action = some effect → effect.kind = .list →
      FilterTrace schema select [(effect.table, query.filters)] Known.empty w fetched wf →
      LookupFailed schema select fetched principal.uid wf e w' →
      LoadFailed schema policies select principal generated action key values query w e w'
  | listClosure {effect fetched wf base wb} :
      schema.effectOf action = some effect → effect.kind = .list →
      FilterTrace schema select [(effect.table, query.filters)] Known.empty w fetched wf →
      LookupStep schema select fetched principal.uid wf base wb →
      ClosureFailed schema select
        (fun k => missingList schema k principal generated action effect.table
          ((Authz.matchingRows base.rows effect.table query.filters).map (·.1))
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) base wb e w' →
      LoadFailed schema policies select principal generated action key values query w e w'
  | principal {effect} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupFailed schema select Known.empty principal.uid w e w' →
      LoadFailed schema policies select principal generated action key values query w e w'
  | target {effect base wb} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStep schema select Known.empty principal.uid w base wb →
      LookupFailed schema select base (Operation.ofEffect effect key values).target wb e w' →
      LoadFailed schema policies select principal generated action key values query w e w'
  | integrity {effect base wb target wt} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStep schema select Known.empty principal.uid w base wb →
      LookupStep schema select base (Operation.ofEffect effect key values).target wb target wt →
      IntegrityFailed schema select target (Operation.ofEffect effect key values) wt e w' →
      LoadFailed schema policies select principal generated action key values query w e w'
  | closure {effect base wb target wt integrity wi} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStep schema select Known.empty principal.uid w base wb →
      LookupStep schema select base (Operation.ofEffect effect key values).target wb target wt →
      IntegrityDone schema select target (Operation.ofEffect effect key values) wt integrity wi →
      ClosureFailed schema select
        (fun k => missing schema k principal generated action (Operation.ofEffect effect key values)
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity wi e w' →
      LoadFailed schema policies select principal generated action key values query w e w'
  | deletePlan {effect base wb target wt integrity wi closed wc} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStep schema select Known.empty principal.uid w base wb →
      LookupStep schema select base (Operation.ofEffect effect key values).target wb target wt →
      IntegrityDone schema select target (Operation.ofEffect effect key values) wt integrity wi →
      ClosureTrace schema select
        (fun k => missing schema k principal generated action (Operation.ofEffect effect key values)
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity wi closed wc →
      DeletePlanFailed schema select principal generated
        ((Nyxis.Materials.levelOf policies schema.types).getD 0)
        (Authz.deletePlan schema closed.rows (Operation.ofEffect effect key values)) closed wc e w' →
      LoadFailed schema policies select principal generated action key values query w e w'

/-- If the actual `load` ends with an error, it stopped in one stage (`LoadFailed`). No failure or
    correspondence of any subsidiary acquisition is a premise. -/
theorem load_error (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : load schema policies select principal generated action key values query w = .error e w') :
    LoadFailed schema policies select principal generated action key values query w e w' := by
  unfold load at h
  cases he : schema.effectOf action with
  | none =>
    simp only [he] at h
    change EST.Out.ok Known.empty w = EST.Out.error e w' at h
    cases h
  | some effect =>
    simp only [he] at h
    cases hk : effect.kind
    case list =>
      simp only [hk] at h
      change EST.bind _ _ w = .error e w' at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨fetched, wf, hf, h2⟩
      · exact .listFetch he hk
          (loadTable_error schema select Known.empty effect.table query.filters w w' e h1)
      · have tf : FilterTrace schema select [(effect.table, query.filters)] Known.empty w fetched wf := by
          rcases loadTable_success schema select Known.empty effect.table query.filters w wf fetched hf with
            ⟨hc, rfl, rfl⟩ | ⟨hc, command, reader, ws, result, rows, hg, hs, hx, hr, rfl⟩
          · exact .cached hc (.nil _ _)
          · exact .fetched hc hg hs hx hr (.nil _ _)
        change EST.bind _ _ wf = .error e w' at h2
        rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with h3 | ⟨base, wb, hb, h4⟩
        · exact .listPrincipal he hk tf (lookup_error schema select fetched principal.uid wf w' e h3)
        · exact .listClosure he hk tf (lookup_step schema select fetched principal.uid wf wb base hb)
            (closeList_error schema select principal generated action effect.table _ _ _ base wb w' e h4)
    all_goals
      simp only [hk] at h
      change EST.bind _ _ w = .error e w' at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨base, wb, hb, h2⟩
      · exact .principal he (by simp [hk])
          (lookup_error schema select Known.empty principal.uid w w' e h1)
      · have sb := lookup_step schema select Known.empty principal.uid w wb base hb
        change EST.bind _ _ wb = .error e w' at h2
        rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with h3 | ⟨target, wt, ht, h4⟩
        · exact .target he (by simp [hk]) sb (lookup_error schema select base _ wb w' e h3)
        · have st := lookup_step schema select base _ wb wt target ht
          change EST.bind _ _ wt = .error e w' at h4
          rcases (IOTrace.bind_error _ _ _ _ _).mp h4 with h5 | ⟨integrity, wi, hi, h6⟩
          · exact .integrity he (by simp [hk]) sb st
              (loadIntegrity_error schema select target _ wt w' e h5)
          · have si : IntegrityDone schema select target (Operation.ofEffect effect key values) wt integrity wi := by
              rcases loadIntegrity_success schema select target (Operation.ofEffect effect key values)
                wt wi integrity hi with ⟨unique, wu, references, wr, hu, hr, hd⟩
              refine ⟨unique, wu, references, wr, hu, hr, ?_⟩
              generalize hop : Operation.ofEffect effect key values = op at hi hd ⊢
              cases op <;> exact hd
            change EST.bind _ _ wi = .error e w' at h6
            rcases (IOTrace.bind_error _ _ _ _ _).mp h6 with h7 | ⟨closed, wc, hc, h8⟩
            · exact .closure he (by simp [hk]) sb st si
                (closeOp_error schema select principal generated action _ _ _ integrity wi w' e h7)
            · exact .deletePlan he (by simp [hk]) sb st si
                (closeOp_success schema select principal generated action _ _ _ integrity wi wc closed hc)
                (deletePlanFold_error schema select principal generated _ _ closed wc w' e h8)

/-! ## Named forms of the failures of the innermost fetch steps: the stopping place is unique

`LoadTableFailed`, `MembershipsFailed` and `LookupFailed` say where a failed fetch of one table, a failed fold of
membership fetches and a failed point lookup stopped. The definitions below give named forms of them (`….At`). Where a
constructor of those predicates holds the failure of a step below it as a predicate, the named form holds the failure
of the actual function instead. The theorems state, for the named forms: for the actual `loadTable` and the actual
`lookup`, exactly one named place holds, with one error and one final state; the element at which the membership fold
and the table/filter fold stopped is one only; and `LoadTableFailed.At`, `MembershipsFailed.At` and `LookupFailed.At`
are each equivalent to the failure of the actual function (`PointReadFailed.At` names a part of `lookup` that is not a
function of its own, and has no such equivalence). That every case of the original predicates is a named place, so
that they too determine the outcome and the place, is at the end of this file (`….to_at`). -/

/-- The four places at which a table fetch can stop, in the order `loadTable` reaches them. -/
inductive LoadTableStop where
  | generate | select | extract | decode
  deriving DecidableEq, Repr

/-- `LoadTableFailed` with the place named. Each branch holds the premises of the constructor of the same name, except
    `extract`, which holds the failure of the actual `PostgresResult.extract` on the Reader the SELECT returned
    (`PostgresResult.extract_error` turns it into `PostgresResult.ExtractFailed`, and
    `PostgresResult.extract_error_unique` names the one place inside the extraction). -/
def LoadTableFailed.At (schema : Authz.Schema) (select : Select) (k : Known) (table : Table)
    (filters : List Filter) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) :
    LoadTableStop → Prop
  | .generate => k.fetched.contains (table, filters) = false ∧ ∃ err,
      PostgresSql.selectFiltered schema table filters = .error err ∧
      e = IO.userError "Invalid PostgreSQL materials acquisition" ∧ w' = w
  | .select => k.fetched.contains (table, filters) = false ∧ ∃ command,
      PostgresSql.selectFiltered schema table filters = .ok command ∧
      select command w = .error e w'
  | .extract => k.fetched.contains (table, filters) = false ∧ ∃ command reader wm,
      PostgresSql.selectFiltered schema table filters = .ok command ∧
      select command w = .ok reader wm ∧
      PostgresResult.extract schema table reader wm = .error e w'
  | .decode => k.fetched.contains (table, filters) = false ∧ ∃ command reader wm result err,
      PostgresSql.selectFiltered schema table filters = .ok command ∧
      select command w = .ok reader wm ∧
      PostgresResult.extract schema table reader wm = .ok result w' ∧
      PostgresSnapshot.tableRows schema table result = .error err ∧
      e = IO.userError "Invalid PostgreSQL materials acquisition"

/-- Each named place gives `LoadTableFailed` (in the proof, by the case of the same name; the statement does not name
    the case). -/
theorem LoadTableFailed.of_at {schema : Authz.Schema} {select : Select} {k : Known} {table : Table}
    {filters : List Filter} {w w' : Void IO.RealWorld} {e : IO.Error} {stop : LoadTableStop}
    (h : LoadTableFailed.At schema select k table filters w e w' stop) :
    LoadTableFailed schema select k table filters w e w' := by
  cases stop <;> simp only [LoadTableFailed.At] at h
  · obtain ⟨hc, err, hg, he, hw⟩ := h
    exact .generate err hc hg he hw
  · obtain ⟨hc, command, hg, hs⟩ := h
    exact .select command hc hg hs
  · obtain ⟨hc, command, reader, wm, hg, hs, hf⟩ := h
    exact .extract command reader wm hc hg hs (PostgresResult.extract_error schema table reader wm w' e hf)
  · obtain ⟨hc, command, reader, wm, result, err, hg, hs, hx, hr, he⟩ := h
    exact .decode command reader wm result err hc hg hs hx hr he

/-- If the actual table fetch ends with an error, it stopped at one of the four named places. -/
theorem loadTable_error_at (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadTable schema select k table filters w = .error e w') :
    ∃ stop, LoadTableFailed.At schema select k table filters w e w' stop := by
  unfold loadTable at h
  split at h
  · change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  · rename_i hc
    have hc' : k.fetched.contains (table, filters) = false := Bool.eq_false_iff.mpr hc
    cases hg : PostgresSql.selectFiltered schema table filters with
    | error err =>
      simp only [hg] at h
      change EST.Out.error _ w = EST.Out.error e w' at h
      cases h
      exact ⟨.generate, hc', err, hg, rfl, rfl⟩
    | ok command =>
      simp only [hg] at h
      change EST.bind _ _ w = .error e w' at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hs | ⟨reader, wm, hs, h2⟩
      · exact ⟨.select, hc', command, hg, hs⟩
      · change EST.bind _ _ wm = .error e w' at h2
        rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with he | ⟨result, wn, he, h3⟩
        · exact ⟨.extract, hc', command, reader, wm, hg, hs, he⟩
        · cases hr : PostgresSnapshot.tableRows schema table result with
          | error err =>
            simp only [hr] at h3
            change EST.Out.error _ wn = EST.Out.error e w' at h3
            cases h3
            exact ⟨.decode, hc', command, reader, wm, result, err, hg, hs, he, hr, rfl⟩
          | ok rows =>
            simp only [hr] at h3
            change EST.Out.ok _ _ = EST.Out.error _ _ at h3
            cases h3

/-- The place at which a table fetch stopped is one only: for the same schema, boundary, record, table, filters and
    starting state, two named places that both hold are the same place, with the same error and final state. -/
theorem LoadTableFailed.At.unique {schema : Authz.Schema} {select : Select} {k : Known} {table : Table}
    {filters : List Filter} {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} {stop stop₂ : LoadTableStop}
    (h : LoadTableFailed.At schema select k table filters w e w' stop)
    (h₂ : LoadTableFailed.At schema select k table filters w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop <;> cases stop₂ <;> simp only [LoadTableFailed.At] at h h₂ <;> grind

/-- A named place excludes normal termination: a table fetch for which a named place holds did not return a record. -/
theorem LoadTableFailed.At.not_ok {schema : Authz.Schema} {select : Select} {k : Known} {table : Table}
    {filters : List Filter} {w w' w₂ : Void IO.RealWorld} {e : IO.Error} {stop : LoadTableStop} {out : Known}
    (h : LoadTableFailed.At schema select k table filters w e w' stop) :
    loadTable schema select k table filters w ≠ .ok out w₂ := by
  intro hok
  have hs := loadTable_success schema select k table filters w w₂ out hok
  cases stop <;> simp only [LoadTableFailed.At] at h <;> grind

/-- The converse of `loadTable_error_at`: if a named place holds, the actual table fetch ends with that error in that
    state. -/
theorem LoadTableFailed.At.error {schema : Authz.Schema} {select : Select} {k : Known} {table : Table}
    {filters : List Filter} {w w' : Void IO.RealWorld} {e : IO.Error} {stop : LoadTableStop}
    (h : LoadTableFailed.At schema select k table filters w e w' stop) :
    loadTable schema select k table filters w = .error e w' := by
  cases hx : loadTable schema select k table filters w with
  | ok out w₂ => exact absurd hx h.not_ok
  | error e₂ w₂ =>
    obtain ⟨stop₂, h₂⟩ := loadTable_error_at schema select k table filters w w₂ e₂ hx
    obtain ⟨-, rfl, rfl⟩ := h.unique h₂
    rfl

/-- The actual table fetch ends with an error exactly when one of the four named places holds. -/
theorem loadTable_error_iff (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (e : IO.Error) :
    loadTable schema select k table filters w = .error e w' ↔
      ∃ stop, LoadTableFailed.At schema select k table filters w e w' stop :=
  ⟨loadTable_error_at schema select k table filters w w' e, fun ⟨_, h⟩ => h.error⟩

/-- If the actual table fetch ends with an error, the named place at which it stopped is one only. -/
theorem loadTable_error_unique (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadTable schema select k table filters w = .error e w') :
    ∃ stop, LoadTableFailed.At schema select k table filters w e w' stop ∧
      ∀ stop₂ e₂ w₂, LoadTableFailed.At schema select k table filters w e₂ w₂ stop₂ →
        stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hat⟩ := loadTable_error_at schema select k table filters w w' e h
  exact ⟨stop, hat, fun stop₂ e₂ w₂ h₂ => h₂.unique hat⟩

/-- A table fetch whose filter is already recorded returns the record and the IO state unchanged. -/
theorem loadTable_cached (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w : Void IO.RealWorld)
    (hc : k.fetched.contains (table, filters) = true) :
    loadTable schema select k table filters w = .ok k w := by
  unfold loadTable
  split
  · rfl
  · rename_i hn
    exact absurd hc hn

/-- The converse of the fetching case of `loadTable_success`: if the filter is not recorded, the SELECT is generated,
    the boundary's SELECT and the extraction of its Reader complete in consecutive IO states, and the result decodes
    to rows, the actual table fetch returns the record with those rows and the filter added, in the state the
    extraction left. -/
theorem loadTable_fetched (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w wr wm : Void IO.RealWorld)
    (command : PostgresSql.Command) (reader : PostgresResult.Reader) (result : PostgresSnapshot.Result)
    (rows : List (EntityUID × Row))
    (hc : k.fetched.contains (table, filters) = false)
    (hg : PostgresSql.selectFiltered schema table filters = .ok command)
    (hs : select command w = .ok reader wr)
    (he : PostgresResult.extract schema table reader wr = .ok result wm)
    (hr : PostgresSnapshot.tableRows schema table result = .ok rows) :
    loadTable schema select k table filters w =
      .ok { k with rows := Cedar.Data.Map.make (rows ++ k.rows.toList), fetched := (table, filters) :: k.fetched }
        wm := by
  cases hx : loadTable schema select k table filters w with
  | ok out w₂ =>
    rcases loadTable_success schema select k table filters w w₂ out hx with
      ⟨hc₂, -, -⟩ | ⟨-, command₂, reader₂, wr₂, result₂, rows₂, hg₂, hs₂, he₂, hr₂, hout⟩
    · rw [hc] at hc₂
      cases hc₂
    · rw [hg] at hg₂
      cases hg₂
      rw [hs] at hs₂
      cases hs₂
      rw [he] at he₂
      cases he₂
      rw [hr] at hr₂
      cases hr₂
      rw [hout]
  | error e₂ w₂ =>
    obtain ⟨stop, hat⟩ := loadTable_error_at schema select k table filters w w₂ e₂ hx
    cases stop <;> simp only [LoadTableFailed.At] at hat <;> grind

/-! ### The element at which a fold stopped -/

/-- A fold over a list that ends with an error stopped at one element: the fold of the elements before it ended
    normally in some record, and the step for that element failed on that record with the fold's error and final
    state. -/
theorem foldlM_error_stop {α : Type} (f : Known → α → IO Known) :
    ∀ (xs : List α) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error),
      (xs.foldlM f k : IO Known) w = .error e w' →
      ∃ before x after mid wm, xs = before ++ x :: after ∧
        (before.foldlM f k : IO Known) w = .ok mid wm ∧ f mid x wm = .error e w' := by
  intro xs
  induction xs with
  | nil =>
    intro k w w' e h
    change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  | cons x xs ih =>
    intro k w w' e h
    simp only [List.foldlM_cons] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨next, wn, hn, h2⟩
    · exact ⟨[], x, xs, k, w, rfl, rfl, h1⟩
    · obtain ⟨before, y, after, mid, wm, rfl, hp, hf⟩ := ih next wn w' e h2
      refine ⟨x :: before, y, after, mid, wm, rfl, ?_, hf⟩
      simp only [List.foldlM_cons]
      rw [IOTrace.bind_of_ok hn]
      exact hp

/-- The converse of `foldlM_error_stop`: if the fold of the elements before one element ends normally and the step
    for that element fails on its record, the fold of the whole list ends with that error in that state (no step ran
    for an element after it). -/
theorem foldlM_stop_error {α : Type} (f : Known → α → IO Known) (x : α) (after : List α) :
    ∀ (before : List α) (k mid : Known) (w wm w' : Void IO.RealWorld) (e : IO.Error),
      (before.foldlM f k : IO Known) w = .ok mid wm → f mid x wm = .error e w' →
      ((before ++ x :: after).foldlM f k : IO Known) w = .error e w' := by
  intro before
  induction before with
  | nil =>
    intro k mid w wm w' e hb hf
    change EST.Out.ok k w = EST.Out.ok mid wm at hb
    cases hb
    simp only [List.nil_append, List.foldlM_cons]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hf)
  | cons y before ih =>
    intro k mid w wm w' e hb hf
    simp only [List.foldlM_cons] at hb
    obtain ⟨next, wn, hn, hb'⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb
    simp only [List.cons_append, List.foldlM_cons]
    rw [IOTrace.bind_of_ok hn]
    exact ih next mid wn wm w' e hb' hf

/-- The element at which a fold stopped is one only: two splits of the same list, each with the fold of the elements
    before ending normally from the same record and state and the step for the element at the split failing, are the
    same split, with the same record and state before the failing step and the same error and final state. -/
theorem foldlM_stop_unique {α : Type} (f : Known → α → IO Known) {x x₂ : α} {after after₂ : List α}
    {mid mid₂ : Known} {wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} :
    ∀ (before before₂ : List α) (k : Known) (w : Void IO.RealWorld),
      before ++ x :: after = before₂ ++ x₂ :: after₂ →
      (before.foldlM f k : IO Known) w = .ok mid wm → f mid x wm = .error e w' →
      (before₂.foldlM f k : IO Known) w = .ok mid₂ wm₂ → f mid₂ x₂ wm₂ = .error e₂ w₂ →
      before = before₂ ∧ x = x₂ ∧ after = after₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ := by
  intro before
  induction before with
  | nil =>
    intro before₂ k w hxs hb hf hb₂ hf₂
    change EST.Out.ok k w = EST.Out.ok mid wm at hb
    cases hb
    cases before₂ with
    | nil =>
      change EST.Out.ok _ _ = EST.Out.ok mid₂ wm₂ at hb₂
      cases hb₂
      simp only [List.nil_append, List.cons.injEq] at hxs
      obtain ⟨rfl, rfl⟩ := hxs
      rw [hf] at hf₂
      cases hf₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons y before₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, -⟩ := hxs
      simp only [List.foldlM_cons] at hb₂
      obtain ⟨next, wn, hn, -⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb₂
      rw [hf] at hn
      cases hn
  | cons y before ih =>
    intro before₂ k w hxs hb hf hb₂ hf₂
    simp only [List.foldlM_cons] at hb
    obtain ⟨next, wn, hn, hb'⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb
    cases before₂ with
    | nil =>
      change EST.Out.ok k w = EST.Out.ok mid₂ wm₂ at hb₂
      cases hb₂
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, -⟩ := hxs
      rw [hf₂] at hn
      cases hn
    | cons y₂ before₂ =>
      simp only [List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, hxs⟩ := hxs
      simp only [List.foldlM_cons] at hb₂
      obtain ⟨next₂, wn₂, hn₂, hb₂'⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb₂
      rw [hn] at hn₂
      cases hn₂
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ih before₂ next wn hxs hb' hf hb₂' hf₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The converse of `membershipFold_success`: a membership trace is a normal termination of the actual fold, with
    the trace's final record and state. -/
theorem MembershipTrace.fold {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {ms : List Nyxis.Materials.Membership} {k out : Known} {w w' : Void IO.RealWorld}
    (h : MembershipTrace schema select uid ms k w out w') :
    ms.foldlM (fun k m => loadTable schema select k m.table (m.filterOf uid)) k w = .ok out w' := by
  induction h with
  | nil k w => rfl
  | @cached m ms k w out w' hc _ ih =>
    simp only [List.foldlM_cons]
    rw [IOTrace.bind_of_ok (loadTable_cached schema select k m.table (m.filterOf uid) w hc)]
    exact ih
  | @fetched m ms k w command reader wr result wm rows out w' hc hg hs he hr _ ih =>
    simp only [List.foldlM_cons]
    rw [IOTrace.bind_of_ok
      (loadTable_fetched schema select k m.table (m.filterOf uid) w wr wm command reader result rows hc hg hs he hr)]
    exact ih

/-- The converse of `filterFold_success`: a table/filter trace is a normal termination of the actual fold, with the
    trace's final record and state. -/
theorem FilterTrace.fold {schema : Authz.Schema} {select : Select}
    {tfs : List (Table × List Filter)} {k out : Known} {w w' : Void IO.RealWorld}
    (h : FilterTrace schema select tfs k w out w') :
    tfs.foldlM (fun k tf => loadTable schema select k tf.1 tf.2) k w = .ok out w' := by
  induction h with
  | nil k w => rfl
  | @cached tf tfs k w out w' hc _ ih =>
    simp only [List.foldlM_cons]
    rw [IOTrace.bind_of_ok (loadTable_cached schema select k tf.1 tf.2 w hc)]
    exact ih
  | @fetched tf tfs k w command reader wr result wm rows out w' hc hg hs he hr _ ih =>
    simp only [List.foldlM_cons]
    rw [IOTrace.bind_of_ok
      (loadTable_fetched schema select k tf.1 tf.2 w wr wm command reader result rows hc hg hs he hr)]
    exact ih

/-- `MembershipsFailed` with the failure of the one fetch held as the failure of the actual `loadTable`
    (`loadTable_error_unique` names the one place inside that fetch). -/
def MembershipsFailed.At (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (ms : List Nyxis.Materials.Membership) (k : Known) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop :=
  ∃ before m after mid wm, ms = before ++ m :: after ∧
    MembershipTrace schema select uid before k w mid wm ∧
    loadTable schema select mid m.table (m.filterOf uid) wm = .error e w'

/-- The form with the actual failure gives `MembershipsFailed`. -/
theorem MembershipsFailed.of_at {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {ms : List Nyxis.Materials.Membership} {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : MembershipsFailed.At schema select uid ms k w e w') : MembershipsFailed schema select uid ms k w e w' := by
  obtain ⟨before, m, after, mid, wm, hxs, ht, hf⟩ := h
  exact ⟨before, m, after, mid, wm, hxs, ht, loadTable_error schema select mid m.table (m.filterOf uid) wm w' e hf⟩

/-- The actual membership fold ends with an error exactly when it stopped at one declaration, after the fetches for
    the declarations before it completed in order, with the failure of the actual fetch for that declaration. -/
theorem membershipFold_error_iff (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (ms : List Nyxis.Materials.Membership) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error) :
    ms.foldlM (fun k m => loadTable schema select k m.table (m.filterOf uid)) k w = .error e w' ↔
      MembershipsFailed.At schema select uid ms k w e w' := by
  constructor
  · intro h
    obtain ⟨before, m, after, mid, wm, hxs, hb, hf⟩ := foldlM_error_stop _ ms k w w' e h
    exact ⟨before, m, after, mid, wm, hxs, membershipFold_success schema select uid before k w wm mid hb, hf⟩
  · rintro ⟨before, m, after, mid, wm, rfl, ht, hf⟩
    exact foldlM_stop_error _ m after before k mid w wm w' e ht.fold hf

/-- The actual membership acquisition of one entity ends with an error exactly when it stopped at one of the schema's
    declarations for that entity's type (`MembershipsFailed.At`). -/
theorem loadMemberships_error_iff (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (e : IO.Error) :
    loadMemberships schema select k uid w = .error e w' ↔
      MembershipsFailed.At schema select uid ((schema.memberships.lookup uid.ty).getD []) k w e w' :=
  membershipFold_error_iff schema select uid _ k w w' e

/-- The declaration at which a membership fold stopped is one only: two splits of the same declarations, each with
    the fetches before the split completed from the same record and state and the actual fetch at the split failed,
    are the same split, with the same record and state before the failing fetch and the same error and final
    state. -/
theorem MembershipTrace.stop_unique {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {before before₂ after after₂ : List Nyxis.Materials.Membership} {m m₂ : Nyxis.Materials.Membership}
    {k mid mid₂ : Known} {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hxs : before ++ m :: after = before₂ ++ m₂ :: after₂)
    (ht : MembershipTrace schema select uid before k w mid wm)
    (hf : loadTable schema select mid m.table (m.filterOf uid) wm = .error e w')
    (ht₂ : MembershipTrace schema select uid before₂ k w mid₂ wm₂)
    (hf₂ : loadTable schema select mid₂ m₂.table (m₂.filterOf uid) wm₂ = .error e₂ w₂) :
    before = before₂ ∧ m = m₂ ∧ after = after₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ :=
  foldlM_stop_unique (fun k m => loadTable schema select k m.table (m.filterOf uid)) before before₂ k w hxs
    ht.fold hf ht₂.fold hf₂

/-- The table/filter pair at which a fold of table fetches stopped is one only (the same statement as
    `MembershipTrace.stop_unique`, for `FilterTrace`). -/
theorem FilterTrace.stop_unique {schema : Authz.Schema} {select : Select}
    {before before₂ after after₂ : List (Table × List Filter)} {tf tf₂ : Table × List Filter}
    {k mid mid₂ : Known} {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hxs : before ++ tf :: after = before₂ ++ tf₂ :: after₂)
    (ht : FilterTrace schema select before k w mid wm)
    (hf : loadTable schema select mid tf.1 tf.2 wm = .error e w')
    (ht₂ : FilterTrace schema select before₂ k w mid₂ wm₂)
    (hf₂ : loadTable schema select mid₂ tf₂.1 tf₂.2 wm₂ = .error e₂ w₂) :
    before = before₂ ∧ tf = tf₂ ∧ after = after₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ :=
  foldlM_stop_unique (fun k tf => loadTable schema select k tf.1 tf.2) before before₂ k w hxs
    ht.fold hf ht₂.fold hf₂

/-! ### The point lookup -/

/-- The five places at which the primary-key read of a point lookup can stop, in the order `lookup` reaches them. -/
inductive PointReadStop where
  | generate | select | extract | decode | shape
  deriving DecidableEq, Repr

/-- `PointReadFailed` with the place named. Each branch holds the premises of the constructor of the same name,
    except `extract`, which holds the failure of the actual `PostgresResult.extract`. -/
def PointReadFailed.At (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : PointReadStop → Prop
  | .generate => ∃ err, PostgresSql.operation schema (.read uid.ty uid.eid) = .error err ∧
      e = IO.userError "Invalid PostgreSQL materials acquisition" ∧ w' = w
  | .select => ∃ command, PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
      select command w = .error e w'
  | .extract => ∃ command reader wm, PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
      select command w = .ok reader wm ∧
      PostgresResult.extract schema uid.ty reader wm = .error e w'
  | .decode => ∃ command reader wm result err,
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
      select command w = .ok reader wm ∧
      PostgresResult.extract schema uid.ty reader wm = .ok result w' ∧
      PostgresSnapshot.tableRows schema uid.ty result = .error err ∧
      e = IO.userError "Invalid PostgreSQL materials acquisition"
  | .shape => ∃ command reader wm result rows,
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
      select command w = .ok reader wm ∧
      PostgresResult.extract schema uid.ty reader wm = .ok result w' ∧
      PostgresSnapshot.tableRows schema uid.ty result = .ok rows ∧
      rows ≠ [] ∧ (∀ row, rows ≠ [(uid, row)]) ∧
      e = IO.userError "Invalid PostgreSQL materials acquisition"

/-- Each named place gives `PointReadFailed` (in the proof, by the case of the same name; the statement does not name
    the case). -/
theorem PointReadFailed.of_at {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {w w' : Void IO.RealWorld} {e : IO.Error} {stop : PointReadStop}
    (h : PointReadFailed.At schema select uid w e w' stop) : PointReadFailed schema select uid w e w' := by
  cases stop <;> simp only [PointReadFailed.At] at h
  · obtain ⟨err, hg, he, hw⟩ := h
    exact .generate err hg he hw
  · obtain ⟨command, hg, hs⟩ := h
    exact .select command hg hs
  · obtain ⟨command, reader, wm, hg, hs, hf⟩ := h
    exact .extract command reader wm hg hs (PostgresResult.extract_error schema uid.ty reader wm w' e hf)
  · obtain ⟨command, reader, wm, result, err, hg, hs, hx, hr, he⟩ := h
    exact .decode command reader wm result err hg hs hx hr he
  · obtain ⟨command, reader, wm, result, rows, hg, hs, hx, hr, hn, hne, he⟩ := h
    exact .shape command reader wm result rows hg hs hx hr hn hne he

/-- The place at which a primary-key read stopped is one only: for the same schema, boundary, entity and starting
    state, two named places that both hold are the same place, with the same error and final state. -/
theorem PointReadFailed.At.unique {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} {stop stop₂ : PointReadStop}
    (h : PointReadFailed.At schema select uid w e w' stop)
    (h₂ : PointReadFailed.At schema select uid w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop <;> cases stop₂ <;> simp only [PointReadFailed.At] at h h₂ <;> grind

/-- The two places at which a point lookup can stop: the primary-key read, or the membership fetches after it. -/
inductive LookupStop where
  | read | memberships
  deriving DecidableEq, Repr

/-- `LookupFailed` with the place named. `read` holds a named place of the primary-key read (`PointReadFailed.At`);
    `memberships` holds the failure of the actual `loadMemberships` on the record that follows the already decided
    record or a completed and checked primary-key read (`loadMemberships_error_iff` gives the one declaration at
    which it stopped). -/
def LookupFailed.At (schema : Authz.Schema) (select : Select) (k : Known) (uid : EntityUID)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : LookupStop → Prop
  | .read => k.knows schema.types schema.memberships uid = false ∧ isTable schema uid.ty = true ∧
      k.decided uid = false ∧ ∃ stop, PointReadFailed.At schema select uid w e w' stop
  | .memberships => k.knows schema.types schema.memberships uid = false ∧ isTable schema uid.ty = true ∧
      ∃ mid wm, loadMemberships schema select mid uid wm = .error e w' ∧
        ((k.decided uid = true ∧ mid = k ∧ wm = w) ∨
         (k.decided uid = false ∧ ∃ command reader wn result rows,
           PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
           select command w = .ok reader wn ∧
           PostgresResult.extract schema uid.ty reader wn = .ok result wm ∧
           PostgresSnapshot.tableRows schema uid.ty result = .ok rows ∧
           ((rows = [] ∧ mid = { k with absent := uid :: k.absent }) ∨
            (∃ row, rows = [(uid, row)] ∧ mid = { k with rows := k.rows.put uid.ty uid.eid row }))))

/-- Each named place gives `LookupFailed`. -/
theorem LookupFailed.of_at {schema : Authz.Schema} {select : Select} {k : Known} {uid : EntityUID}
    {w w' : Void IO.RealWorld} {e : IO.Error} {stop : LookupStop}
    (h : LookupFailed.At schema select k uid w e w' stop) : LookupFailed schema select k uid w e w' := by
  cases stop <;> simp only [LookupFailed.At] at h
  · obtain ⟨hk, ht, hd, stop, hat⟩ := h
    exact ⟨hk, ht, .inl ⟨hd, PointReadFailed.of_at hat⟩⟩
  · obtain ⟨hk, ht, mid, wm, hm, hrest⟩ := h
    exact ⟨hk, ht, .inr ⟨mid, wm, loadMemberships_error schema select mid uid wm w' e hm, hrest⟩⟩

/-- If the actual point lookup ends with an error, it stopped at one of the two named places. -/
theorem lookup_error_at (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : lookup schema select k uid w = .error e w') :
    ∃ stop, LookupFailed.At schema select k uid w e w' stop := by
  unfold lookup at h
  split at h
  · change EST.Out.ok k w = EST.Out.error e w' at h
    cases h
  · rename_i hk
    split at h
    · change EST.Out.ok _ w = EST.Out.error e w' at h
      cases h
    · rename_i ht
      have hk' : k.knows schema.types schema.memberships uid = false := Bool.eq_false_iff.mpr hk
      have ht' : isTable schema uid.ty = true := by simpa using ht
      split at h
      · rename_i hd
        have hm : loadMemberships schema select k uid w = .error e w' := h
        exact ⟨.memberships, hk', ht', k, w, hm, .inl ⟨hd, rfl, rfl⟩⟩
      · rename_i hd
        have hd' : k.decided uid = false := Bool.eq_false_iff.mpr hd
        cases hg : PostgresSql.operation schema (.read uid.ty uid.eid) with
        | error err =>
          simp only [hg] at h
          change EST.Out.error _ w = EST.Out.error e w' at h
          cases h
          exact ⟨.read, hk', ht', hd', .generate, err, hg, rfl, rfl⟩
        | ok command =>
          simp only [hg] at h
          change EST.bind _ _ w = .error e w' at h
          rcases (IOTrace.bind_error _ _ _ _ _).mp h with hs | ⟨reader, wn, hs, h2⟩
          · exact ⟨.read, hk', ht', hd', .select, command, hg, hs⟩
          · change EST.bind _ _ wn = .error e w' at h2
            rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with he | ⟨result, wm, he, h3⟩
            · exact ⟨.read, hk', ht', hd', .extract, command, reader, wn, hg, hs, he⟩
            · cases hr : PostgresSnapshot.tableRows schema uid.ty result with
              | error err =>
                simp only [hr] at h3
                change EST.Out.error _ wm = EST.Out.error e w' at h3
                cases h3
                exact ⟨.read, hk', ht', hd', .decode, command, reader, wn, result, err, hg, hs, he, hr, rfl⟩
              | ok rows =>
                simp only [hr] at h3
                cases rows with
                | nil =>
                  have hm : loadMemberships schema select { k with absent := uid :: k.absent } uid wm =
                      .error e w' := h3
                  exact ⟨.memberships, hk', ht', _, wm, hm,
                    .inr ⟨hd', command, reader, wn, result, [], hg, hs, he, hr, .inl ⟨rfl, rfl⟩⟩⟩
                | cons pair rest =>
                  rcases pair with ⟨u, row⟩
                  cases rest with
                  | cons next tail =>
                    change EST.Out.error _ wm = EST.Out.error e w' at h3
                    cases h3
                    exact ⟨.read, hk', ht', hd', .shape, command, reader, wn, result, _, hg, hs, he, hr,
                      by simp, fun r hh => by simp at hh, rfl⟩
                  | nil =>
                    dsimp only at h3
                    split at h3
                    · rename_i hu
                      have hu' : u = uid := by simpa using hu
                      rw [hu'] at hr
                      have hm : loadMemberships schema select
                          { k with rows := k.rows.put uid.ty uid.eid row } uid wm = .error e w' := h3
                      exact ⟨.memberships, hk', ht', _, wm, hm,
                        .inr ⟨hd', command, reader, wn, result, [(uid, row)], hg, hs, he, hr,
                          .inr ⟨row, rfl, rfl⟩⟩⟩
                    · rename_i hu
                      change EST.Out.error _ wm = EST.Out.error e w' at h3
                      cases h3
                      exact ⟨.read, hk', ht', hd', .shape, command, reader, wn, result, _, hg, hs, he, hr,
                        by simp,
                        fun r hh => hu (by
                          have hpair := (Prod.mk.inj (List.cons.inj hh).1).1
                          simp [hpair]),
                        rfl⟩

/-- The place at which a point lookup stopped is one only: for the same schema, boundary, record, entity and
    starting state, two named places that both hold are the same place, with the same error and final state. In
    particular a lookup that stopped at the primary-key read did not reach the membership fetches, and one that
    stopped at the membership fetches completed and checked the primary-key read or did not need it. -/
theorem LookupFailed.At.unique {schema : Authz.Schema} {select : Select} {k : Known} {uid : EntityUID}
    {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} {stop stop₂ : LookupStop}
    (h : LookupFailed.At schema select k uid w e w' stop)
    (h₂ : LookupFailed.At schema select k uid w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop <;> cases stop₂ <;> simp only [LookupFailed.At] at h h₂
  · obtain ⟨-, -, -, s, hs⟩ := h
    obtain ⟨-, -, -, s₂, hs₂⟩ := h₂
    obtain ⟨-, he, hw⟩ := hs.unique hs₂
    exact ⟨rfl, he, hw⟩
  · obtain ⟨-, -, hd, s, hs⟩ := h
    obtain ⟨-, -, mid, wm, -, hrest⟩ := h₂
    exfalso
    cases s <;> simp only [PointReadFailed.At] at hs <;> grind
  · obtain ⟨-, -, mid, wm, -, hrest⟩ := h
    obtain ⟨-, -, hd, s, hs⟩ := h₂
    exfalso
    cases s <;> simp only [PointReadFailed.At] at hs <;> grind
  · obtain ⟨-, -, mid, wm, hm, hrest⟩ := h
    obtain ⟨-, -, mid₂, wm₂, hm₂, hrest₂⟩ := h₂
    have hmid : mid = mid₂ ∧ wm = wm₂ := by grind
    obtain ⟨rfl, rfl⟩ := hmid
    rw [hm] at hm₂
    cases hm₂
    exact ⟨rfl, rfl, rfl⟩

/-- A named place excludes normal termination: a point lookup for which a named place holds did not return a
    record. -/
theorem LookupFailed.At.not_ok {schema : Authz.Schema} {select : Select} {k : Known} {uid : EntityUID}
    {w w' w₂ : Void IO.RealWorld} {e : IO.Error} {stop : LookupStop} {out : Known}
    (h : LookupFailed.At schema select k uid w e w' stop) : lookup schema select k uid w ≠ .ok out w₂ := by
  intro hok
  have hs := lookup_success schema select k uid w w₂ out hok
  cases stop <;> simp only [LookupFailed.At] at h
  · obtain ⟨hk, ht, hd, s, hat⟩ := h
    cases s <;> simp only [PointReadFailed.At] at hat <;> grind
  · grind

/-- The converse of `lookup_error_at`: if a named place holds, the actual point lookup ends with that error in that
    state. -/
theorem LookupFailed.At.error {schema : Authz.Schema} {select : Select} {k : Known} {uid : EntityUID}
    {w w' : Void IO.RealWorld} {e : IO.Error} {stop : LookupStop}
    (h : LookupFailed.At schema select k uid w e w' stop) : lookup schema select k uid w = .error e w' := by
  cases hx : lookup schema select k uid w with
  | ok out w₂ => exact absurd hx h.not_ok
  | error e₂ w₂ =>
    obtain ⟨stop₂, h₂⟩ := lookup_error_at schema select k uid w w₂ e₂ hx
    obtain ⟨-, rfl, rfl⟩ := h.unique h₂
    rfl

/-- The actual point lookup ends with an error exactly when one of the two named places holds. -/
theorem lookup_error_iff (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (e : IO.Error) :
    lookup schema select k uid w = .error e w' ↔ ∃ stop, LookupFailed.At schema select k uid w e w' stop :=
  ⟨lookup_error_at schema select k uid w w' e, fun ⟨_, h⟩ => h.error⟩

/-- If the actual point lookup ends with an error, the named place at which it stopped is one only. -/
theorem lookup_error_unique (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : lookup schema select k uid w = .error e w') :
    ∃ stop, LookupFailed.At schema select k uid w e w' stop ∧
      ∀ stop₂ e₂ w₂, LookupFailed.At schema select k uid w e₂ w₂ stop₂ → stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hat⟩ := lookup_error_at schema select k uid w w' e h
  exact ⟨stop, hat, fun stop₂ e₂ w₂ h₂ => h₂.unique hat⟩

/-! ## Named forms of the failures of the folds over the innermost fetch steps: the stopping element is unique

`LookupsFailed`, `ReferencesFailed` and `FiltersFailed` say where a failed fold of point lookups, a failed fold of
reference lookups and a failed fold of table fetches stopped. Each holds the failure of the one step that failed as a
predicate (`LookupFailed`, `LoadTableFailed`). The definitions below give forms of them (`….At`) that hold the failure
of the actual `lookup` or the actual `loadTable` instead. The theorems state: a lookup step and the two lookup traces
are normal terminations of the actual `lookup` and the actual folds (the converses of `lookup_step`,
`lookupFold_success` and `referenceFold_success`); each of the three actual folds, and `loadUnique`, ends with an
error exactly when its `….At` form holds, and `loadReferences` exactly when the operation proposes a row and the form
holds for that row; and the element at which the two lookup folds stopped is one only (for the table/filter fold this is `FilterTrace.stop_unique` above). That the original
predicates `LookupsFailed`, `ReferencesFailed` and `FiltersFailed` give these forms, and so determine the stopping
element, is at the end of this file (`….to_at`). -/

/-- The converse of `lookup_step`: a lookup step is a normal termination of the actual point lookup, with the step's
    final record and state. -/
theorem LookupStep.lookup_ok {schema : Authz.Schema} {select : Select} {k out : Known} {uid : EntityUID}
    {w w' : Void IO.RealWorld} (h : LookupStep schema select k uid w out w') :
    lookup schema select k uid w = .ok out w' := by
  have hfold : ∀ {mid wm}, MembershipTrace schema select uid ((schema.memberships.lookup uid.ty).getD []) mid wm
      out w' → loadMemberships schema select mid uid wm = .ok out w' := fun ht => ht.fold
  cases hx : lookup schema select k uid w with
  | ok out₂ w₂ =>
    have hs := lookup_success schema select k uid w w₂ out₂ hx
    unfold LookupStep at h
    rcases h with ⟨hk, rfl, rfl⟩ | ⟨hk, ⟨ht, rfl, rfl⟩ | ⟨ht, mid, wm, htrace, hp⟩⟩
    · grind
    · grind
    · have hm := hfold htrace
      rcases hs with ⟨hk₂, -, -⟩ | ⟨-, ⟨ht₂, -, -⟩ | ⟨-, mid₂, wm₂, hm₂, hp₂⟩⟩
      · rw [hk] at hk₂
        cases hk₂
      · rw [ht] at ht₂
        cases ht₂
      · have hmid : mid = mid₂ ∧ wm = wm₂ := by grind
        obtain ⟨rfl, rfl⟩ := hmid
        rw [hm] at hm₂
        cases hm₂
        rfl
  | error e₂ w₂ =>
    exfalso
    obtain ⟨stop, hat⟩ := lookup_error_at schema select k uid w w₂ e₂ hx
    unfold LookupStep at h
    rcases h with ⟨hk, -, -⟩ | ⟨hk, ⟨ht, -, -⟩ | ⟨ht, mid, wm, htrace, hp⟩⟩
    · cases stop <;> simp only [LookupFailed.At] at hat <;> grind
    · cases stop <;> simp only [LookupFailed.At] at hat <;> grind
    · have hm := hfold htrace
      cases stop <;> simp only [LookupFailed.At] at hat
      · obtain ⟨-, -, hd, s, hs⟩ := hat
        cases s <;> simp only [PointReadFailed.At] at hs <;> grind
      · obtain ⟨-, -, mid₂, wm₂, hm₂, hp₂⟩ := hat
        have hmid : mid = mid₂ ∧ wm = wm₂ := by grind
        obtain ⟨rfl, rfl⟩ := hmid
        rw [hm] at hm₂
        cases hm₂

/-- The converse of `lookupFold_success`: a lookup trace is a normal termination of the actual fold of point lookups,
    with the trace's final record and state. -/
theorem LookupTrace.fold {schema : Authz.Schema} {select : Select}
    {uids : List EntityUID} {k out : Known} {w w' : Void IO.RealWorld}
    (h : LookupTrace schema select uids k w out w') :
    uids.foldlM (lookup schema select) k w = .ok out w' := by
  induction h with
  | nil k w => rfl
  | @cons uid uids k w mid wm out w' hs _ ih =>
    simp only [List.foldlM_cons]
    rw [IOTrace.bind_of_ok hs.lookup_ok]
    exact ih

/-- The converse of `referenceFold_success`: a reference trace is a normal termination of the actual optional-UID
    fold, with the trace's final record and state. -/
theorem ReferenceTrace.fold {schema : Authz.Schema} {select : Select}
    {uids : List (Option EntityUID)} {k out : Known} {w w' : Void IO.RealWorld}
    (h : ReferenceTrace schema select uids k w out w') :
    (uids.foldlM (fun k o => match o with
      | some uid => lookup schema select k uid
      | none => pure k) k : IO Known) w = .ok out w' := by
  induction h with
  | nil k w => rfl
  | @skipped uids k w out w' _ ih =>
    simp only [List.foldlM_cons]
    exact ih
  | @lookedUp uid uids k w mid wm out w' hs _ ih =>
    simp only [List.foldlM_cons]
    rw [IOTrace.bind_of_ok hs.lookup_ok]
    exact ih

/-- `LookupsFailed` with the failure of the one lookup held as the failure of the actual `lookup`
    (`lookup_error_unique` names the one place inside that lookup). -/
def LookupsFailed.At (schema : Authz.Schema) (select : Select) (uids : List EntityUID) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before uid after mid wm, uids = before ++ uid :: after ∧
    LookupTrace schema select before k w mid wm ∧
    lookup schema select mid uid wm = .error e w'

/-- The form with the actual failure gives `LookupsFailed`. -/
theorem LookupsFailed.of_at {schema : Authz.Schema} {select : Select} {uids : List EntityUID} {k : Known}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : LookupsFailed.At schema select uids k w e w') : LookupsFailed schema select uids k w e w' := by
  obtain ⟨before, uid, after, mid, wm, hxs, ht, hf⟩ := h
  exact ⟨before, uid, after, mid, wm, hxs, ht, lookup_error schema select mid uid wm w' e hf⟩

/-- The actual fold of point lookups ends with an error exactly when it stopped at one entity, after the lookups of
    the entities before it completed in order, with the failure of the actual lookup of that entity. This is the fold
    a round of the closure loops runs. -/
theorem lookupFold_error_iff (schema : Authz.Schema) (select : Select)
    (uids : List EntityUID) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error) :
    uids.foldlM (lookup schema select) k w = .error e w' ↔ LookupsFailed.At schema select uids k w e w' := by
  constructor
  · intro h
    obtain ⟨before, uid, after, mid, wm, hxs, hb, hf⟩ := foldlM_error_stop _ uids k w w' e h
    exact ⟨before, uid, after, mid, wm, hxs, lookupFold_success schema select before k w wm mid hb, hf⟩
  · rintro ⟨before, uid, after, mid, wm, rfl, ht, hf⟩
    exact foldlM_stop_error _ uid after before k mid w wm w' e ht.fold hf

/-- The entity at which a fold of point lookups stopped is one only: two splits of the same list, each with the
    lookups before the split completed from the same record and state and the actual lookup at the split failed, are
    the same split, with the same record and state before the failing lookup and the same error and final state. -/
theorem LookupTrace.stop_unique {schema : Authz.Schema} {select : Select}
    {before before₂ after after₂ : List EntityUID} {uid uid₂ : EntityUID}
    {k mid mid₂ : Known} {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hxs : before ++ uid :: after = before₂ ++ uid₂ :: after₂)
    (ht : LookupTrace schema select before k w mid wm)
    (hf : lookup schema select mid uid wm = .error e w')
    (ht₂ : LookupTrace schema select before₂ k w mid₂ wm₂)
    (hf₂ : lookup schema select mid₂ uid₂ wm₂ = .error e₂ w₂) :
    before = before₂ ∧ uid = uid₂ ∧ after = after₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ :=
  foldlM_stop_unique (lookup schema select) before before₂ k w hxs ht.fold hf ht₂.fold hf₂

/-- `ReferencesFailed` with the failure of the one lookup held as the failure of the actual `lookup`. -/
def ReferencesFailed.At (schema : Authz.Schema) (select : Select) (uids : List (Option EntityUID)) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before uid after mid wm, uids = before ++ some uid :: after ∧
    ReferenceTrace schema select before k w mid wm ∧
    lookup schema select mid uid wm = .error e w'

/-- The form with the actual failure gives `ReferencesFailed`. -/
theorem ReferencesFailed.of_at {schema : Authz.Schema} {select : Select} {uids : List (Option EntityUID)}
    {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ReferencesFailed.At schema select uids k w e w') : ReferencesFailed schema select uids k w e w' := by
  obtain ⟨before, uid, after, mid, wm, hxs, ht, hf⟩ := h
  exact ⟨before, uid, after, mid, wm, hxs, ht, lookup_error schema select mid uid wm w' e hf⟩

/-- The actual optional-UID fold ends with an error exactly when it stopped at one present UID, after the entries
    before it were handled in order, with the failure of the actual lookup of that UID. An absent optional UID is not
    a stopping element. -/
theorem referenceFold_error_iff (schema : Authz.Schema) (select : Select)
    (uids : List (Option EntityUID)) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (uids.foldlM (fun k o => match o with
      | some uid => lookup schema select k uid
      | none => pure k) k : IO Known) w = .error e w' ↔ ReferencesFailed.At schema select uids k w e w' := by
  constructor
  · intro h
    obtain ⟨before, o, after, mid, wm, hxs, hb, hf⟩ := foldlM_error_stop _ uids k w w' e h
    cases o with
    | none =>
      change EST.Out.ok mid wm = EST.Out.error e w' at hf
      cases hf
    | some uid =>
      exact ⟨before, uid, after, mid, wm, hxs, referenceFold_success schema select before k w wm mid hb, hf⟩
  · rintro ⟨before, uid, after, mid, wm, rfl, ht, hf⟩
    exact foldlM_stop_error _ (some uid) after before k mid w wm w' e ht.fold hf

/-- The present UID at which a fold of reference lookups stopped is one only (the same statement as
    `LookupTrace.stop_unique`, for `ReferenceTrace`). -/
theorem ReferenceTrace.stop_unique {schema : Authz.Schema} {select : Select}
    {before before₂ after after₂ : List (Option EntityUID)} {uid uid₂ : EntityUID}
    {k mid mid₂ : Known} {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hxs : before ++ some uid :: after = before₂ ++ some uid₂ :: after₂)
    (ht : ReferenceTrace schema select before k w mid wm)
    (hf : lookup schema select mid uid wm = .error e w')
    (ht₂ : ReferenceTrace schema select before₂ k w mid₂ wm₂)
    (hf₂ : lookup schema select mid₂ uid₂ wm₂ = .error e₂ w₂) :
    before = before₂ ∧ uid = uid₂ ∧ after = after₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ := by
  obtain ⟨hb, hu, ha, hm, hw, he, hw'⟩ := foldlM_stop_unique (fun k o => match o with
      | some uid => lookup schema select k uid
      | none => pure k) before before₂ k w hxs ht.fold hf ht₂.fold hf₂
  exact ⟨hb, Option.some.inj hu, ha, hm, hw, he, hw'⟩

/-- The actual reference acquisition ends with an error exactly when the operation proposes a row and the fold over
    the UIDs computed once from that row (`Authz.referencedUIDs`) stopped at one present UID
    (`ReferencesFailed.At`). -/
theorem loadReferences_error_iff (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (e : IO.Error) :
    loadReferences schema select k op w = .error e w' ↔
      ∃ t key new, op.newRow k.rows = some (t, key, new) ∧
        ReferencesFailed.At schema select (Authz.referencedUIDs schema t new) k w e w' := by
  unfold loadReferences
  cases hr : op.newRow k.rows with
  | none =>
    constructor
    · intro h
      change EST.Out.ok k w = EST.Out.error e w' at h
      cases h
    · rintro ⟨t, key, new, hn, -⟩
      cases hn
  | some row =>
    rcases row with ⟨t, key, new⟩
    constructor
    · intro h
      exact ⟨t, key, new, rfl, (referenceFold_error_iff schema select _ k w w' e).mp h⟩
    · rintro ⟨t₂, key₂, new₂, hn, hat⟩
      cases hn
      exact (referenceFold_error_iff schema select _ k w w' e).mpr hat

/-- `FiltersFailed` with the failure of the one fetch held as the failure of the actual `loadTable`
    (`loadTable_error_unique` names the one place inside that fetch). -/
def FiltersFailed.At (schema : Authz.Schema) (select : Select) (tfs : List (Table × List Filter)) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before tf after mid wm, tfs = before ++ tf :: after ∧
    FilterTrace schema select before k w mid wm ∧
    loadTable schema select mid tf.1 tf.2 wm = .error e w'

/-- The form with the actual failure gives `FiltersFailed`. -/
theorem FiltersFailed.of_at {schema : Authz.Schema} {select : Select} {tfs : List (Table × List Filter)}
    {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : FiltersFailed.At schema select tfs k w e w') : FiltersFailed schema select tfs k w e w' := by
  obtain ⟨before, tf, after, mid, wm, hxs, ht, hf⟩ := h
  exact ⟨before, tf, after, mid, wm, hxs, ht, loadTable_error schema select mid tf.1 tf.2 wm w' e hf⟩

/-- The actual table/filter fold ends with an error exactly when it stopped at one pair, after the fetches for the
    pairs before it completed in order, with the failure of the actual fetch for that pair
    (`FilterTrace.stop_unique`: that pair is one only). -/
theorem filterFold_error_iff (schema : Authz.Schema) (select : Select)
    (tfs : List (Table × List Filter)) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error) :
    tfs.foldlM (fun k tf => loadTable schema select k tf.1 tf.2) k w = .error e w' ↔
      FiltersFailed.At schema select tfs k w e w' := by
  constructor
  · intro h
    obtain ⟨before, tf, after, mid, wm, hxs, hb, hf⟩ := foldlM_error_stop _ tfs k w w' e h
    exact ⟨before, tf, after, mid, wm, hxs, filterFold_success schema select before k w wm mid hb, hf⟩
  · rintro ⟨before, tf, after, mid, wm, rfl, ht, hf⟩
    exact foldlM_stop_error _ tf after before k mid w wm w' e ht.fold hf

/-- The actual uniqueness acquisition ends with an error exactly when the fold over the filters computed once from
    the input rows and the operation (`Authz.uniqueFilters`) stopped at one of them (`FiltersFailed.At`). -/
theorem loadUnique_error_iff (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (e : IO.Error) :
    loadUnique schema select k op w = .error e w' ↔
      FiltersFailed.At schema select (Authz.uniqueFilters schema k.rows op) k w e w' :=
  filterFold_error_iff schema select _ k w w' e

/-! ## Named forms of the failures of the closure loops and the deletion-plan fold: the failed round is unique

`ClosureFailed` says in which round a failed closure loop stopped, and `DeletePlanFailed` at which entry a failed
deletion-plan fold stopped. Each holds the failure of the part that failed as a predicate (`LookupsFailed`,
`ClosureFailed`). The definitions below give forms of them (`….At`) that hold the failure of the actual fold of point
lookups or of the actual `closeOp` instead, with the rounds completed before the failed one counted
(`ClosureRounds`; `exhausted_iff_rounds` states that the success-side predicate `Exhausted` is `ClosureRounds`).
`closeWith` is the loop both `closeOp` and `closeList` run, with the computation of the unanswered
entities as a parameter; `closeOp_eq_closeWith` and `closeList_eq_closeWith` state that the two actual loops are
instances of it. The theorems state: a closure trace and a deletion-plan trace are normal terminations of the actual
loops and the actual fold (the converses of `closeOp_success`, `closeList_success` and `deletePlanFold_success`); each
of the two actual loops and the actual fold ends with an error exactly when its `….At` form holds; and the failed
round of a loop and the entry at which the fold stopped are one only. That the original predicates `ClosureFailed`
and `DeletePlanFailed` give these forms, and so determine the round or the entry, is at the end of this file
(`….to_at`). -/

/-- The loop `closeOp` and `closeList` both run, with the computation of the unanswered entities (`pending`) as a
    parameter. It is used only to state theorems; no execution path calls it. -/
def closeWith (schema : Authz.Schema) (select : Select) (pending : Known → List EntityUID) : Nat → Known → IO Known
  | 0, k => return k
  | fuel + 1, k => do
    match pending k with
    | [] => return k
    | uids =>
      let k ← uids.foldlM (lookup schema select) k
      closeWith schema select pending fuel k

/-- The actual operation closure is `closeWith` with the unanswered entities `missing` of that operation. -/
theorem closeOp_eq_closeWith (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation) (level fuel : Nat) :
    closeOp schema select principal generated action op level fuel =
      closeWith schema select (fun k => missing schema k principal generated action op level) fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext k
    simp only [closeOp, closeWith, ih] <;> cases missing schema k principal generated action op level <;> rfl

/-- The actual list closure is `closeWith` with the unanswered entities `missingList` of the fixed candidate keys. -/
theorem closeList_eq_closeWith (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key)
    (level fuel : Nat) :
    closeList schema select principal generated action table keys level fuel =
      closeWith schema select (fun k => missingList schema k principal generated action table keys level) fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext k
    simp only [closeList, closeWith, ih] <;>
      cases missingList schema k principal generated action table keys level <;> rfl

/-- A closure trace is a normal termination of the loop, with the trace's final record and state. -/
theorem ClosureTrace.closeWith_ok {schema : Authz.Schema} {select : Select} {pending : Known → List EntityUID}
    {fuel : Nat} {k out : Known} {w w' : Void IO.RealWorld}
    (h : ClosureTrace schema select pending fuel k w out w') :
    closeWith schema select pending fuel k w = .ok out w' := by
  induction h with
  | zero k w => rfl
  | @stopped fuel k w hm =>
    rw [closeWith.eq_2]
    simp only [hm]
    rfl
  | @continued fuel k w uid uids mid wm out w' hm ht _ ih =>
    rw [closeWith.eq_2]
    simp only [hm]
    rw [IOTrace.bind_of_ok ht.fold]
    exact ih

/-- The converse of `closeOp_success`: a closure trace over the unanswered entities `missing` of an operation is a
    normal termination of the actual `closeOp`, with the trace's final record and state. -/
theorem ClosureTrace.closeOp_ok {schema : Authz.Schema} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID} {op : Operation}
    {level fuel : Nat} {k out : Known} {w w' : Void IO.RealWorld}
    (h : ClosureTrace schema select (fun k => missing schema k principal generated action op level)
      fuel k w out w') :
    closeOp schema select principal generated action op level fuel k w = .ok out w' := by
  rw [closeOp_eq_closeWith]
  exact h.closeWith_ok

/-- The converse of `closeList_success`: a closure trace over the unanswered entities `missingList` of the candidate
    keys is a normal termination of the actual `closeList`, with the trace's final record and state. -/
theorem ClosureTrace.closeList_ok {schema : Authz.Schema} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID} {table : Table} {keys : List Key}
    {level fuel : Nat} {k out : Known} {w w' : Void IO.RealWorld}
    (h : ClosureTrace schema select
      (fun k => missingList schema k principal generated action table keys level) fuel k w out w') :
    closeList schema select principal generated action table keys level fuel k w = .ok out w' := by
  rw [closeList_eq_closeWith]
  exact h.closeWith_ok

/-- `n` rounds of a closure loop that each found unanswered entities and completed their lookups in order, from the
    record `k` and the state `w` to the record and the state the last of them left. It does not say whether a further
    round ran. -/
inductive ClosureRounds (schema : Authz.Schema) (select : Select) (pending : Known → List EntityUID) :
    Nat → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | zero (k w) : ClosureRounds schema select pending 0 k w k w
  | succ {n k w uid uids mid wm out w'} :
      pending k = uid :: uids →
      LookupTrace schema select (uid :: uids) k w mid wm →
      ClosureRounds schema select pending n mid wm out w' →
      ClosureRounds schema select pending (n + 1) k w out w'

/-- `Exhausted` is `ClosureRounds`: the same `n` rounds from the same record and IO state to the same record and
    state. `Exhausted` is the form the success-side theorems (`closeOp_closed`, `load_coversOp`) conclude with, and
    `ClosureRounds` the form the failure-side definition `ClosureFailed.At` holds. -/
theorem exhausted_iff_rounds {schema : Authz.Schema} {select : Select} {pending : Known → List EntityUID}
    {n : Nat} {k out : Known} {w w' : Void IO.RealWorld} :
    Exhausted schema select pending n k w out w' ↔ ClosureRounds schema select pending n k w out w' := by
  constructor
  · intro h
    induction n generalizing k w with
    | zero =>
      obtain ⟨rfl, rfl⟩ := h
      exact .zero _ _
    | succ n ih =>
      obtain ⟨hne, mid, wm, ht, hr⟩ := h
      cases hm : pending k with
      | nil => exact absurd hm hne
      | cons uid uids =>
        rw [hm] at ht
        exact .succ hm ht (ih hr)
  · intro h
    induction h with
    | zero k w => exact ⟨rfl, rfl⟩
    | succ hm ht _ ih => exact ⟨by rw [hm]; exact List.cons_ne_nil _ _, _, _, hm ▸ ht, ih⟩

/-- `ClosureFailed` with the failed round counted and its failure held as the failure of the actual fold of point
    lookups: `n` rounds completed (`ClosureRounds`), a round was left (`n < fuel`), the record they left has
    unanswered entities, and the actual fold over exactly those entities failed (`lookupFold_error_iff` names the
    entity at which that fold stopped). -/
def ClosureFailed.At (schema : Authz.Schema) (select : Select) (pending : Known → List EntityUID)
    (fuel : Nat) (k : Known) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ n mid wm, n < fuel ∧ ClosureRounds schema select pending n k w mid wm ∧ pending mid ≠ [] ∧
    (pending mid).foldlM (lookup schema select) mid wm = .error e w'

/-- The form with the counted round and the actual failure gives `ClosureFailed`. -/
theorem ClosureFailed.of_at {schema : Authz.Schema} {select : Select} {pending : Known → List EntityUID}
    {fuel : Nat} {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ClosureFailed.At schema select pending fuel k w e w') :
    ClosureFailed schema select pending fuel k w e w' := by
  obtain ⟨n, mid, wm, hlt, hr, hne, hf⟩ := h
  induction hr generalizing fuel with
  | zero k w =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hm : pending k with
      | nil => exact absurd hm hne
      | cons uid uids =>
        rw [hm] at hf
        exact .here hm (lookupFold_error schema select _ k w w' e hf)
  | @succ n k w uid uids mid wm out wo hm ht _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel => exact .later hm ht (ih (by omega) hne hf)

/-- The loop ends with an error exactly when, after some number of completed rounds smaller than its bound, the
    actual fold of point lookups over the unanswered entities of the next round failed, with the loop's error and
    final state. -/
theorem closeWith_error_iff (schema : Authz.Schema) (select : Select) (pending : Known → List EntityUID)
    (fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error) :
    closeWith schema select pending fuel k w = .error e w' ↔
      ClosureFailed.At schema select pending fuel k w e w' := by
  constructor
  · intro h
    induction fuel generalizing k w with
    | zero =>
      change EST.Out.ok k w = EST.Out.error e w' at h
      cases h
    | succ fuel ih =>
      rw [closeWith.eq_2] at h
      cases hm : pending k with
      | nil =>
        simp only [hm] at h
        change EST.Out.ok k w = EST.Out.error e w' at h
        cases h
      | cons uid uids =>
        simp only [hm] at h
        rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
        · exact ⟨0, k, w, by omega, .zero _ _, by rw [hm]; exact List.cons_ne_nil _ _, by rw [hm]; exact h1⟩
        · obtain ⟨n, mid', wm', hlt, hr, hne, hf⟩ := ih mid wm h2
          exact ⟨n + 1, mid', wm', by omega,
            .succ hm (lookupFold_success schema select _ k w wm mid hs) hr, hne, hf⟩
  · rintro ⟨n, mid, wm, hlt, hr, hne, hf⟩
    induction hr generalizing fuel with
    | zero k w =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [closeWith.eq_2]
        cases hm : pending k with
        | nil => exact absurd hm hne
        | cons uid uids =>
          rw [hm] at hf
          simp only []
          exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hf)
    | @succ n k w uid uids mid wm out wo hm ht _ ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [closeWith.eq_2]
        simp only [hm]
        rw [IOTrace.bind_of_ok ht.fold]
        exact ih fuel (by omega) hne hf

/-- The actual operation closure ends with an error exactly when `ClosureFailed.At` holds for the unanswered
    entities `missing` of that operation, recomputed per round. -/
theorem closeOp_error_iff (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (op : Operation)
    (level fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error) :
    closeOp schema select principal generated action op level fuel k w = .error e w' ↔
      ClosureFailed.At schema select (fun k => missing schema k principal generated action op level)
        fuel k w e w' := by
  rw [closeOp_eq_closeWith]
  exact closeWith_error_iff schema select _ fuel k w w' e

/-- The actual list closure ends with an error exactly when `ClosureFailed.At` holds for the union `missingList` of
    the fixed candidate keys, recomputed per round. -/
theorem closeList_error_iff (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key)
    (level fuel : Nat) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error) :
    closeList schema select principal generated action table keys level fuel k w = .error e w' ↔
      ClosureFailed.At schema select
        (fun k => missingList schema k principal generated action table keys level) fuel k w e w' := by
  rw [closeList_eq_closeWith]
  exact closeWith_error_iff schema select _ fuel k w w' e

/-- The failed round of a closure loop is one only: two counts of completed rounds from the same record and state,
    each followed by a failure of the actual fold of point lookups over the unanswered entities of the record those
    rounds left, are the same count, with the same record and state before the failing fold and the same error and
    final state. -/
theorem ClosureRounds.stop_unique {schema : Authz.Schema} {select : Select} {pending : Known → List EntityUID}
    {n n₂ : Nat} {k mid mid₂ : Known} {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hr : ClosureRounds schema select pending n k w mid wm)
    (hf : (pending mid).foldlM (lookup schema select) mid wm = .error e w')
    (hr₂ : ClosureRounds schema select pending n₂ k w mid₂ wm₂)
    (hf₂ : (pending mid₂).foldlM (lookup schema select) mid₂ wm₂ = .error e₂ w₂) :
    n = n₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ := by
  induction hr generalizing n₂ with
  | zero k w =>
    cases hr₂ with
    | zero =>
      rw [hf] at hf₂
      cases hf₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ hm₂ ht₂ _ =>
      rw [hm₂, ht₂.fold] at hf
      cases hf
  | @succ n k w uid uids next wn mid wm hm ht _ ih =>
    cases hr₂ with
    | zero =>
      rw [hm, ht.fold] at hf₂
      cases hf₂
    | succ hm₂ ht₂ hr₂' =>
      rw [hm] at hm₂
      cases hm₂
      have hx := ht.fold
      rw [ht₂.fold] at hx
      cases hx
      obtain ⟨rfl, h⟩ := ih hf hr₂'
      exact ⟨rfl, h⟩

/-- The converse of `deletePlanFold_success`: a deletion-plan trace is a normal termination of the actual fold of
    closures over the supplied plan, with the trace's final record and state. -/
theorem DeletePlanTrace.fold {schema : Authz.Schema} {select : Select}
    {principal : Principal} {generated : Generated} {level : Nat}
    {entries : List (EntityUID × Table × Key)} {k out : Known} {w w' : Void IO.RealWorld}
    (h : DeletePlanTrace schema select principal generated level entries k w out w') :
    (entries.foldlM (fun k e =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k) k : IO Known) w
        = .ok out w' := by
  induction h with
  | nil k w => rfl
  | @cons entry entries k w mid wm out w' hc _ ih =>
    simp only [List.foldlM_cons]
    rw [IOTrace.bind_of_ok hc.closeOp_ok]
    exact ih

/-- `DeletePlanFailed` with the failure of the one closure held as the failure of the actual `closeOp`
    (`closeOp_error_iff` names the failed round of that closure). -/
def DeletePlanFailed.At (schema : Authz.Schema) (select : Select) (principal : Principal) (generated : Generated)
    (level : Nat) (entries : List (EntityUID × Table × Key)) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before entry after mid wm, entries = before ++ entry :: after ∧
    DeletePlanTrace schema select principal generated level before k w mid wm ∧
    closeOp schema select principal generated entry.1 (.delete entry.2.1 entry.2.2) level (level + 1) mid wm
      = .error e w'

/-- The form with the actual failure gives `DeletePlanFailed`. -/
theorem DeletePlanFailed.of_at {schema : Authz.Schema} {select : Select}
    {principal : Principal} {generated : Generated} {level : Nat}
    {entries : List (EntityUID × Table × Key)} {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : DeletePlanFailed.At schema select principal generated level entries k w e w') :
    DeletePlanFailed schema select principal generated level entries k w e w' := by
  obtain ⟨before, entry, after, mid, wm, hxs, ht, hf⟩ := h
  exact ⟨before, entry, after, mid, wm, hxs, ht,
    closeOp_error schema select principal generated entry.1 _ level (level + 1) mid wm w' e hf⟩

/-- The actual deletion-plan fold ends with an error exactly when, for some entry of the supplied plan, the closures
    of the entries before it completed in order and the actual closure of that entry failed, with the fold's error
    and final state. It does not assert that the supplied plan contains every required deletion. -/
theorem deletePlanFold_error_iff (schema : Authz.Schema) (select : Select)
    (principal : Principal) (generated : Generated) (level : Nat)
    (entries : List (EntityUID × Table × Key)) (k : Known) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (entries.foldlM (fun k e =>
      closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k) k : IO Known) w
        = .error e w' ↔
      DeletePlanFailed.At schema select principal generated level entries k w e w' := by
  constructor
  · intro h
    obtain ⟨before, entry, after, mid, wm, hxs, hb, hf⟩ := foldlM_error_stop _ entries k w w' e h
    exact ⟨before, entry, after, mid, wm, hxs,
      deletePlanFold_success schema select principal generated level before k w wm mid hb, hf⟩
  · rintro ⟨before, entry, after, mid, wm, rfl, ht, hf⟩
    exact foldlM_stop_error _ entry after before k mid w wm w' e ht.fold hf

/-- The entry at which a deletion-plan fold stopped is one only: two splits of the same plan, each with the closures
    before the split completed from the same record and state and the actual closure at the split failed, are the
    same split, with the same record and state before the failing closure and the same error and final state. -/
theorem DeletePlanTrace.stop_unique {schema : Authz.Schema} {select : Select}
    {principal : Principal} {generated : Generated} {level : Nat}
    {before before₂ after after₂ : List (EntityUID × Table × Key)} {entry entry₂ : EntityUID × Table × Key}
    {k mid mid₂ : Known} {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hxs : before ++ entry :: after = before₂ ++ entry₂ :: after₂)
    (ht : DeletePlanTrace schema select principal generated level before k w mid wm)
    (hf : closeOp schema select principal generated entry.1 (.delete entry.2.1 entry.2.2) level (level + 1) mid wm
      = .error e w')
    (ht₂ : DeletePlanTrace schema select principal generated level before₂ k w mid₂ wm₂)
    (hf₂ : closeOp schema select principal generated entry₂.1 (.delete entry₂.2.1 entry₂.2.2) level (level + 1)
      mid₂ wm₂ = .error e₂ w₂) :
    before = before₂ ∧ entry = entry₂ ∧ after = after₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ :=
  foldlM_stop_unique (fun k (e : EntityUID × Table × Key) =>
    closeOp schema select principal generated e.1 (.delete e.2.1 e.2.2) level (level + 1) k)
    (x := entry) (x₂ := entry₂) before before₂ k w hxs ht.fold hf ht₂.fold hf₂

/-! ## Named forms of the failures of the cascade acquisition: the failed step is unique

`CascadeReferencesFailed`, `CascadeFrontierFailed` and `CascadeFailed` say where a failed cascade acquisition stopped:
at which declaration the inner loop of one removed row stopped, in the inner loop of which frontier entry the outer
loop of one step stopped, and in which step the bounded acquisition stopped. Each holds the failure of the part that
failed as a predicate (`LoadTableFailed`, `CascadeReferencesFailed`, `CascadeFrontierFailed`). The definitions below
give forms of them (`….At`) that hold the failure of the actual `loadTable`, of the actual inner loop or of the actual
outer loop instead, with the steps completed before the failed one counted (`CascadeSteps`). The theorems state: the
three cascade traces are normal terminations of the two actual loops and of the actual `loadCascade` (the converses of
`cascadeReferences_success`, `cascadeFrontier_success` and `loadCascade_success`); each of the two actual loops and
the actual `loadCascade` ends with an error exactly when its `….At` form holds; and two splits of the declarations,
two splits of the frontier or two counts of completed steps that each hold the failure of the actual part are the
same. That the original predicates `CascadeReferencesFailed`, `CascadeFrontierFailed` and `CascadeFailed` give these
forms, and so determine the declaration, the entry or the step, is at the end of this file (`….to_at`). -/

/-! ### The element at which a for-loop stopped -/

/-- A for-loop over a list that ends with an error stopped at one element: the loop over the elements before it ended
    normally in some state, and the body for that element failed on that state with the loop's error and final
    state. -/
theorem forIn_error_stop {α σ : Type} (g : α → σ → IO (ForInStep σ)) :
    ∀ (xs : List α) (s : σ) (w w' : Void IO.RealWorld) (e : IO.Error),
      (forIn xs s g : IO σ) w = .error e w' →
      ∃ before x after mid wm, xs = before ++ x :: after ∧
        (forIn before s g : IO σ) w = .ok mid wm ∧ g x mid wm = .error e w' := by
  intro xs
  induction xs with
  | nil =>
    intro s w w' e h
    simp only [List.forIn_nil] at h
    change EST.Out.ok s w = EST.Out.error e w' at h
    cases h
  | cons x xs ih =>
    intro s w w' e h
    simp only [List.forIn_cons] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨step, wn, hn, h2⟩
    · refine ⟨[], x, xs, s, w, rfl, ?_, h1⟩
      simp only [List.forIn_nil]
      rfl
    · cases step with
      | done s' =>
        change EST.Out.ok s' wn = EST.Out.error e w' at h2
        cases h2
      | yield s' =>
        obtain ⟨before, y, after, mid, wm, rfl, hp, hf⟩ := ih s' wn w' e h2
        refine ⟨x :: before, y, after, mid, wm, rfl, ?_, hf⟩
        simp only [List.forIn_cons]
        rw [IOTrace.bind_of_ok hn]
        exact hp

/-- The converse of `forIn_error_stop`, for a body that never breaks out of the loop (`hy`): if the loop over the
    elements before one element ends normally and the body for that element fails on its state, the loop over the
    whole list ends with that error in that state, whatever follows that element in the list. -/
theorem forIn_stop_error {α σ : Type} (g : α → σ → IO (ForInStep σ))
    (hy : ∀ x s w out w', g x s w = .ok out w' → ∃ s', out = .yield s') (x : α) (after : List α) :
    ∀ (before : List α) (s mid : σ) (w wm w' : Void IO.RealWorld) (e : IO.Error),
      (forIn before s g : IO σ) w = .ok mid wm → g x mid wm = .error e w' →
      (forIn (before ++ x :: after) s g : IO σ) w = .error e w' := by
  intro before
  induction before with
  | nil =>
    intro s mid w wm w' e hb hf
    simp only [List.forIn_nil] at hb
    change EST.Out.ok s w = EST.Out.ok mid wm at hb
    cases hb
    simp only [List.nil_append, List.forIn_cons]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hf)
  | cons y before ih =>
    intro s mid w wm w' e hb hf
    simp only [List.forIn_cons] at hb
    obtain ⟨step, wn, hn, hb'⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb
    obtain ⟨s', rfl⟩ := hy y s w step wn hn
    simp only [List.cons_append, List.forIn_cons]
    rw [IOTrace.bind_of_ok hn]
    exact ih s' mid wn wm w' e hb' hf

/-- The element at which a for-loop whose body never breaks out of the loop (`hy`) stopped is one only: two splits of
    the same list, each with the loop over the elements before ending normally from the same loop state and IO state
    and the body for the element at the split failing, are the same split, with the same loop state and IO state
    before the failing body and the same error and final state. -/
theorem forIn_stop_unique {α σ : Type} (g : α → σ → IO (ForInStep σ))
    (hy : ∀ x s w out w', g x s w = .ok out w' → ∃ s', out = .yield s') {x x₂ : α} {after after₂ : List α}
    {mid mid₂ : σ} {wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} :
    ∀ (before before₂ : List α) (s : σ) (w : Void IO.RealWorld),
      before ++ x :: after = before₂ ++ x₂ :: after₂ →
      (forIn before s g : IO σ) w = .ok mid wm → g x mid wm = .error e w' →
      (forIn before₂ s g : IO σ) w = .ok mid₂ wm₂ → g x₂ mid₂ wm₂ = .error e₂ w₂ →
      before = before₂ ∧ x = x₂ ∧ after = after₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ := by
  intro before
  induction before with
  | nil =>
    intro before₂ s w hxs hb hf hb₂ hf₂
    simp only [List.forIn_nil] at hb
    change EST.Out.ok s w = EST.Out.ok mid wm at hb
    cases hb
    cases before₂ with
    | nil =>
      simp only [List.forIn_nil] at hb₂
      change EST.Out.ok _ _ = EST.Out.ok mid₂ wm₂ at hb₂
      cases hb₂
      simp only [List.nil_append, List.cons.injEq] at hxs
      obtain ⟨rfl, rfl⟩ := hxs
      rw [hf] at hf₂
      cases hf₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons y before₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, -⟩ := hxs
      simp only [List.forIn_cons] at hb₂
      obtain ⟨next, wn, hn, -⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb₂
      rw [hf] at hn
      cases hn
  | cons y before ih =>
    intro before₂ s w hxs hb hf hb₂ hf₂
    simp only [List.forIn_cons] at hb
    obtain ⟨step, wn, hn, hb'⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb
    cases before₂ with
    | nil =>
      simp only [List.forIn_nil] at hb₂
      change EST.Out.ok s w = EST.Out.ok mid₂ wm₂ at hb₂
      cases hb₂
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, -⟩ := hxs
      rw [hf₂] at hn
      cases hn
    | cons y₂ before₂ =>
      simp only [List.cons_append, List.cons.injEq] at hxs
      obtain ⟨rfl, hxs⟩ := hxs
      simp only [List.forIn_cons] at hb₂
      obtain ⟨step₂, wn₂, hn₂, hb₂'⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb₂
      rw [hn] at hn₂
      cases hn₂
      obtain ⟨s', rfl⟩ := hy y s w step wn hn
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ih before₂ s' wn hxs hb' hf hb₂' hf₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The inner loop: the declarations referencing one removed row -/

/-- The actual body of the inner cascade loop never breaks out of the loop. -/
theorem cascadeReference_yields (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (r : Reference) (s : Known × List (Table × Key)) (w : Void IO.RealWorld)
    (out : ForInStep (Known × List (Table × Key))) (w' : Void IO.RealWorld)
    (h : cascadeReference schema select uid r s w = .ok out w') : ∃ s', out = .yield s' := by
  obtain ⟨mid, _, rfl⟩ := cascadeReference_success schema select uid r s.1 s.2 w w' out h
  exact ⟨_, rfl⟩

/-- When its one table fetch ends normally, the actual body of the inner cascade loop ends normally in the state that
    fetch left, yielding the fetched record and the next frontier extended from it (`cascadeNext`). -/
theorem cascadeReference_ok {schema : Authz.Schema} {select : Select} {uid : EntityUID} {r : Reference}
    {s : Known × List (Table × Key)} {w wm : Void IO.RealWorld} {mid : Known}
    (h : loadTable schema select s.1 r.table (Reference.filterOf r.column uid) w = .ok mid wm) :
    cascadeReference schema select uid r s w = .ok (.yield (mid, cascadeNext r uid mid s.2)) wm := by
  unfold cascadeReference
  rw [IOTrace.bind_of_ok h]
  cases hd : r.onDelete <;> simp only [cascadeNext, hd] <;> rfl

/-- The actual body of the inner cascade loop ends with an error exactly when its one table fetch does, with the same
    error and final state. -/
theorem cascadeReference_error_iff (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (r : Reference) (s : Known × List (Table × Key)) (w w' : Void IO.RealWorld) (e : IO.Error) :
    cascadeReference schema select uid r s w = .error e w' ↔
      loadTable schema select s.1 r.table (Reference.filterOf r.column uid) w = .error e w' := by
  constructor
  · intro h
    unfold cascadeReference at h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨k, wm, _, h2⟩
    · exact h1
    · cases hd : r.onDelete <;> simp only [hd] at h2 <;>
        (change EST.Out.ok _ _ = EST.Out.error _ _ at h2; cases h2)
  · intro h
    unfold cascadeReference
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl h)

/-- The converse of `cascadeReferences_success`: a trace of the inner cascade loop is a normal termination of the
    actual for-loop, with the trace's final record, next frontier and state. -/
theorem CascadeReferencesTrace.forIn_ok {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {rs : List Reference} {s out : Known × List (Table × Key)} {w w' : Void IO.RealWorld}
    (h : CascadeReferencesTrace schema select uid rs s w out w') :
    (forIn rs s (cascadeReference schema select uid) : IO _) w = .ok out w' := by
  induction h with
  | nil s w =>
    simp only [List.forIn_nil]
    rfl
  | @cons r rs k next w mid wm out w' ht _ ih =>
    have hl : loadTable schema select k r.table (Reference.filterOf r.column uid) w = .ok mid wm := by
      have hfold := ht.fold
      simp only [List.foldlM_cons, List.foldlM_nil] at hfold
      obtain ⟨a, wa, h1, h2⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hfold
      change EST.Out.ok a wa = EST.Out.ok mid wm at h2
      cases h2
      exact h1
    simp only [List.forIn_cons]
    rw [IOTrace.bind_of_ok (cascadeReference_ok (s := (k, next)) hl)]
    exact ih

/-- `CascadeReferencesFailed` with the failure of the one fetch held as the failure of the actual `loadTable`
    (`loadTable_error_unique` names the one place inside that fetch). -/
def CascadeReferencesFailed.At (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (rs : List Reference) (s : Known × List (Table × Key))
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before r after mid wm, rs = before ++ r :: after ∧
    CascadeReferencesTrace schema select uid before s w mid wm ∧
    loadTable schema select mid.1 r.table (Reference.filterOf r.column uid) wm = .error e w'

/-- The form with the actual failure gives `CascadeReferencesFailed`. -/
theorem CascadeReferencesFailed.of_at {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {rs : List Reference} {s : Known × List (Table × Key)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : CascadeReferencesFailed.At schema select uid rs s w e w') :
    CascadeReferencesFailed schema select uid rs s w e w' := by
  obtain ⟨before, r, after, mid, wm, hxs, ht, hf⟩ := h
  exact ⟨before, r, after, mid, wm, hxs, ht,
    loadTable_error schema select mid.1 r.table (Reference.filterOf r.column uid) wm w' e hf⟩

/-- The actual inner cascade for-loop ends with an error exactly when, for some declaration of the supplied list, the
    fetches for the declarations before it completed in order with their frontier extensions and the actual fetch for
    that declaration failed, with the loop's error and final state. -/
theorem cascadeReferences_error_iff (schema : Authz.Schema) (select : Select) (uid : EntityUID)
    (rs : List Reference) (s : Known × List (Table × Key)) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (forIn rs s (cascadeReference schema select uid) : IO _) w = .error e w' ↔
      CascadeReferencesFailed.At schema select uid rs s w e w' := by
  constructor
  · intro h
    obtain ⟨before, r, after, mid, wm, hxs, hb, hf⟩ :=
      forIn_error_stop (cascadeReference schema select uid) rs s w w' e h
    exact ⟨before, r, after, mid, wm, hxs, cascadeReferences_success schema select uid before s w wm mid hb,
      (cascadeReference_error_iff schema select uid r mid wm w' e).mp hf⟩
  · rintro ⟨before, r, after, mid, wm, rfl, ht, hf⟩
    exact forIn_stop_error (cascadeReference schema select uid) (cascadeReference_yields schema select uid)
      r after before s mid w wm w' e ht.forIn_ok ((cascadeReference_error_iff schema select uid r mid wm w' e).mpr hf)

/-- The declaration at which the inner cascade loop stopped is one only: two splits of the same list of declarations,
    each with the fetches before the split completed from the same record, next frontier and state and the actual
    fetch at the split failed, are the same split, with the same record, next frontier and state before the failing
    fetch and the same error and final state. -/
theorem CascadeReferencesTrace.stop_unique {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {before before₂ after after₂ : List Reference} {r r₂ : Reference}
    {s mid mid₂ : Known × List (Table × Key)} {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hxs : before ++ r :: after = before₂ ++ r₂ :: after₂)
    (ht : CascadeReferencesTrace schema select uid before s w mid wm)
    (hf : loadTable schema select mid.1 r.table (Reference.filterOf r.column uid) wm = .error e w')
    (ht₂ : CascadeReferencesTrace schema select uid before₂ s w mid₂ wm₂)
    (hf₂ : loadTable schema select mid₂.1 r₂.table (Reference.filterOf r₂.column uid) wm₂ = .error e₂ w₂) :
    before = before₂ ∧ r = r₂ ∧ after = after₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ :=
  forIn_stop_unique (cascadeReference schema select uid) (cascadeReference_yields schema select uid)
    (x := r) (x₂ := r₂) before before₂ s w hxs
    ht.forIn_ok ((cascadeReference_error_iff schema select uid r mid wm w' e).mpr hf)
    ht₂.forIn_ok ((cascadeReference_error_iff schema select uid r₂ mid₂ wm₂ w₂ e₂).mpr hf₂)

/-! ### The outer loop: the entries of one step's frontier -/

/-- The actual body of the outer cascade loop never breaks out of the loop. -/
theorem cascadeFrontier_step_yields (schema : Authz.Schema) (select : Select)
    (entry : Table × Key) (s : Known × List (Table × Key)) (w : Void IO.RealWorld)
    (out : ForInStep (Known × List (Table × Key))) (w' : Void IO.RealWorld)
    (h : cascadeFrontier schema select entry s w = .ok out w') : ∃ s', out = .yield s' := by
  unfold cascadeFrontier at h
  obtain ⟨mid, wm, _, h2⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  change EST.Out.ok (.yield mid) wm = EST.Out.ok out w' at h2
  cases h2
  exact ⟨_, rfl⟩

/-- When its inner loop ends normally, the actual body of the outer cascade loop ends normally in the same state,
    yielding what the inner loop returned. -/
theorem cascadeFrontier_step_ok {schema : Authz.Schema} {select : Select} {entry : Table × Key}
    {s mid : Known × List (Table × Key)} {w wm : Void IO.RealWorld}
    (h : (forIn (schema.constraints.references.filter (·.target == entry.1)) s
      (cascadeReference schema select ⟨entry.1, entry.2⟩) : IO _) w = .ok mid wm) :
    cascadeFrontier schema select entry s w = .ok (.yield mid) wm := by
  unfold cascadeFrontier
  rw [IOTrace.bind_of_ok h]
  rfl

/-- The actual body of the outer cascade loop ends with an error exactly when its inner loop — over the declarations
    targeting the entry's table — does, with the same error and final state. -/
theorem cascadeFrontier_step_error_iff (schema : Authz.Schema) (select : Select)
    (entry : Table × Key) (s : Known × List (Table × Key)) (w w' : Void IO.RealWorld) (e : IO.Error) :
    cascadeFrontier schema select entry s w = .error e w' ↔
      (forIn (schema.constraints.references.filter (·.target == entry.1)) s
        (cascadeReference schema select ⟨entry.1, entry.2⟩) : IO _) w = .error e w' := by
  constructor
  · intro h
    unfold cascadeFrontier at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, _, h2⟩
    · exact h1
    · change EST.Out.ok _ _ = EST.Out.error _ _ at h2
      cases h2
  · intro h
    unfold cascadeFrontier
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl h)

/-- The converse of `cascadeFrontier_success`: a trace of the outer cascade loop is a normal termination of the
    actual for-loop, with the trace's final record, next frontier and state. -/
theorem CascadeFrontierTrace.forIn_ok {schema : Authz.Schema} {select : Select}
    {entries : List (Table × Key)} {s out : Known × List (Table × Key)} {w w' : Void IO.RealWorld}
    (h : CascadeFrontierTrace schema select entries s w out w') :
    (forIn entries s (cascadeFrontier schema select) : IO _) w = .ok out w' := by
  induction h with
  | nil s w =>
    simp only [List.forIn_nil]
    rfl
  | @cons entry entries s w mid wm out w' hr _ ih =>
    simp only [List.forIn_cons]
    rw [IOTrace.bind_of_ok (cascadeFrontier_step_ok hr.forIn_ok)]
    exact ih

/-- `CascadeFrontierFailed` with the failure of the one inner loop held as the failure of the actual for-loop over
    the declarations targeting that entry's table (`cascadeReferences_error_iff` gives a declaration at which that
    loop stopped, `CascadeReferencesTrace.stop_unique` that it is one only). -/
def CascadeFrontierFailed.At (schema : Authz.Schema) (select : Select)
    (entries : List (Table × Key)) (s : Known × List (Table × Key))
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before entry after mid wm, entries = before ++ entry :: after ∧
    CascadeFrontierTrace schema select before s w mid wm ∧
    (forIn (schema.constraints.references.filter (·.target == entry.1)) mid
      (cascadeReference schema select ⟨entry.1, entry.2⟩) : IO _) wm = .error e w'

/-- The form with the actual failure gives `CascadeFrontierFailed`. -/
theorem CascadeFrontierFailed.of_at {schema : Authz.Schema} {select : Select}
    {entries : List (Table × Key)} {s : Known × List (Table × Key)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : CascadeFrontierFailed.At schema select entries s w e w') :
    CascadeFrontierFailed schema select entries s w e w' := by
  obtain ⟨before, entry, after, mid, wm, hxs, ht, hf⟩ := h
  exact ⟨before, entry, after, mid, wm, hxs, ht, cascadeReferences_error schema select _ _ mid wm w' e hf⟩

/-- The actual outer cascade for-loop ends with an error exactly when, for some entry of the supplied frontier, the
    inner loops of the entries before it completed in order and the actual inner loop of that entry failed, with the
    loop's error and final state. -/
theorem cascadeFrontier_error_iff (schema : Authz.Schema) (select : Select)
    (entries : List (Table × Key)) (s : Known × List (Table × Key)) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (forIn entries s (cascadeFrontier schema select) : IO _) w = .error e w' ↔
      CascadeFrontierFailed.At schema select entries s w e w' := by
  constructor
  · intro h
    obtain ⟨before, entry, after, mid, wm, hxs, hb, hf⟩ :=
      forIn_error_stop (cascadeFrontier schema select) entries s w w' e h
    exact ⟨before, entry, after, mid, wm, hxs, cascadeFrontier_success schema select before s w wm mid hb,
      (cascadeFrontier_step_error_iff schema select entry mid wm w' e).mp hf⟩
  · rintro ⟨before, entry, after, mid, wm, rfl, ht, hf⟩
    exact forIn_stop_error (cascadeFrontier schema select) (cascadeFrontier_step_yields schema select)
      entry after before s mid w wm w' e ht.forIn_ok
      ((cascadeFrontier_step_error_iff schema select entry mid wm w' e).mpr hf)

/-- The frontier entry in whose inner loop the outer cascade loop stopped is one only: two splits of the same
    frontier, each with the inner loops before the split completed from the same record, next frontier and state and
    the actual inner loop at the split failed, are the same split, with the same record, next frontier and state
    before the failing inner loop and the same error and final state. -/
theorem CascadeFrontierTrace.stop_unique {schema : Authz.Schema} {select : Select}
    {before before₂ after after₂ : List (Table × Key)} {entry entry₂ : Table × Key}
    {s mid mid₂ : Known × List (Table × Key)} {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hxs : before ++ entry :: after = before₂ ++ entry₂ :: after₂)
    (ht : CascadeFrontierTrace schema select before s w mid wm)
    (hf : (forIn (schema.constraints.references.filter (·.target == entry.1)) mid
      (cascadeReference schema select ⟨entry.1, entry.2⟩) : IO _) wm = .error e w')
    (ht₂ : CascadeFrontierTrace schema select before₂ s w mid₂ wm₂)
    (hf₂ : (forIn (schema.constraints.references.filter (·.target == entry₂.1)) mid₂
      (cascadeReference schema select ⟨entry₂.1, entry₂.2⟩) : IO _) wm₂ = .error e₂ w₂) :
    before = before₂ ∧ entry = entry₂ ∧ after = after₂ ∧ mid = mid₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ :=
  forIn_stop_unique (cascadeFrontier schema select) (cascadeFrontier_step_yields schema select)
    (x := entry) (x₂ := entry₂) before before₂ s w hxs
    ht.forIn_ok ((cascadeFrontier_step_error_iff schema select entry mid wm w' e).mpr hf)
    ht₂.forIn_ok ((cascadeFrontier_step_error_iff schema select entry₂ mid₂ wm₂ w₂ e₂).mpr hf₂)

/-! ### The bounded acquisition: the steps -/

/-- One step of the actual `loadCascade`, written with the named body of its outer loop: the outer loop over the
    frontier started with an empty next frontier, then the end when the next frontier it produced is empty and the
    acquisition with one step less from that frontier otherwise. -/
theorem loadCascade_succ (schema : Authz.Schema) (select : Select)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key)) :
    loadCascade schema select (fuel + 1) k frontier = (do
      let s ← forIn frontier (k, []) (cascadeFrontier schema select)
      if s.2.isEmpty then pure s.1 else loadCascade schema select fuel s.1 s.2 : IO Known) := by
  rw [loadCascade.eq_2]
  rfl

/-- The converse of `loadCascade_success`: a cascade trace is a normal termination of the actual `loadCascade`, with
    the trace's final record and state. -/
theorem CascadeTrace.loadCascade_ok {schema : Authz.Schema} {select : Select}
    {fuel : Nat} {k out : Known} {frontier : List (Table × Key)} {w w' : Void IO.RealWorld}
    (h : CascadeTrace schema select fuel k frontier w out w') :
    loadCascade schema select fuel k frontier w = .ok out w' := by
  induction h with
  | zero k frontier w => rfl
  | @stopped fuel k frontier w mid next wm ht hn =>
    rw [loadCascade_succ, IOTrace.bind_of_ok ht.forIn_ok]
    show (if next.isEmpty then pure mid else loadCascade schema select fuel mid next : IO Known) wm = _
    simp only [hn, ↓reduceIte]
    rfl
  | @continued fuel k frontier w mid next wm out w' ht hn _ ih =>
    rw [loadCascade_succ, IOTrace.bind_of_ok ht.forIn_ok]
    show (if next.isEmpty then pure mid else loadCascade schema select fuel mid next : IO Known) wm = _
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact ih

/-- `n` steps of a cascade acquisition whose outer loops each completed in order and produced a next frontier that
    was not empty, from the record `k`, the frontier and the state `w` to the record, the frontier and the state the
    last of them left. It does not say whether a further step ran. -/
inductive CascadeSteps (schema : Authz.Schema) (select : Select) :
    Nat → Known → List (Table × Key) → Void IO.RealWorld →
      Known → List (Table × Key) → Void IO.RealWorld → Prop where
  | zero (k frontier w) : CascadeSteps schema select 0 k frontier w k frontier w
  | succ {n k frontier w mid next wm out last w'} :
      CascadeFrontierTrace schema select frontier (k, []) w (mid, next) wm →
      next.isEmpty = false →
      CascadeSteps schema select n mid next wm out last w' →
      CascadeSteps schema select (n + 1) k frontier w out last w'

/-- `CascadeFailed` with the failed step counted and its failure held as the failure of the actual outer loop: `n`
    steps completed (`CascadeSteps`), a step was left (`n < fuel`), and the actual outer loop over the frontier those
    steps left, started with an empty next frontier, failed (`cascadeFrontier_error_iff` gives a frontier entry in
    whose inner loop it stopped, `CascadeFrontierTrace.stop_unique` that it is one only). -/
def CascadeFailed.At (schema : Authz.Schema) (select : Select)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key))
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ n mid step wm, n < fuel ∧ CascadeSteps schema select n k frontier w mid step wm ∧
    (forIn step (mid, ([] : List (Table × Key))) (cascadeFrontier schema select) : IO _) wm = .error e w'

/-- The form with the counted step and the actual failure gives `CascadeFailed`. -/
theorem CascadeFailed.of_at {schema : Authz.Schema} {select : Select}
    {fuel : Nat} {k : Known} {frontier : List (Table × Key)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : CascadeFailed.At schema select fuel k frontier w e w') :
    CascadeFailed schema select fuel k frontier w e w' := by
  obtain ⟨n, mid, step, wm, hlt, hs, hf⟩ := h
  induction hs generalizing fuel with
  | zero k frontier w =>
    cases fuel with
    | zero => omega
    | succ fuel => exact .here (cascadeFrontier_error schema select frontier (k, []) w w' e hf)
  | @succ n k frontier w mid next wm out last wo ht hn _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel => exact .later ht hn (ih (by omega) hf)

/-- The actual bounded cascade acquisition ends with an error exactly when, after some number, smaller than its
    bound, of completed steps that each produced a next frontier that was not empty (`CascadeSteps`), the actual outer
    loop of the next step failed, with the acquisition's error and final state. -/
theorem loadCascade_error_iff (schema : Authz.Schema) (select : Select)
    (fuel : Nat) (k : Known) (frontier : List (Table × Key)) (w w' : Void IO.RealWorld) (e : IO.Error) :
    loadCascade schema select fuel k frontier w = .error e w' ↔
      CascadeFailed.At schema select fuel k frontier w e w' := by
  constructor
  · intro h
    induction fuel generalizing k frontier w with
    | zero =>
      change EST.Out.ok k w = EST.Out.error e w' at h
      cases h
    | succ fuel ih =>
      rw [loadCascade_succ] at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨mid, wm, hs, h2⟩
      · exact ⟨0, k, frontier, w, by omega, .zero _ _ _, h1⟩
      · have trace := cascadeFrontier_success schema select frontier (k, []) w wm mid hs
        have h2' : (if mid.2.isEmpty then pure mid.1 else loadCascade schema select fuel mid.1 mid.2 : IO Known) wm
            = .error e w' := h2
        cases hn : mid.2.isEmpty with
        | true =>
          simp only [hn, ite_true] at h2'
          change EST.Out.ok mid.1 wm = EST.Out.error e w' at h2'
          cases h2'
        | false =>
          simp only [hn, Bool.false_eq_true, ite_false] at h2'
          obtain ⟨n, mid', step, wm', hlt, hst, hf⟩ := ih mid.1 mid.2 wm h2'
          exact ⟨n + 1, mid', step, wm', by omega, .succ trace hn hst, hf⟩
  · rintro ⟨n, mid, step, wm, hlt, hs, hf⟩
    induction hs generalizing fuel with
    | zero k frontier w =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [loadCascade_succ]
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hf)
    | @succ n k frontier w mid next wm out last wo ht hn _ ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [loadCascade_succ, IOTrace.bind_of_ok ht.forIn_ok]
        show (if next.isEmpty then pure mid else loadCascade schema select fuel mid next : IO Known) wm = _
        simp only [hn, Bool.false_eq_true, ↓reduceIte]
        exact ih fuel (by omega) hf

/-- The failed step of a cascade acquisition is one only: two counts of completed steps from the same record,
    frontier and state, each followed by a failure of the actual outer loop over the frontier those steps left, are
    the same count, with the same record, frontier and state before the failing loop and the same error and final
    state. -/
theorem CascadeSteps.stop_unique {schema : Authz.Schema} {select : Select}
    {n n₂ : Nat} {k mid mid₂ : Known} {frontier step step₂ : List (Table × Key)}
    {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hs : CascadeSteps schema select n k frontier w mid step wm)
    (hf : (forIn step (mid, ([] : List (Table × Key))) (cascadeFrontier schema select) : IO _) wm = .error e w')
    (hs₂ : CascadeSteps schema select n₂ k frontier w mid₂ step₂ wm₂)
    (hf₂ : (forIn step₂ (mid₂, ([] : List (Table × Key))) (cascadeFrontier schema select) : IO _) wm₂
      = .error e₂ w₂) :
    n = n₂ ∧ mid = mid₂ ∧ step = step₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ := by
  induction hs generalizing n₂ with
  | zero k frontier w =>
    cases hs₂ with
    | zero =>
      rw [hf] at hf₂
      cases hf₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ ht₂ _ _ =>
      rw [ht₂.forIn_ok] at hf
      cases hf
  | @succ n k frontier w next nextFrontier wn mid step wm ht hn _ ih =>
    cases hs₂ with
    | zero =>
      rw [ht.forIn_ok] at hf₂
      cases hf₂
    | succ ht₂ _ hs₂' =>
      have hx := ht.forIn_ok
      rw [ht₂.forIn_ok] at hx
      cases hx
      obtain ⟨rfl, h⟩ := ih hf hs₂'
      exact ⟨rfl, h⟩

/-! ## Named forms of the failures of the integrity acquisition and of `load`: the stopping stage is unique

`IntegrityFailed` says in which of its three acquisitions a failed integrity acquisition stopped, and `LoadFailed` in
which stage a failed `load` stopped. Each holds the stages completed before the failed one as traces and the failure
of the failed stage as a predicate. The definitions below give named forms of them (`….At`) that hold the normal
termination of each completed stage and the failure of the failed stage as equations of the actual functions. The
theorems state: the conclusion of `loadIntegrity_success` and `LoadTrace` are normal terminations of the actual
`loadIntegrity` and the actual `load` (the converses of `loadIntegrity_success` and `load_success`); the actual
`loadIntegrity` and the actual `load` end with an error exactly when some named stage holds; and two named stages that
both hold are the same stage, with the same error and final state. That every case of the original predicates
`IntegrityFailed` and `LoadFailed` is a named stage is at the end of this file (`….to_at`, `LoadFailed.unique`). -/

/-! ### The integrity acquisition -/

/-- The converse of `loadUnique_success`: a trace over the uniqueness filters computed from the input rows and the
    operation is a normal termination of the actual `loadUnique`. -/
theorem FilterTrace.loadUnique_ok {schema : Authz.Schema} {select : Select} {k out : Known} {op : Operation}
    {w w' : Void IO.RealWorld}
    (h : FilterTrace schema select (Authz.uniqueFilters schema k.rows op) k w out w') :
    loadUnique schema select k op w = .ok out w' :=
  h.fold

/-- The converse of `loadReferences_success`: if the operation proposes no row and the record and state are
    unchanged, or it proposes a row and a reference trace over the UIDs computed from that row holds, the actual
    `loadReferences` ends normally with that record and state. -/
theorem loadReferences_ok_of_trace {schema : Authz.Schema} {select : Select} {k out : Known} {op : Operation}
    {w w' : Void IO.RealWorld}
    (h : (op.newRow k.rows = none ∧ out = k ∧ w' = w) ∨
      (∃ t key new, op.newRow k.rows = some (t, key, new) ∧
        ReferenceTrace schema select (Authz.referencedUIDs schema t new) k w out w')) :
    loadReferences schema select k op w = .ok out w' := by
  unfold loadReferences
  rcases h with ⟨hn, rfl, rfl⟩ | ⟨t, key, new, hn, ht⟩
  · simp only [hn]
    rfl
  · simp only [hn]
    exact ht.fold

/-- The converse of `loadIntegrity_success`: a completed integrity acquisition (`IntegrityDone`) is a normal
    termination of the actual `loadIntegrity`, with its final record and state. -/
theorem IntegrityDone.loadIntegrity_ok {schema : Authz.Schema} {select : Select} {k out : Known} {op : Operation}
    {w w' : Void IO.RealWorld} (h : IntegrityDone schema select k op w out w') :
    loadIntegrity schema select k op w = .ok out w' := by
  obtain ⟨unique, wu, references, wr, hu, hr, hd⟩ := h
  unfold loadIntegrity
  rw [IOTrace.bind_of_ok hu.loadUnique_ok, IOTrace.bind_of_ok (loadReferences_ok_of_trace hr)]
  cases op with
  | delete t key => exact hd.loadCascade_ok
  | read t key | insert t key row | update t key row =>
    obtain ⟨rfl, rfl⟩ := hd
    rfl

/-- The actual integrity acquisition ends normally exactly when `IntegrityDone` holds. -/
theorem loadIntegrity_ok_iff (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (out : Known) :
    loadIntegrity schema select k op w = .ok out w' ↔ IntegrityDone schema select k op w out w' := by
  constructor
  · intro h
    obtain ⟨unique, wu, references, wr, hu, hr, hd⟩ := loadIntegrity_success schema select k op w w' out h
    refine ⟨unique, wu, references, wr, hu, hr, ?_⟩
    cases op <;> exact hd
  · exact fun h => h.loadIntegrity_ok

/-- The three acquisitions in which an integrity acquisition can stop, in the order `loadIntegrity` runs them. -/
inductive IntegrityStop where
  | unique | references | cascade
  deriving DecidableEq, Repr

/-- `IntegrityFailed` with the stage named and every stage held as an equation of the actual function. `unique`: the
    actual `loadUnique` failed. `references`: the actual `loadUnique` ended normally and the actual `loadReferences`,
    on the record and state it left, failed. `cascade`: both ended normally in consecutive states, the operation is a
    delete, and the actual `loadCascade`, from the record the reference acquisition left with the deleted row as its
    frontier, failed (`loadUnique_error_iff`, `loadReferences_error_iff` and `loadCascade_error_iff` say where inside
    the failed acquisition). -/
def IntegrityFailed.At (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : IntegrityStop → Prop
  | .unique => loadUnique schema select k op w = .error e w'
  | .references => ∃ unique wu, loadUnique schema select k op w = .ok unique wu ∧
      loadReferences schema select unique op wu = .error e w'
  | .cascade => ∃ unique wu references wr t key, loadUnique schema select k op w = .ok unique wu ∧
      loadReferences schema select unique op wu = .ok references wr ∧ op = .delete t key ∧
      loadCascade schema select (Authz.cascadeFuel schema) references [(t, key)] wr = .error e w'

/-- Each named stage gives `IntegrityFailed` (in the proof, by the case of the same name; the statement does not name
    the case). -/
theorem IntegrityFailed.of_at {schema : Authz.Schema} {select : Select} {k : Known} {op : Operation}
    {w w' : Void IO.RealWorld} {e : IO.Error} {stop : IntegrityStop}
    (h : IntegrityFailed.At schema select k op w e w' stop) : IntegrityFailed schema select k op w e w' := by
  cases stop <;> simp only [IntegrityFailed.At] at h
  · exact .unique (loadUnique_error schema select k op w w' e h)
  · obtain ⟨unique, wu, hu, hr⟩ := h
    obtain ⟨t, key, new, hn, hf⟩ := loadReferences_error schema select unique op wu w' e hr
    exact .references (loadUnique_success schema select k op w wu unique hu) hn hf
  · obtain ⟨unique, wu, references, wr, t, key, hu, hr, hop, hc⟩ := h
    exact .cascade (loadUnique_success schema select k op w wu unique hu)
      (loadReferences_success schema select unique op wu wr references hr) hop
      (loadCascade_error schema select _ references [(t, key)] wr w' e hc)

/-- If the actual integrity acquisition ends with an error, it stopped in one of the three named stages. -/
theorem loadIntegrity_error_at (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadIntegrity schema select k op w = .error e w') :
    ∃ stop, IntegrityFailed.At schema select k op w e w' stop := by
  unfold loadIntegrity at h
  change EST.bind _ _ w = .error e w' at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨unique, wu, hu, h2⟩
  · exact ⟨.unique, h1⟩
  · change EST.bind _ _ wu = .error e w' at h2
    rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with h3 | ⟨references, wr, hr, h4⟩
    · exact ⟨.references, unique, wu, hu, h3⟩
    · cases op with
      | delete t key => exact ⟨.cascade, unique, wu, references, wr, t, key, hu, hr, rfl, h4⟩
      | read t key | insert t key row | update t key row =>
        change EST.Out.ok references wr = EST.Out.error e w' at h4
        cases h4

/-- The stage in which an integrity acquisition stopped is one only: for the same schema, boundary, record, operation
    and starting state, two named stages that both hold are the same stage, with the same error and final state. -/
theorem IntegrityFailed.At.unique {schema : Authz.Schema} {select : Select} {k : Known} {op : Operation}
    {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} {stop stop₂ : IntegrityStop}
    (h : IntegrityFailed.At schema select k op w e w' stop)
    (h₂ : IntegrityFailed.At schema select k op w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop <;> cases stop₂ <;> simp only [IntegrityFailed.At] at h h₂ <;> grind

/-- The converse of `loadIntegrity_error_at`: if a named stage holds, the actual integrity acquisition ends with that
    error in that state. -/
theorem IntegrityFailed.At.error {schema : Authz.Schema} {select : Select} {k : Known} {op : Operation}
    {w w' : Void IO.RealWorld} {e : IO.Error} {stop : IntegrityStop}
    (h : IntegrityFailed.At schema select k op w e w' stop) :
    loadIntegrity schema select k op w = .error e w' := by
  unfold loadIntegrity
  cases stop <;> simp only [IntegrityFailed.At] at h
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl h)
  · obtain ⟨unique, wu, hu, hr⟩ := h
    rw [IOTrace.bind_of_ok hu]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hr)
  · obtain ⟨unique, wu, references, wr, t, key, hu, hr, rfl, hc⟩ := h
    rw [IOTrace.bind_of_ok hu, IOTrace.bind_of_ok hr]
    exact hc

/-- The actual integrity acquisition ends with an error exactly when some one of the three named stages holds. -/
theorem loadIntegrity_error_iff (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (e : IO.Error) :
    loadIntegrity schema select k op w = .error e w' ↔ ∃ stop, IntegrityFailed.At schema select k op w e w' stop :=
  ⟨loadIntegrity_error_at schema select k op w w' e, fun ⟨_, h⟩ => h.error⟩

/-- If the actual integrity acquisition ends with an error, the named stage in which it stopped is one only. -/
theorem loadIntegrity_error_unique (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : loadIntegrity schema select k op w = .error e w') :
    ∃ stop, IntegrityFailed.At schema select k op w e w' stop ∧
      ∀ stop₂ e₂ w₂, IntegrityFailed.At schema select k op w e₂ w₂ stop₂ → stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hat⟩ := loadIntegrity_error_at schema select k op w w' e h
  exact ⟨stop, hat, fun stop₂ e₂ w₂ h₂ => h₂.unique hat⟩

/-! ### The whole `load` -/

/-- The actual `load` for an action with no declared effect returns the empty record in the starting state. -/
theorem load_noEffect (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) (w : Void IO.RealWorld)
    (he : schema.effectOf action = none) :
    load schema policies select principal generated action key values query w = .ok Known.empty w := by
  unfold load
  simp only [he]
  rfl

/-- The actual `load` for an action whose declared effect is a list, written as its three stages: the fetch of the
    target table with the query filters from the empty record, the lookup of the principal, and the list closure for
    the candidate keys computed from the record those two left. -/
theorem load_list (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) {effect : Nyxis.Db.Effect}
    (he : schema.effectOf action = some effect) (hk : effect.kind = .list) :
    load schema policies select principal generated action key values query = (do
      let fetched ← loadTable schema select Known.empty effect.table query.filters
      let base ← lookup schema select fetched principal.uid
      closeList schema select principal generated action effect.table
        ((Authz.matchingRows base.rows effect.table query.filters).map (·.1))
        ((Nyxis.Materials.levelOf policies schema.types).getD 0)
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) base : IO Known) := by
  unfold load
  simp only [he, hk]

/-- The actual `load` for an action whose declared effect is not a list, written as its five stages: the lookup of
    the principal from the empty record, the lookup of the operation's target, the integrity acquisition, the
    operation closure, and the fold of delete closures over the deletion plan computed from the record the operation
    closure left. -/
theorem load_operation (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) {effect : Nyxis.Db.Effect}
    (he : schema.effectOf action = some effect) (hk : effect.kind ≠ .list) :
    load schema policies select principal generated action key values query = (do
      let base ← lookup schema select Known.empty principal.uid
      let target ← lookup schema select base (Operation.ofEffect effect key values).target
      let integrity ← loadIntegrity schema select target (Operation.ofEffect effect key values)
      let closed ← closeOp schema select principal generated action (Operation.ofEffect effect key values)
        ((Nyxis.Materials.levelOf policies schema.types).getD 0)
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity
      (Authz.deletePlan schema closed.rows (Operation.ofEffect effect key values)).foldlM (fun k entry =>
        closeOp schema select principal generated entry.1 (.delete entry.2.1 entry.2.2)
          ((Nyxis.Materials.levelOf policies schema.types).getD 0)
          (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) k) closed : IO Known) := by
  unfold load
  simp only [he]

/-- A filter trace over one table/filter pair is a normal termination of the actual `loadTable` for that pair. -/
theorem FilterTrace.loadTable_ok {schema : Authz.Schema} {select : Select} {table : Table} {filters : List Filter}
    {k out : Known} {w w' : Void IO.RealWorld}
    (h : FilterTrace schema select [(table, filters)] k w out w') :
    loadTable schema select k table filters w = .ok out w' := by
  have hf := h.fold
  simp only [List.foldlM_cons, List.foldlM_nil] at hf
  obtain ⟨mid, wm, hm, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hf
  change EST.Out.ok mid wm = EST.Out.ok out w' at hp
  cases hp
  exact hm

/-- The converse of `load_success`: a load trace is a normal termination of the actual `load`, with the trace's final
    record and state. -/
theorem LoadTrace.load_ok {schema : Authz.Schema} {policies : Policies} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID}
    {key : Key} {values : Row} {query : ListQuery} {w w' : Void IO.RealWorld} {out : Known}
    (h : LoadTrace schema policies select principal generated action key values query w out w') :
    load schema policies select principal generated action key values query w = .ok out w' := by
  cases h with
  | noEffect he => exact load_noEffect schema policies select principal generated action key values query w he
  | list he hk hf hb hc =>
    rw [load_list schema policies select principal generated action key values query he hk,
      IOTrace.bind_of_ok hf.loadTable_ok, IOTrace.bind_of_ok hb.lookup_ok]
    exact hc.closeList_ok
  | @operation _ _ effect base wb target wt unique wu references wr integrity wi closed wc he hk hb ht hu hr hd hc hp =>
    have hi : IntegrityDone schema select target (Operation.ofEffect effect key values) wt integrity wi :=
      ⟨unique, wu, references, wr, hu, hr, hd⟩
    rw [load_operation schema policies select principal generated action key values query he hk,
      IOTrace.bind_of_ok hb.lookup_ok, IOTrace.bind_of_ok ht.lookup_ok, IOTrace.bind_of_ok hi.loadIntegrity_ok,
      IOTrace.bind_of_ok hc.closeOp_ok]
    exact hp.fold

/-- The actual `load` ends normally exactly when a load trace holds. -/
theorem load_ok_iff (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) (w w' : Void IO.RealWorld) (out : Known) :
    load schema policies select principal generated action key values query w = .ok out w' ↔
      LoadTrace schema policies select principal generated action key values query w out w' :=
  ⟨load_success schema policies select principal generated action key values query w w' out, fun h => h.load_ok⟩

/-- The eight stages in which a `load` can stop: three for a list effect and five for any other effect, each in the
    order `load` runs them. -/
inductive LoadStop where
  | listFetch | listPrincipal | listClosure | principal | target | integrity | closure | deletePlan
  deriving DecidableEq, Repr

/-- `LoadFailed` with the stage named and every stage held as an equation of the actual function: each branch names
    the declared effect and whether it is a list, the normal termination of each stage before the failed one, in
    consecutive records and states starting from the empty record, and the failure of the failed stage on the record
    and state the stages before it left (`loadTable_error_iff`, `lookup_error_iff`, `closeList_error_iff`,
    `loadIntegrity_error_iff`, `closeOp_error_iff` and `deletePlanFold_error_iff` say where inside the failed
    stage). -/
def LoadFailed.At (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : LoadStop → Prop
  | .listFetch => ∃ effect, schema.effectOf action = some effect ∧ effect.kind = .list ∧
      loadTable schema select Known.empty effect.table query.filters w = .error e w'
  | .listPrincipal => ∃ effect fetched wf, schema.effectOf action = some effect ∧ effect.kind = .list ∧
      loadTable schema select Known.empty effect.table query.filters w = .ok fetched wf ∧
      lookup schema select fetched principal.uid wf = .error e w'
  | .listClosure => ∃ effect fetched wf base wb, schema.effectOf action = some effect ∧ effect.kind = .list ∧
      loadTable schema select Known.empty effect.table query.filters w = .ok fetched wf ∧
      lookup schema select fetched principal.uid wf = .ok base wb ∧
      closeList schema select principal generated action effect.table
        ((Authz.matchingRows base.rows effect.table query.filters).map (·.1))
        ((Nyxis.Materials.levelOf policies schema.types).getD 0)
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) base wb = .error e w'
  | .principal => ∃ effect, schema.effectOf action = some effect ∧ effect.kind ≠ .list ∧
      lookup schema select Known.empty principal.uid w = .error e w'
  | .target => ∃ effect base wb, schema.effectOf action = some effect ∧ effect.kind ≠ .list ∧
      lookup schema select Known.empty principal.uid w = .ok base wb ∧
      lookup schema select base (Operation.ofEffect effect key values).target wb = .error e w'
  | .integrity => ∃ effect base wb target wt, schema.effectOf action = some effect ∧ effect.kind ≠ .list ∧
      lookup schema select Known.empty principal.uid w = .ok base wb ∧
      lookup schema select base (Operation.ofEffect effect key values).target wb = .ok target wt ∧
      loadIntegrity schema select target (Operation.ofEffect effect key values) wt = .error e w'
  | .closure => ∃ effect base wb target wt integrity wi,
      schema.effectOf action = some effect ∧ effect.kind ≠ .list ∧
      lookup schema select Known.empty principal.uid w = .ok base wb ∧
      lookup schema select base (Operation.ofEffect effect key values).target wb = .ok target wt ∧
      loadIntegrity schema select target (Operation.ofEffect effect key values) wt = .ok integrity wi ∧
      closeOp schema select principal generated action (Operation.ofEffect effect key values)
        ((Nyxis.Materials.levelOf policies schema.types).getD 0)
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity wi = .error e w'
  | .deletePlan => ∃ effect base wb target wt integrity wi closed wc,
      schema.effectOf action = some effect ∧ effect.kind ≠ .list ∧
      lookup schema select Known.empty principal.uid w = .ok base wb ∧
      lookup schema select base (Operation.ofEffect effect key values).target wb = .ok target wt ∧
      loadIntegrity schema select target (Operation.ofEffect effect key values) wt = .ok integrity wi ∧
      closeOp schema select principal generated action (Operation.ofEffect effect key values)
        ((Nyxis.Materials.levelOf policies schema.types).getD 0)
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity wi = .ok closed wc ∧
      ((Authz.deletePlan schema closed.rows (Operation.ofEffect effect key values)).foldlM (fun k entry =>
        closeOp schema select principal generated entry.1 (.delete entry.2.1 entry.2.2)
          ((Nyxis.Materials.levelOf policies schema.types).getD 0)
          (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) k) closed : IO Known) wc = .error e w'

/-- Each named stage gives `LoadFailed` (in the proof, by the case of the same name; the statement does not name the
    case). -/
theorem LoadFailed.of_at {schema : Authz.Schema} {policies : Policies} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID}
    {key : Key} {values : Row} {query : ListQuery} {w w' : Void IO.RealWorld} {e : IO.Error} {stop : LoadStop}
    (h : LoadFailed.At schema policies select principal generated action key values query w e w' stop) :
    LoadFailed schema policies select principal generated action key values query w e w' := by
  have single : ∀ {table filters fetched wf},
      loadTable schema select Known.empty table filters w = .ok fetched wf →
      FilterTrace schema select [(table, filters)] Known.empty w fetched wf := by
    intro table filters fetched wf hf
    rcases loadTable_success schema select Known.empty table filters w wf fetched hf with
      ⟨hc, rfl, rfl⟩ | ⟨hc, command, reader, ws, result, rows, hg, hs, hx, hr, rfl⟩
    · exact .cached hc (.nil _ _)
    · exact .fetched hc hg hs hx hr (.nil _ _)
  cases stop <;> simp only [LoadFailed.At] at h
  · obtain ⟨effect, he, hk, hf⟩ := h
    exact .listFetch he hk (loadTable_error schema select Known.empty effect.table query.filters w w' e hf)
  · obtain ⟨effect, fetched, wf, he, hk, hf, hl⟩ := h
    exact .listPrincipal he hk (single hf) (lookup_error schema select fetched principal.uid wf w' e hl)
  · obtain ⟨effect, fetched, wf, base, wb, he, hk, hf, hl, hc⟩ := h
    exact .listClosure he hk (single hf) (lookup_step schema select fetched principal.uid wf wb base hl)
      (closeList_error schema select principal generated action effect.table _ _ _ base wb w' e hc)
  · obtain ⟨effect, he, hk, hl⟩ := h
    exact .principal he hk (lookup_error schema select Known.empty principal.uid w w' e hl)
  · obtain ⟨effect, base, wb, he, hk, hb, hl⟩ := h
    exact .target he hk (lookup_step schema select Known.empty principal.uid w wb base hb)
      (lookup_error schema select base _ wb w' e hl)
  · obtain ⟨effect, base, wb, target, wt, he, hk, hb, ht, hi⟩ := h
    exact .integrity he hk (lookup_step schema select Known.empty principal.uid w wb base hb)
      (lookup_step schema select base _ wb wt target ht)
      (loadIntegrity_error schema select target _ wt w' e hi)
  · obtain ⟨effect, base, wb, target, wt, integrity, wi, he, hk, hb, ht, hi, hc⟩ := h
    exact .closure he hk (lookup_step schema select Known.empty principal.uid w wb base hb)
      (lookup_step schema select base _ wb wt target ht)
      ((loadIntegrity_ok_iff schema select target _ wt wi integrity).mp hi)
      (closeOp_error schema select principal generated action _ _ _ integrity wi w' e hc)
  · obtain ⟨effect, base, wb, target, wt, integrity, wi, closed, wc, he, hk, hb, ht, hi, hc, hp⟩ := h
    exact .deletePlan he hk (lookup_step schema select Known.empty principal.uid w wb base hb)
      (lookup_step schema select base _ wb wt target ht)
      ((loadIntegrity_ok_iff schema select target _ wt wi integrity).mp hi)
      (closeOp_success schema select principal generated action _ _ _ integrity wi wc closed hc)
      (deletePlanFold_error schema select principal generated _ _ closed wc w' e hp)

/-- If the actual `load` ends with an error, it stopped in one of the eight named stages. -/
theorem load_error_at (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : load schema policies select principal generated action key values query w = .error e w') :
    ∃ stop, LoadFailed.At schema policies select principal generated action key values query w e w' stop := by
  cases he : schema.effectOf action with
  | none =>
    rw [load_noEffect schema policies select principal generated action key values query w he] at h
    cases h
  | some effect =>
    by_cases hk : effect.kind = .list
    · rw [load_list schema policies select principal generated action key values query he hk] at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨fetched, wf, hf, h2⟩
      · exact ⟨.listFetch, effect, he, hk, h1⟩
      · rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with h3 | ⟨base, wb, hb, h4⟩
        · exact ⟨.listPrincipal, effect, fetched, wf, he, hk, hf, h3⟩
        · exact ⟨.listClosure, effect, fetched, wf, base, wb, he, hk, hf, hb, h4⟩
    · rw [load_operation schema policies select principal generated action key values query he hk] at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨base, wb, hb, h2⟩
      · exact ⟨.principal, effect, he, hk, h1⟩
      · rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with h3 | ⟨target, wt, ht, h4⟩
        · exact ⟨.target, effect, base, wb, he, hk, hb, h3⟩
        · rcases (IOTrace.bind_error _ _ _ _ _).mp h4 with h5 | ⟨integrity, wi, hi, h6⟩
          · exact ⟨.integrity, effect, base, wb, target, wt, he, hk, hb, ht, h5⟩
          · rcases (IOTrace.bind_error _ _ _ _ _).mp h6 with h7 | ⟨closed, wc, hc, h8⟩
            · exact ⟨.closure, effect, base, wb, target, wt, integrity, wi, he, hk, hb, ht, hi, h7⟩
            · exact ⟨.deletePlan, effect, base, wb, target, wt, integrity, wi, closed, wc, he, hk, hb, ht, hi, hc,
                h8⟩

/-- The converse of `load_error_at`: if a named stage holds, the actual `load` ends with that error in that state. -/
theorem LoadFailed.At.error {schema : Authz.Schema} {policies : Policies} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID}
    {key : Key} {values : Row} {query : ListQuery} {w w' : Void IO.RealWorld} {e : IO.Error} {stop : LoadStop}
    (h : LoadFailed.At schema policies select principal generated action key values query w e w' stop) :
    load schema policies select principal generated action key values query w = .error e w' := by
  cases stop <;> simp only [LoadFailed.At] at h
  · obtain ⟨effect, he, hk, hf⟩ := h
    rw [load_list schema policies select principal generated action key values query he hk]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hf)
  · obtain ⟨effect, fetched, wf, he, hk, hf, hl⟩ := h
    rw [load_list schema policies select principal generated action key values query he hk, IOTrace.bind_of_ok hf]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hl)
  · obtain ⟨effect, fetched, wf, base, wb, he, hk, hf, hl, hc⟩ := h
    rw [load_list schema policies select principal generated action key values query he hk, IOTrace.bind_of_ok hf,
      IOTrace.bind_of_ok hl]
    exact hc
  · obtain ⟨effect, he, hk, hl⟩ := h
    rw [load_operation schema policies select principal generated action key values query he hk]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hl)
  · obtain ⟨effect, base, wb, he, hk, hb, hl⟩ := h
    rw [load_operation schema policies select principal generated action key values query he hk,
      IOTrace.bind_of_ok hb]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hl)
  · obtain ⟨effect, base, wb, target, wt, he, hk, hb, ht, hi⟩ := h
    rw [load_operation schema policies select principal generated action key values query he hk,
      IOTrace.bind_of_ok hb, IOTrace.bind_of_ok ht]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hi)
  · obtain ⟨effect, base, wb, target, wt, integrity, wi, he, hk, hb, ht, hi, hc⟩ := h
    rw [load_operation schema policies select principal generated action key values query he hk,
      IOTrace.bind_of_ok hb, IOTrace.bind_of_ok ht, IOTrace.bind_of_ok hi]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hc)
  · obtain ⟨effect, base, wb, target, wt, integrity, wi, closed, wc, he, hk, hb, ht, hi, hc, hp⟩ := h
    rw [load_operation schema policies select principal generated action key values query he hk,
      IOTrace.bind_of_ok hb, IOTrace.bind_of_ok ht, IOTrace.bind_of_ok hi, IOTrace.bind_of_ok hc]
    exact hp

/-- The stage in which a `load` stopped is one only: for the same schema, policies, boundary, principal, generated
    values, action, key, values, query and starting state, two named stages that both hold are the same stage, with
    the same error and final state. -/
theorem LoadFailed.At.unique {schema : Authz.Schema} {policies : Policies} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID}
    {key : Key} {values : Row} {query : ListQuery} {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    {stop stop₂ : LoadStop}
    (h : LoadFailed.At schema policies select principal generated action key values query w e w' stop)
    (h₂ : LoadFailed.At schema policies select principal generated action key values query w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop <;> cases stop₂ <;> simp only [LoadFailed.At] at h h₂ <;> grind

/-- The actual `load` ends with an error exactly when some one of the eight named stages holds. -/
theorem load_error_iff (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) (w w' : Void IO.RealWorld) (e : IO.Error) :
    load schema policies select principal generated action key values query w = .error e w' ↔
      ∃ stop, LoadFailed.At schema policies select principal generated action key values query w e w' stop :=
  ⟨load_error_at schema policies select principal generated action key values query w w' e, fun ⟨_, h⟩ => h.error⟩

/-- If the actual `load` ends with an error, the named stage in which it stopped is one only. -/
theorem load_error_unique (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : load schema policies select principal generated action key values query w = .error e w') :
    ∃ stop, LoadFailed.At schema policies select principal generated action key values query w e w' stop ∧
      ∀ stop₂ e₂ w₂,
        LoadFailed.At schema policies select principal generated action key values query w e₂ w₂ stop₂ →
          stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hat⟩ := load_error_at schema policies select principal generated action key values query w w' e h
  exact ⟨stop, hat, fun stop₂ e₂ w₂ h₂ => h₂.unique hat⟩

/-! ## From the original predicates back to the actual functions

The original predicates (`LoadTableFailed`, `MembershipsFailed`, `PointReadFailed`, `LookupFailed`, `LookupsFailed`,
`FiltersFailed`, `ReferencesFailed`, `ClosureFailed`, `DeletePlanFailed`, `CascadeReferencesFailed`,
`CascadeFrontierFailed`, `CascadeFailed`, `IntegrityFailed`, `LoadFailed`) hold the failure of the level below as
another such predicate. The theorems below lead from each of them to its named form (`….to_at`), which holds the
failure of the actual function of the level below, by induction over the levels: at the bottom a failed extraction
described by `PostgresResult.ExtractFailed` is the failure of the actual `PostgresResult.extract`, because the fetch
that reached it had generated a SELECT of the same table (`PostgresResult.ExtractFailed.extract_fails`; without that
fact `ExtractFailed` need not agree with the outcome of the actual function,
`PostgresResult.ExtractFailed.not_determined`). So each original predicate other than `PointReadFailed` (which names
a part of `lookup` that is not a function of its own) holds exactly when the actual function, fold or loop it
describes fails with that error in that state: stated as theorems for `loadTable`, `lookup`, `loadIntegrity` and
`load` (`….error`, `…_error_iff_failed`), and for the others by `.to_at`, `.of_at` and the `_error_iff` of the named
form. The place is the one the uniqueness theorems of the named forms give. -/

/-- A case of `LoadTableFailed` gives a named place (the proof maps each case to the place of the same name; the
    statement does not say which). -/
theorem LoadTableFailed.to_at {schema : Authz.Schema} {select : Select} {k : Known} {table : Table}
    {filters : List Filter} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : LoadTableFailed schema select k table filters w e w') :
    ∃ stop, LoadTableFailed.At schema select k table filters w e w' stop := by
  cases h with
  | generate err hc hg he hw => exact ⟨.generate, hc, err, hg, he, hw⟩
  | select command hc hg hs => exact ⟨.select, hc, command, hg, hs⟩
  | extract command reader wm hc hg hs hf =>
    obtain ⟨c', hc'⟩ := PostgresSql.selectTable_ok_of_selectFiltered schema table filters command hg
    exact ⟨.extract, hc, command, reader, wm, hg, hs, hf.extract_fails hc'⟩
  | decode command reader wm result err hc hg hs hx hr he =>
    exact ⟨.decode, hc, command, reader, wm, result, err, hg, hs, hx, hr, he⟩

/-- `LoadTableFailed` leads back to the actual function: the actual table fetch ends with that error in that state. -/
theorem LoadTableFailed.error {schema : Authz.Schema} {select : Select} {k : Known} {table : Table}
    {filters : List Filter} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : LoadTableFailed schema select k table filters w e w') :
    loadTable schema select k table filters w = .error e w' := by
  obtain ⟨_, hat⟩ := h.to_at
  exact hat.error

/-- The actual table fetch ends with an error exactly when `LoadTableFailed` holds. -/
theorem loadTable_error_iff_failed (schema : Authz.Schema) (select : Select) (k : Known)
    (table : Table) (filters : List Filter) (w w' : Void IO.RealWorld) (e : IO.Error) :
    loadTable schema select k table filters w = .error e w' ↔
      LoadTableFailed schema select k table filters w e w' :=
  ⟨loadTable_error schema select k table filters w w' e, fun h => h.error⟩

/-- `MembershipsFailed` gives its named form. -/
theorem MembershipsFailed.to_at {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {ms : List Nyxis.Materials.Membership} {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : MembershipsFailed schema select uid ms k w e w') : MembershipsFailed.At schema select uid ms k w e w' := by
  obtain ⟨before, m, after, mid, wm, hs, ht, hf⟩ := h
  exact ⟨before, m, after, mid, wm, hs, ht, hf.error⟩

/-- A case of `PointReadFailed` gives a named place (the proof maps each case to the place of the same name; the
    statement does not say which). -/
theorem PointReadFailed.to_at {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : PointReadFailed schema select uid w e w') : ∃ stop, PointReadFailed.At schema select uid w e w' stop := by
  cases h with
  | generate err hg he hw => exact ⟨.generate, err, hg, he, hw⟩
  | select command hg hs => exact ⟨.select, command, hg, hs⟩
  | extract command reader wm hg hs hf =>
    obtain ⟨c', hc'⟩ := PostgresSql.selectTable_ok_of_read schema uid.ty uid.eid command hg
    exact ⟨.extract, command, reader, wm, hg, hs, hf.extract_fails hc'⟩
  | decode command reader wm result err hg hs hx hr he =>
    exact ⟨.decode, command, reader, wm, result, err, hg, hs, hx, hr, he⟩
  | shape command reader wm result rows hg hs hx hr hne hall he =>
    exact ⟨.shape, command, reader, wm, result, rows, hg, hs, hx, hr, hne, hall, he⟩

/-- `LookupFailed` gives one of its two named places. -/
theorem LookupFailed.to_at {schema : Authz.Schema} {select : Select} {k : Known} {uid : EntityUID}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : LookupFailed schema select k uid w e w') : ∃ stop, LookupFailed.At schema select k uid w e w' stop := by
  obtain ⟨hk, ht, h⟩ := h
  rcases h with ⟨hd, hp⟩ | ⟨mid, wm, hm, hrest⟩
  · exact ⟨.read, hk, ht, hd, hp.to_at⟩
  · exact ⟨.memberships, hk, ht, mid, wm,
      (loadMemberships_error_iff schema select mid uid wm w' e).mpr hm.to_at, hrest⟩

/-- `LookupFailed` leads back to the actual function: the actual point lookup ends with that error in that state. -/
theorem LookupFailed.error {schema : Authz.Schema} {select : Select} {k : Known} {uid : EntityUID}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : LookupFailed schema select k uid w e w') : lookup schema select k uid w = .error e w' := by
  obtain ⟨_, hat⟩ := h.to_at
  exact hat.error

/-- The actual point lookup ends with an error exactly when `LookupFailed` holds. -/
theorem lookup_error_iff_failed (schema : Authz.Schema) (select : Select) (k : Known)
    (uid : EntityUID) (w w' : Void IO.RealWorld) (e : IO.Error) :
    lookup schema select k uid w = .error e w' ↔ LookupFailed schema select k uid w e w' :=
  ⟨fun h => by
      obtain ⟨_, hat⟩ := (lookup_error_iff schema select k uid w w' e).mp h
      exact LookupFailed.of_at hat,
    fun h => h.error⟩

/-- `LookupsFailed` gives its named form. -/
theorem LookupsFailed.to_at {schema : Authz.Schema} {select : Select} {uids : List EntityUID} {k : Known}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : LookupsFailed schema select uids k w e w') : LookupsFailed.At schema select uids k w e w' := by
  obtain ⟨before, uid, after, mid, wm, hs, ht, hf⟩ := h
  exact ⟨before, uid, after, mid, wm, hs, ht, hf.error⟩

/-- `FiltersFailed` gives its named form. -/
theorem FiltersFailed.to_at {schema : Authz.Schema} {select : Select} {tfs : List (Table × List Filter)}
    {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : FiltersFailed schema select tfs k w e w') : FiltersFailed.At schema select tfs k w e w' := by
  obtain ⟨before, tf, after, mid, wm, hs, ht, hf⟩ := h
  exact ⟨before, tf, after, mid, wm, hs, ht, hf.error⟩

/-- `ReferencesFailed` gives its named form. -/
theorem ReferencesFailed.to_at {schema : Authz.Schema} {select : Select} {uids : List (Option EntityUID)}
    {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ReferencesFailed schema select uids k w e w') : ReferencesFailed.At schema select uids k w e w' := by
  obtain ⟨before, uid, after, mid, wm, hs, ht, hf⟩ := h
  exact ⟨before, uid, after, mid, wm, hs, ht, hf.error⟩

/-- `ClosureFailed` gives its named form, by induction on the rounds: the round at which it stopped is the count of
    the `later` steps before the `here` step, and the failed fold of that round is the failure of the actual fold of
    point lookups. -/
theorem ClosureFailed.to_at {schema : Authz.Schema} {select : Select} {pending : Known → List EntityUID}
    {fuel : Nat} {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ClosureFailed schema select pending fuel k w e w') :
    ClosureFailed.At schema select pending fuel k w e w' := by
  induction h with
  | here hp hf =>
    refine ⟨0, _, _, Nat.succ_pos _, .zero _ _, ?_, ?_⟩
    · rw [hp]; simp
    · rw [hp]; exact (lookupFold_error_iff _ _ _ _ _ _ _).mpr hf.to_at
  | later hp ht _ ih =>
    obtain ⟨n, mid, wm, hn, hr, hne, hfail⟩ := ih
    exact ⟨n + 1, mid, wm, Nat.succ_lt_succ hn, .succ hp ht hr, hne, hfail⟩

/-- `DeletePlanFailed` gives its named form. -/
theorem DeletePlanFailed.to_at {schema : Authz.Schema} {select : Select}
    {principal : Principal} {generated : Generated} {level : Nat}
    {entries : List (EntityUID × Table × Key)} {k : Known} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : DeletePlanFailed schema select principal generated level entries k w e w') :
    DeletePlanFailed.At schema select principal generated level entries k w e w' := by
  obtain ⟨before, entry, after, mid, wm, hs, ht, hf⟩ := h
  exact ⟨before, entry, after, mid, wm, hs, ht, (closeOp_error_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr hf.to_at⟩

/-- `CascadeReferencesFailed` gives its named form. -/
theorem CascadeReferencesFailed.to_at {schema : Authz.Schema} {select : Select} {uid : EntityUID}
    {rs : List Reference} {s : Known × List (Table × Key)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : CascadeReferencesFailed schema select uid rs s w e w') :
    CascadeReferencesFailed.At schema select uid rs s w e w' := by
  obtain ⟨before, r, after, mid, wm, hs, ht, hf⟩ := h
  exact ⟨before, r, after, mid, wm, hs, ht, hf.error⟩

/-- `CascadeFrontierFailed` gives its named form. -/
theorem CascadeFrontierFailed.to_at {schema : Authz.Schema} {select : Select}
    {entries : List (Table × Key)} {s : Known × List (Table × Key)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : CascadeFrontierFailed schema select entries s w e w') :
    CascadeFrontierFailed.At schema select entries s w e w' := by
  obtain ⟨before, entry, after, mid, wm, hs, ht, hf⟩ := h
  exact ⟨before, entry, after, mid, wm, hs, ht, (cascadeReferences_error_iff _ _ _ _ _ _ _ _).mpr hf.to_at⟩

/-- `CascadeFailed` gives its named form, by induction on the steps: the step at which it stopped is the count of the
    `later` steps before the `here` step, and the failed outer loop of that step is the failure of the actual loop. -/
theorem CascadeFailed.to_at {schema : Authz.Schema} {select : Select}
    {fuel : Nat} {k : Known} {frontier : List (Table × Key)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : CascadeFailed schema select fuel k frontier w e w') :
    CascadeFailed.At schema select fuel k frontier w e w' := by
  induction h with
  | here hf =>
    exact ⟨0, _, _, _, Nat.succ_pos _, .zero _ _ _, (cascadeFrontier_error_iff _ _ _ _ _ _ _).mpr hf.to_at⟩
  | later ht hne _ ih =>
    obtain ⟨n, mid, step, wm, hn, hsteps, hfail⟩ := ih
    exact ⟨n + 1, mid, step, wm, Nat.succ_lt_succ hn, .succ ht hne hsteps, hfail⟩

/-- A case of `IntegrityFailed` gives a named place (the proof maps each case to the place of the same name; the
    statement does not say which): the traces of the acquisitions before the failed
    one are the normal termination of the actual functions, and the failure of the failed one is the failure of the
    actual function. -/
theorem IntegrityFailed.to_at {schema : Authz.Schema} {select : Select} {k : Known} {op : Operation}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : IntegrityFailed schema select k op w e w') :
    ∃ stop, IntegrityFailed.At schema select k op w e w' stop := by
  cases h with
  | unique hf => exact ⟨.unique, (loadUnique_error_iff _ _ _ _ _ _ _).mpr hf.to_at⟩
  | references ht hn hf =>
    exact ⟨.references, _, _, ht.loadUnique_ok, (loadReferences_error_iff _ _ _ _ _ _ _).mpr ⟨_, _, _, hn, hf.to_at⟩⟩
  | cascade ht hr hop hf =>
    exact ⟨.cascade, _, _, _, _, _, _, ht.loadUnique_ok, loadReferences_ok_of_trace hr, hop,
      (loadCascade_error_iff _ _ _ _ _ _ _ _).mpr hf.to_at⟩

/-- `IntegrityFailed` leads back to the actual function: the actual integrity acquisition ends with that error in
    that state. -/
theorem IntegrityFailed.error {schema : Authz.Schema} {select : Select} {k : Known} {op : Operation}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : IntegrityFailed schema select k op w e w') : loadIntegrity schema select k op w = .error e w' := by
  obtain ⟨_, hat⟩ := h.to_at
  exact hat.error

/-- The actual integrity acquisition ends with an error exactly when `IntegrityFailed` holds. -/
theorem loadIntegrity_error_iff_failed (schema : Authz.Schema) (select : Select) (k : Known)
    (op : Operation) (w w' : Void IO.RealWorld) (e : IO.Error) :
    loadIntegrity schema select k op w = .error e w' ↔ IntegrityFailed schema select k op w e w' :=
  ⟨loadIntegrity_error schema select k op w w' e, fun h => h.error⟩

/-- A case of `LoadFailed` gives a named place (the proof maps each case to the place of the same name; the statement
    does not say which): the traces of the stages before the failed one are
    the normal termination of the actual functions, and the failure of the failed stage is the failure of the actual
    function, fold or loop. -/
theorem LoadFailed.to_at {schema : Authz.Schema} {policies : Policies} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID}
    {key : Key} {values : Row} {query : ListQuery} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : LoadFailed schema policies select principal generated action key values query w e w') :
    ∃ stop, LoadFailed.At schema policies select principal generated action key values query w e w' stop := by
  cases h with
  | listFetch he hk hf => exact ⟨.listFetch, _, he, hk, hf.error⟩
  | listPrincipal he hk ht hf => exact ⟨.listPrincipal, _, _, _, he, hk, ht.loadTable_ok, hf.error⟩
  | listClosure he hk ht hl hc =>
    exact ⟨.listClosure, _, _, _, _, _, he, hk, ht.loadTable_ok, hl.lookup_ok,
      (closeList_error_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hc.to_at⟩
  | principal he hk hf => exact ⟨.principal, _, he, hk, hf.error⟩
  | target he hk hl hf => exact ⟨.target, _, _, _, he, hk, hl.lookup_ok, hf.error⟩
  | integrity he hk hl ht hf => exact ⟨.integrity, _, _, _, _, _, he, hk, hl.lookup_ok, ht.lookup_ok, hf.error⟩
  | closure he hk hl ht hi hc =>
    exact ⟨.closure, _, _, _, _, _, _, _, he, hk, hl.lookup_ok, ht.lookup_ok,
      (loadIntegrity_ok_iff _ _ _ _ _ _ _).mpr hi, (closeOp_error_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr hc.to_at⟩
  | deletePlan he hk hl ht hi hc hd =>
    exact ⟨.deletePlan, _, _, _, _, _, _, _, _, _, he, hk, hl.lookup_ok, ht.lookup_ok,
      (loadIntegrity_ok_iff _ _ _ _ _ _ _).mpr hi, hc.closeOp_ok,
      (deletePlanFold_error_iff _ _ _ _ _ _ _ _ _ _).mpr hd.to_at⟩

/-- `LoadFailed` leads back to the actual function: the actual `load` ends with that error in that state. -/
theorem LoadFailed.error {schema : Authz.Schema} {policies : Policies} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID}
    {key : Key} {values : Row} {query : ListQuery} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : LoadFailed schema policies select principal generated action key values query w e w') :
    load schema policies select principal generated action key values query w = .error e w' := by
  obtain ⟨_, hat⟩ := h.to_at
  exact hat.error

/-- The actual `load` ends with an error exactly when `LoadFailed` holds. -/
theorem load_error_iff_failed (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) (w w' : Void IO.RealWorld) (e : IO.Error) :
    load schema policies select principal generated action key values query w = .error e w' ↔
      LoadFailed schema policies select principal generated action key values query w e w' :=
  ⟨load_error schema policies select principal generated action key values query w w' e, fun h => h.error⟩

/-- The original predicate itself determines the outcome and the stage: two cases of `LoadFailed` for the same call
    have the same error and final state, and the named places they give are the same place. -/
theorem LoadFailed.unique {schema : Authz.Schema} {policies : Policies} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID}
    {key : Key} {values : Row} {query : ListQuery} {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (h : LoadFailed schema policies select principal generated action key values query w e w')
    (h₂ : LoadFailed schema policies select principal generated action key values query w e₂ w₂) :
    e = e₂ ∧ w' = w₂ ∧ ∀ stop stop₂,
      LoadFailed.At schema policies select principal generated action key values query w e w' stop →
      LoadFailed.At schema policies select principal generated action key values query w e₂ w₂ stop₂ →
      stop = stop₂ := by
  have h1 := h.error
  have h2 := h₂.error
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl, fun stop stop₂ hat hat₂ => (hat.unique hat₂).1⟩

/-! ## The SELECTs one run of `load` depends on

`load_agree` is an equality of IO actions over two boundaries that agree on every acquisition command, from every
IO state. The statements below are about one run and give a finite list for it: commands, each paired with an IO
state, each an acquisition command (`Acquires`), such that the run is the same over every boundary that returns,
for each listed command from its listed state, what the given boundary returns (`IOTrace.Consults`). They hold
alike for a run that returned and for one that ended with an error. They are statements of dependence and are not
stated over the trace predicates of this file: nothing here says that the listed commands are the SELECTs a trace
names. -/

/-- Two boundaries answer one query alike: for the command `q.1` from the IO state `q.2`, the second returns the
    result (a Reader or an error) and the IO state the first returns. -/
def SameAnswer (select select' : Select) (q : PostgresSql.Command × Void IO.RealWorld) : Prop :=
  select' q.1 q.2 = select q.1 q.2

/-- `IOTrace.Consults` for an action over the boundary of this file: the run of `x` over `select` from `w` has a
    finite list of commands, each paired with an IO state and each a core-generated SELECT of the acquisition
    (`Acquires`), such that `x` run from `w` is the same over every boundary that answers each listed command from
    its listed state as `select` does. -/
abbrev Acquiring (schema : Authz.Schema) (x : Select → IO α) (select : Select) (w : Void IO.RealWorld) : Prop :=
  IOTrace.Consults SameAnswer (fun q : PostgresSql.Command × Void IO.RealWorld => Acquires schema q.1) x select w

private theorem select_acquiring (schema : Authz.Schema) (select : Select) (command : PostgresSql.Command)
    (h : Acquires schema command) (w : Void IO.RealWorld) :
    Acquiring schema (fun s => s command) select w :=
  ⟨[(command, w)], fun q hq => by rw [List.mem_singleton.mp hq]; exact h,
    fun _ hs => hs (command, w) (List.mem_singleton.mpr rfl)⟩

theorem loadTable_acquiring (schema : Authz.Schema) (select : Select) (k : Known) (table : Table)
    (filters : List Filter) (w : Void IO.RealWorld) :
    Acquiring schema (fun s => loadTable schema s k table filters) select w := by
  unfold loadTable
  by_cases hc : k.fetched.contains (table, filters) = true
  · simp only [hc, ↓reduceIte]
    exact IOTrace.Consults.const _
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    cases hg : PostgresSql.selectFiltered schema table filters with
    | error e => exact IOTrace.Consults.const _
    | ok command =>
      simp only []
      exact IOTrace.Consults.bind (select_acquiring schema select command (.inl ⟨table, filters, hg⟩) w)
        (fun _ _ _ => IOTrace.Consults.const _)

theorem loadMemberships_acquiring (schema : Authz.Schema) (select : Select) (k : Known) (uid : EntityUID)
    (w : Void IO.RealWorld) :
    Acquiring schema (fun s => loadMemberships schema s k uid) select w := by
  unfold loadMemberships
  exact IOTrace.Consults.foldlM _ (fun a m w _ => loadTable_acquiring schema select a m.table (m.filterOf uid) w) k w

theorem lookup_acquiring (schema : Authz.Schema) (select : Select) (k : Known) (uid : EntityUID)
    (w : Void IO.RealWorld) :
    Acquiring schema (fun s => lookup schema s k uid) select w := by
  have hm : ∀ mid wm, Acquiring schema (fun s => loadMemberships schema s mid uid) select wm :=
    fun mid wm => loadMemberships_acquiring schema select mid uid wm
  have hpure : ∀ (mid : Known) wm, Acquiring schema (fun s => (do
      let k ← (pure mid : IO Known)
      loadMemberships schema s k uid)) select wm :=
    fun mid wm => IOTrace.Consults.bind (IOTrace.Consults.const _) (fun _ _ _ => hm _ _)
  have hinv : ∀ wm, Acquiring schema (fun s => (do
      let k ← (invalid : IO Known)
      loadMemberships schema s k uid)) select wm :=
    fun wm => IOTrace.Consults.bind (IOTrace.Consults.const _) (fun _ _ _ => hm _ _)
  unfold lookup
  by_cases hk : k.knows schema.types schema.memberships uid = true
  · simp only [hk, ↓reduceIte]
    exact IOTrace.Consults.const _
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : isTable schema uid.ty = true
    · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : k.decided uid = true
      · simp only [hd, ↓reduceIte]
        exact hpure _ _
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        cases hg : PostgresSql.operation schema (.read uid.ty uid.eid) with
        | error e => exact hinv _
        | ok command =>
          simp only []
          refine IOTrace.Consults.bind (select_acquiring schema select command (.inr ⟨uid, hg⟩) w)
            (fun reader wn _ => ?_)
          refine IOTrace.Consults.bind (IOTrace.Consults.const _) (fun result wm _ => ?_)
          cases hr : PostgresSnapshot.tableRows schema uid.ty result with
          | error e => exact hinv _
          | ok rows =>
            simp only []
            cases rows with
            | nil => exact hpure _ _
            | cons pair rest =>
              rcases pair with ⟨u, row⟩
              cases rest with
              | cons next tail => exact hinv _
              | nil =>
                simp only []
                by_cases hu : (u == uid) = true
                · simp only [hu, ↓reduceIte]
                  exact hpure _ _
                · simp only [hu, Bool.false_eq_true, ↓reduceIte]
                  exact IOTrace.Consults.bind (IOTrace.Consults.const _) (fun _ _ _ => hpure _ _)
    · simp only [ht, Bool.not_false, ↓reduceIte]
      exact IOTrace.Consults.const _

theorem closeOp_acquiring (schema : Authz.Schema) (select : Select) (principal : Principal) (generated : Generated)
    (action : EntityUID) (op : Operation) (level fuel : Nat) :
    ∀ k w, Acquiring schema (fun s => closeOp schema s principal generated action op level fuel k) select w := by
  induction fuel with
  | zero => intro k w; exact IOTrace.Consults.const (pure k)
  | succ fuel ih =>
    intro k w
    simp only [closeOp]
    cases hm : missing schema k principal generated action op level with
    | nil => exact IOTrace.Consults.const _
    | cons u us =>
      simp only []
      exact IOTrace.Consults.bind
        (IOTrace.Consults.foldlM _ (fun a c w _ => lookup_acquiring schema select a c w) k w)
        (fun k' w' _ => ih k' w')

theorem closeList_acquiring (schema : Authz.Schema) (select : Select) (principal : Principal)
    (generated : Generated) (action : EntityUID) (table : Table) (keys : List Key) (level fuel : Nat) :
    ∀ k w, Acquiring schema (fun s => closeList schema s principal generated action table keys level fuel k)
      select w := by
  induction fuel with
  | zero => intro k w; exact IOTrace.Consults.const (pure k)
  | succ fuel ih =>
    intro k w
    simp only [closeList]
    cases hm : missingList schema k principal generated action table keys level with
    | nil => exact IOTrace.Consults.const _
    | cons u us =>
      simp only []
      exact IOTrace.Consults.bind
        (IOTrace.Consults.foldlM _ (fun a c w _ => lookup_acquiring schema select a c w) k w)
        (fun k' w' _ => ih k' w')

theorem loadUnique_acquiring (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation)
    (w : Void IO.RealWorld) :
    Acquiring schema (fun s => loadUnique schema s k op) select w := by
  unfold loadUnique
  exact IOTrace.Consults.foldlM _ (fun a tf w _ => loadTable_acquiring schema select a tf.1 tf.2 w) k w

theorem loadReferences_acquiring (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation)
    (w : Void IO.RealWorld) :
    Acquiring schema (fun s => loadReferences schema s k op) select w := by
  unfold loadReferences
  cases hn : op.newRow k.rows with
  | none => exact IOTrace.Consults.const _
  | some entry =>
    simp only []
    refine IOTrace.Consults.foldlM _ (fun a o w _ => ?_) k w
    cases o with
    | none => exact IOTrace.Consults.const _
    | some uid => exact lookup_acquiring schema select a uid w

theorem cascadeReference_acquiring (schema : Authz.Schema) (select : Select) (uid : EntityUID) (r : Reference)
    (s : Known × List (Table × Key)) (w : Void IO.RealWorld) :
    Acquiring schema (fun sel => cascadeReference schema sel uid r s) select w := by
  unfold cascadeReference
  exact IOTrace.Consults.bind (loadTable_acquiring schema select s.1 r.table (Reference.filterOf r.column uid) w)
    (fun _ _ _ => IOTrace.Consults.const _)

theorem cascadeFrontier_acquiring (schema : Authz.Schema) (select : Select) (entry : Table × Key)
    (s : Known × List (Table × Key)) (w : Void IO.RealWorld) :
    Acquiring schema (fun sel => cascadeFrontier schema sel entry s) select w := by
  unfold cascadeFrontier
  exact IOTrace.Consults.bind
    (IOTrace.Consults.forIn _ (fun r a w _ => cascadeReference_acquiring schema select ⟨entry.1, entry.2⟩ r a w) s w)
    (fun _ _ _ => IOTrace.Consults.const _)

theorem loadCascade_acquiring (schema : Authz.Schema) (select : Select) (fuel : Nat) :
    ∀ k frontier w, Acquiring schema (fun s => loadCascade schema s fuel k frontier) select w := by
  induction fuel with
  | zero => intro k frontier w; exact IOTrace.Consults.const (pure k)
  | succ fuel ih =>
    intro k frontier w
    simp only [loadCascade_succ]
    refine IOTrace.Consults.bind
      (IOTrace.Consults.forIn frontier (fun e a w _ => cascadeFrontier_acquiring schema select e a w) (k, []) w)
      (fun s w' _ => ?_)
    by_cases he : s.2.isEmpty = true
    · simp only [he, ↓reduceIte]
      exact IOTrace.Consults.const _
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact ih s.1 s.2 w'

theorem loadIntegrity_acquiring (schema : Authz.Schema) (select : Select) (k : Known) (op : Operation)
    (w : Void IO.RealWorld) :
    Acquiring schema (fun s => loadIntegrity schema s k op) select w := by
  unfold loadIntegrity
  refine IOTrace.Consults.bind (loadUnique_acquiring schema select k op w) (fun k₁ w₁ _ => ?_)
  refine IOTrace.Consults.bind (loadReferences_acquiring schema select k₁ op w₁) (fun k₂ w₂ _ => ?_)
  cases op with
  | delete t key => exact loadCascade_acquiring schema select _ k₂ [(t, key)] w₂
  | read t key => exact IOTrace.Consults.const _
  | insert t key row => exact IOTrace.Consults.const _
  | update t key changes => exact IOTrace.Consults.const _

/-- One run of the actual `load` depends on its boundary through finitely many core-generated SELECTs of the
    acquisition. For every boundary `select` and every IO state `w` there is a list of commands, each
    paired with an IO state and each the core-generated filtered SELECT of some table or the core-generated
    primary-key read of some entity (`Acquires`), such that over every boundary that returns, for each listed
    command from its listed state, what `select` returns, `load` run from `w` ends as it does over `select` — in
    the same fetched record (`Known`) or the same error, and in the same IO state (`Acquiring`, an
    `IOTrace.Consults`). No premise
    about termination: the run may have returned or failed part-way. So the outcome of that one run is a function
    of `select`'s answers to those finitely many core-generated SELECTs from those states. Unlike `load_agree`, the
    other boundary need not agree with `select` on an acquisition command outside the list, or on a listed command
    from another state. Not stated: that each listed command was needed, the order of the list, how the listed
    states follow one another, that the listed commands are the SELECTs the trace predicates of this file name
    for the run (`load_ok_iff` and `load_error_iff` describe a run by those), that a listed SELECT is one the
    decision needs, and what PostgreSQL does with a SELECT. -/
theorem load_acquiring (schema : Authz.Schema) (policies : Policies) (select : Select) (principal : Principal)
    (generated : Generated) (action : EntityUID) (key : Key) (values : Row) (query : ListQuery)
    (w : Void IO.RealWorld) :
    Acquiring schema (fun s => load schema policies s principal generated action key values query) select w := by
  unfold load
  cases he : schema.effectOf action with
  | none => exact IOTrace.Consults.const _
  | some effect =>
    simp only []
    by_cases hl : effect.kind = .list
    · simp only [hl]
      refine IOTrace.Consults.bind (loadTable_acquiring schema select Known.empty effect.table query.filters w)
        (fun k₁ w₁ _ => ?_)
      refine IOTrace.Consults.bind (lookup_acquiring schema select k₁ principal.uid w₁) (fun k₂ w₂ _ => ?_)
      exact closeList_acquiring schema select principal generated action effect.table _ _ _ k₂ w₂
    · have hrest : Acquiring schema (fun s => (do
          let k ← lookup schema s Known.empty principal.uid
          let k ← lookup schema s k (Operation.ofEffect effect key values).target
          let k ← loadIntegrity schema s k (Operation.ofEffect effect key values)
          let k ← closeOp schema s principal generated action (Operation.ofEffect effect key values)
            ((Nyxis.Materials.levelOf policies schema.types).getD 0)
            ((Nyxis.Materials.levelOf policies schema.types).getD 0 + 1) k
          (Authz.deletePlan schema k.rows (Operation.ofEffect effect key values)).foldlM (fun k e =>
            closeOp schema s principal generated e.1 (.delete e.2.1 e.2.2)
              ((Nyxis.Materials.levelOf policies schema.types).getD 0)
              ((Nyxis.Materials.levelOf policies schema.types).getD 0 + 1) k) k : IO Known)) select w := by
        refine IOTrace.Consults.bind (lookup_acquiring schema select Known.empty principal.uid w)
          (fun k₁ w₁ _ => ?_)
        refine IOTrace.Consults.bind (lookup_acquiring schema select k₁ _ w₁) (fun k₂ w₂ _ => ?_)
        refine IOTrace.Consults.bind (loadIntegrity_acquiring schema select k₂ _ w₂) (fun k₃ w₃ _ => ?_)
        refine IOTrace.Consults.bind (closeOp_acquiring schema select principal generated action _ _ _ k₃ w₃)
          (fun k₄ w₄ _ => ?_)
        exact IOTrace.Consults.foldlM _
          (fun a e w _ => closeOp_acquiring schema select principal generated e.1 _ _ _ a w) k₄ w₄
      cases hk : effect.kind <;> first | exact absurd hk hl | exact hrest

/-- `load_acquiring` with the listed commands named by their texts alone: each command of the list has a text read
    by `PostgresSql.ReadUnreserved` (`Acquires.readUnreserved`). So for one run of the actual `load`, returned or
    failed, there is a finite list of commands with such a text, each paired with an IO state, whose answers from
    the boundary determine the run. About the reading of `PostgresSql.lean`, not PostgreSQL's reading of a text;
    a statement of dependence, not one over the trace predicates. -/
theorem load_consults_readUnreserved (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID) (key : Key) (values : Row)
    (query : ListQuery) (w : Void IO.RealWorld) :
    IOTrace.Consults SameAnswer
      (fun q : PostgresSql.Command × Void IO.RealWorld => PostgresSql.ReadUnreserved q.1.sql)
      (fun s => load schema policies s principal generated action key values query) select w :=
  (load_acquiring schema policies select principal generated action key values query w).mono
    (fun _ h => h.readUnreserved)

/-! ## The trace predicates of `load` over a relation in place of the boundary

`LoadTrace`, `LoadFailed` and the predicates they are built from describe a run of `load` through equations of the
boundary `select`. Below, each of these predicates is written a second time over a relation between a command, an IO
state and an outcome (`IOTrace.Answers`) in place of `select` (the forms named with `Over`): the same statement with
`S command w r` where the predicate has `select command w = r`. They are definitions of their own, written beside the
predicates; `load`, the predicates above and their theorems are not changed. The theorems (`.acquires`) state that a
predicate over the boundary holds exactly when its relation form holds over the boundary's own equations
(`IOTrace.Answers.of select`) restricted to the commands of `Acquires`: every equation of `select` the predicate
holds is on such a command. What makes it so: in each predicate that has an equation of `select` itself
(`MembershipTrace`, `LookupStep`, `FilterTrace`, `LoadTableFailed`, `PointReadFailed`, `LookupFailed`), that equation
stands beside the generator's equation for the same command (`PostgresSql.selectFiltered`, or `PostgresSql.operation`
of a read); the others have theirs only through those. At the end, the actual `load` is tied to the two top forms:
it returns, or ends with an error, exactly when `LoadTraceOver`, or `LoadFailedOver`, holds over the restricted
relation (`load_ok_iff_acquires`, `load_error_iff_acquires`). Not written over a relation: the fourteen forms that
name the place of a failure (`LoadTableFailed.At` … `LoadFailed.At`), twelve of which hold equations of the functions
of this file applied to `select`; each failure predicate follows from its form at a place by `.of_at` and has a
place by `.to_at`. Not
stated: anything about the text of a command (that is `Acquires.readUnreserved`), and what PostgreSQL does with a
SELECT. -/

/-- The relations that stand in place of the boundary `select` in the forms below: between a command, the IO state
    it is issued from, and the outcome (a reader or an error, with the IO state left). -/
abbrev SelectAnswers := IOTrace.Answers PostgresSql.Command PostgresResult.Reader

/-- `MembershipTrace` over a relation `S` in place of the boundary `select`: the same statement, with
    `S command w r` where `MembershipTrace` has an equation `select command w = r`. -/
inductive MembershipTraceOver (schema : Authz.Schema) (S : SelectAnswers) (uid : EntityUID) :
    List Nyxis.Materials.Membership → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : MembershipTraceOver schema S uid [] k w k w
  | cached {m ms k w out w'} :
      k.fetched.contains (m.table, m.filterOf uid) = true →
      MembershipTraceOver schema S uid ms k w out w' →
      MembershipTraceOver schema S uid (m :: ms) k w out w'
  | fetched {m ms k w command reader wr result wm rows out w'} :
      k.fetched.contains (m.table, m.filterOf uid) = false →
      PostgresSql.selectFiltered schema m.table (m.filterOf uid) = .ok command →
      S command w (.ok reader wr) →
      PostgresResult.extract schema m.table reader wr = .ok result wm →
      PostgresSnapshot.tableRows schema m.table result = .ok rows →
      MembershipTraceOver schema S uid ms
        { k with rows := Cedar.Data.Map.make (rows ++ k.rows.toList), fetched := (m.table, m.filterOf uid) :: k.fetched } wm out w' →
      MembershipTraceOver schema S uid (m :: ms) k w out w'

/-- `LookupStep` over a relation `S` in place of the boundary `select`: the same statement, with `S command w r`
    where `LookupStep` has an equation `select command w = r`, and with the forms over `S` of the predicates it is
    built from (`MembershipTraceOver`). -/
def LookupStepOver (schema : Authz.Schema) (S : SelectAnswers) (k : Known)
    (uid : EntityUID) (w : Void IO.RealWorld) (out : Known) (w' : Void IO.RealWorld) : Prop :=
  (k.knows schema.types schema.memberships uid = true ∧ out = k ∧ w' = w) ∨
  (k.knows schema.types schema.memberships uid = false ∧
    ((isTable schema uid.ty = false ∧ out = { k with absent := uid :: k.absent } ∧ w' = w) ∨
     (isTable schema uid.ty = true ∧ ∃ mid wm,
       MembershipTraceOver schema S uid ((schema.memberships.lookup uid.ty).getD []) mid wm out w' ∧
       ((k.decided uid = true ∧ mid = k ∧ wm = w) ∨
        (k.decided uid = false ∧ ∃ command reader wn result rows,
          PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
          S command w (.ok reader wn) ∧
          PostgresResult.extract schema uid.ty reader wn = .ok result wm ∧
          PostgresSnapshot.tableRows schema uid.ty result = .ok rows ∧
          ((rows = [] ∧ mid = { k with absent := uid :: k.absent }) ∨
           (∃ row, rows = [(uid, row)] ∧ mid = { k with rows := k.rows.put uid.ty uid.eid row })))))))

/-- `LookupTrace` over a relation `S` in place of the boundary `select`: the same statement, with the forms over `S`
    of the predicates it is built from (`LookupStepOver`). The equations of `select` are in those. -/
inductive LookupTraceOver (schema : Authz.Schema) (S : SelectAnswers) :
    List EntityUID → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : LookupTraceOver schema S [] k w k w
  | cons {uid uids k w mid wm out w'} :
      LookupStepOver schema S k uid w mid wm →
      LookupTraceOver schema S uids mid wm out w' →
      LookupTraceOver schema S (uid :: uids) k w out w'

/-- `ClosureTrace` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`LookupTraceOver`). The equations of `select` are in those. -/
inductive ClosureTraceOver (schema : Authz.Schema) (S : SelectAnswers)
    (pending : Known → List EntityUID) :
    Nat → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | zero (k w) : ClosureTraceOver schema S pending 0 k w k w
  | stopped {fuel k w} :
      pending k = [] → ClosureTraceOver schema S pending (fuel + 1) k w k w
  | continued {fuel k w uid uids mid wm out w'} :
      pending k = uid :: uids →
      LookupTraceOver schema S (uid :: uids) k w mid wm →
      ClosureTraceOver schema S pending fuel mid wm out w' →
      ClosureTraceOver schema S pending (fuel + 1) k w out w'

/-- `FilterTrace` over a relation `S` in place of the boundary `select`: the same statement, with `S command w r`
    where `FilterTrace` has an equation `select command w = r`. -/
inductive FilterTraceOver (schema : Authz.Schema) (S : SelectAnswers) :
    List (Table × List Filter) → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : FilterTraceOver schema S [] k w k w
  | cached {tf tfs k w out w'} :
      k.fetched.contains tf = true →
      FilterTraceOver schema S tfs k w out w' →
      FilterTraceOver schema S (tf :: tfs) k w out w'
  | fetched {tf tfs k w command reader wr result wm rows out w'} :
      k.fetched.contains tf = false →
      PostgresSql.selectFiltered schema tf.1 tf.2 = .ok command →
      S command w (.ok reader wr) →
      PostgresResult.extract schema tf.1 reader wr = .ok result wm →
      PostgresSnapshot.tableRows schema tf.1 result = .ok rows →
      FilterTraceOver schema S tfs
        { k with rows := Cedar.Data.Map.make (rows ++ k.rows.toList), fetched := tf :: k.fetched } wm out w' →
      FilterTraceOver schema S (tf :: tfs) k w out w'

/-- `ReferenceTrace` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`LookupStepOver`). The equations of `select` are in those. -/
inductive ReferenceTraceOver (schema : Authz.Schema) (S : SelectAnswers) :
    List (Option EntityUID) → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : ReferenceTraceOver schema S [] k w k w
  | skipped {uids k w out w'} :
      ReferenceTraceOver schema S uids k w out w' →
      ReferenceTraceOver schema S (none :: uids) k w out w'
  | lookedUp {uid uids k w mid wm out w'} :
      LookupStepOver schema S k uid w mid wm →
      ReferenceTraceOver schema S uids mid wm out w' →
      ReferenceTraceOver schema S (some uid :: uids) k w out w'

/-- `CascadeReferencesTrace` over a relation `S` in place of the boundary `select`: the same statement, with the
    forms over `S` of the predicates it is built from (`FilterTraceOver`). The equations of `select` are in those.
    -/
inductive CascadeReferencesTraceOver (schema : Authz.Schema) (S : SelectAnswers) (uid : EntityUID) :
    List Reference → Known × List (Table × Key) → Void IO.RealWorld →
      Known × List (Table × Key) → Void IO.RealWorld → Prop where
  | nil (s w) : CascadeReferencesTraceOver schema S uid [] s w s w
  | cons {r rs k next w mid wm out w'} :
      FilterTraceOver schema S [(r.table, Reference.filterOf r.column uid)] k w mid wm →
      CascadeReferencesTraceOver schema S uid rs (mid, cascadeNext r uid mid next) wm out w' →
      CascadeReferencesTraceOver schema S uid (r :: rs) (k, next) w out w'

/-- `CascadeFrontierTrace` over a relation `S` in place of the boundary `select`: the same statement, with the forms
    over `S` of the predicates it is built from (`CascadeReferencesTraceOver`). The equations of `select` are in
    those. -/
inductive CascadeFrontierTraceOver (schema : Authz.Schema) (S : SelectAnswers) :
    List (Table × Key) → Known × List (Table × Key) → Void IO.RealWorld →
      Known × List (Table × Key) → Void IO.RealWorld → Prop where
  | nil (s w) : CascadeFrontierTraceOver schema S [] s w s w
  | cons {entry entries s w mid wm out w'} :
      CascadeReferencesTraceOver schema S ⟨entry.1, entry.2⟩
        (schema.constraints.references.filter (·.target == entry.1)) s w mid wm →
      CascadeFrontierTraceOver schema S entries mid wm out w' →
      CascadeFrontierTraceOver schema S (entry :: entries) s w out w'

/-- `CascadeTrace` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`CascadeFrontierTraceOver`). The equations of `select` are in those. -/
inductive CascadeTraceOver (schema : Authz.Schema) (S : SelectAnswers) :
    Nat → Known → List (Table × Key) → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | zero (k frontier w) : CascadeTraceOver schema S 0 k frontier w k w
  | stopped {fuel k frontier w mid next wm} :
      CascadeFrontierTraceOver schema S frontier (k, []) w (mid, next) wm →
      next.isEmpty = true →
      CascadeTraceOver schema S (fuel + 1) k frontier w mid wm
  | continued {fuel k frontier w mid next wm out w'} :
      CascadeFrontierTraceOver schema S frontier (k, []) w (mid, next) wm →
      next.isEmpty = false →
      CascadeTraceOver schema S fuel mid next wm out w' →
      CascadeTraceOver schema S (fuel + 1) k frontier w out w'

/-- `DeletePlanTrace` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`ClosureTraceOver`). The equations of `select` are in those. -/
inductive DeletePlanTraceOver (schema : Authz.Schema) (S : SelectAnswers)
    (principal : Principal) (generated : Generated) (level : Nat) :
    List (EntityUID × Table × Key) → Known → Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | nil (k w) : DeletePlanTraceOver schema S principal generated level [] k w k w
  | cons {entry entries k w mid wm out w'} :
      ClosureTraceOver schema S
        (fun k => missing schema k principal generated entry.1 (.delete entry.2.1 entry.2.2) level)
        (level + 1) k w mid wm →
      DeletePlanTraceOver schema S principal generated level entries mid wm out w' →
      DeletePlanTraceOver schema S principal generated level (entry :: entries) k w out w'

/-- `LoadTrace` over a relation `S` in place of the boundary `select`: the same statement, with the forms over `S`
    of the predicates it is built from (`CascadeTraceOver`, `ClosureTraceOver`, `DeletePlanTraceOver`,
    `FilterTraceOver`, `LookupStepOver`, `ReferenceTraceOver`). The equations of `select` are in those. -/
inductive LoadTraceOver (schema : Authz.Schema) (policies : Policies) (S : SelectAnswers)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) :
    Void IO.RealWorld → Known → Void IO.RealWorld → Prop where
  | noEffect {w} : schema.effectOf action = none →
      LoadTraceOver schema policies S principal generated action key values query w Known.empty w
  | list {w out w' effect fetched wf base wb} :
      schema.effectOf action = some effect → effect.kind = .list →
      FilterTraceOver schema S [(effect.table, query.filters)] Known.empty w fetched wf →
      LookupStepOver schema S fetched principal.uid wf base wb →
      ClosureTraceOver schema S
        (fun k => missingList schema k principal generated action effect.table
          ((Authz.matchingRows base.rows effect.table query.filters).map (·.1))
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) base wb out w' →
      LoadTraceOver schema policies S principal generated action key values query w out w'
  | operation {w out w' effect base wb target wt unique wu references wr integrity wi closed wc} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStepOver schema S Known.empty principal.uid w base wb →
      LookupStepOver schema S base (Operation.ofEffect effect key values).target wb target wt →
      FilterTraceOver schema S
        (Authz.uniqueFilters schema target.rows (Operation.ofEffect effect key values))
        target wt unique wu →
      (( (Operation.ofEffect effect key values).newRow unique.rows = none ∧
          references = unique ∧ wr = wu) ∨
        (∃ t refKey new, (Operation.ofEffect effect key values).newRow unique.rows = some (t, refKey, new) ∧
          ReferenceTraceOver schema S (Authz.referencedUIDs schema t new) unique wu references wr)) →
      (match Operation.ofEffect effect key values with
        | .delete t key => CascadeTraceOver schema S (Authz.cascadeFuel schema) references [(t, key)] wr integrity wi
        | _ => integrity = references ∧ wi = wr) →
      ClosureTraceOver schema S
        (fun k => missing schema k principal generated action (Operation.ofEffect effect key values)
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity wi closed wc →
      DeletePlanTraceOver schema S principal generated
        ((Nyxis.Materials.levelOf policies schema.types).getD 0)
        (Authz.deletePlan schema closed.rows (Operation.ofEffect effect key values)) closed wc out w' →
      LoadTraceOver schema policies S principal generated action key values query w out w'

/-- `LoadTableFailed` over a relation `S` in place of the boundary `select`: the same statement, with
    `S command w r` where `LoadTableFailed` has an equation `select command w = r`. -/
inductive LoadTableFailedOver (schema : Authz.Schema) (S : SelectAnswers) (k : Known) (table : Table)
    (filters : List Filter) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | generate (err) :
      k.fetched.contains (table, filters) = false →
      PostgresSql.selectFiltered schema table filters = .error err →
      e = IO.userError "Invalid PostgreSQL materials acquisition" → w' = w →
      LoadTableFailedOver schema S k table filters w e w'
  | select (command) :
      k.fetched.contains (table, filters) = false →
      PostgresSql.selectFiltered schema table filters = .ok command →
      S command w (.error e w') →
      LoadTableFailedOver schema S k table filters w e w'
  | extract (command reader wm) :
      k.fetched.contains (table, filters) = false →
      PostgresSql.selectFiltered schema table filters = .ok command →
      S command w (.ok reader wm) →
      PostgresResult.ExtractFailed schema table reader wm e w' →
      LoadTableFailedOver schema S k table filters w e w'
  | decode (command reader wm result err) :
      k.fetched.contains (table, filters) = false →
      PostgresSql.selectFiltered schema table filters = .ok command →
      S command w (.ok reader wm) →
      PostgresResult.extract schema table reader wm = .ok result w' →
      PostgresSnapshot.tableRows schema table result = .error err →
      e = IO.userError "Invalid PostgreSQL materials acquisition" →
      LoadTableFailedOver schema S k table filters w e w'

/-- `MembershipsFailed` over a relation `S` in place of the boundary `select`: the same statement, with the forms
    over `S` of the predicates it is built from (`LoadTableFailedOver`, `MembershipTraceOver`). The equations of
    `select` are in those. -/
def MembershipsFailedOver (schema : Authz.Schema) (S : SelectAnswers) (uid : EntityUID)
    (ms : List Nyxis.Materials.Membership) (k : Known) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop :=
  ∃ before m after mid wm, ms = before ++ m :: after ∧
    MembershipTraceOver schema S uid before k w mid wm ∧
    LoadTableFailedOver schema S mid m.table (m.filterOf uid) wm e w'

/-- `PointReadFailed` over a relation `S` in place of the boundary `select`: the same statement, with
    `S command w r` where `PointReadFailed` has an equation `select command w = r`. -/
inductive PointReadFailedOver (schema : Authz.Schema) (S : SelectAnswers) (uid : EntityUID)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | generate (err) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .error err →
      e = IO.userError "Invalid PostgreSQL materials acquisition" → w' = w →
      PointReadFailedOver schema S uid w e w'
  | select (command) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
      S command w (.error e w') →
      PointReadFailedOver schema S uid w e w'
  | extract (command reader wm) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
      S command w (.ok reader wm) →
      PostgresResult.ExtractFailed schema uid.ty reader wm e w' →
      PointReadFailedOver schema S uid w e w'
  | decode (command reader wm result err) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
      S command w (.ok reader wm) →
      PostgresResult.extract schema uid.ty reader wm = .ok result w' →
      PostgresSnapshot.tableRows schema uid.ty result = .error err →
      e = IO.userError "Invalid PostgreSQL materials acquisition" →
      PointReadFailedOver schema S uid w e w'
  | shape (command reader wm result rows) :
      PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command →
      S command w (.ok reader wm) →
      PostgresResult.extract schema uid.ty reader wm = .ok result w' →
      PostgresSnapshot.tableRows schema uid.ty result = .ok rows →
      rows ≠ [] → (∀ row, rows ≠ [(uid, row)]) →
      e = IO.userError "Invalid PostgreSQL materials acquisition" →
      PointReadFailedOver schema S uid w e w'

/-- `LookupFailed` over a relation `S` in place of the boundary `select`: the same statement, with `S command w r`
    where `LookupFailed` has an equation `select command w = r`, and with the forms over `S` of the predicates it is
    built from (`MembershipsFailedOver`, `PointReadFailedOver`). -/
def LookupFailedOver (schema : Authz.Schema) (S : SelectAnswers) (k : Known) (uid : EntityUID)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  k.knows schema.types schema.memberships uid = false ∧ isTable schema uid.ty = true ∧
  ((k.decided uid = false ∧ PointReadFailedOver schema S uid w e w') ∨
   (∃ mid wm,
     MembershipsFailedOver schema S uid ((schema.memberships.lookup uid.ty).getD []) mid wm e w' ∧
     ((k.decided uid = true ∧ mid = k ∧ wm = w) ∨
      (k.decided uid = false ∧ ∃ command reader wn result rows,
        PostgresSql.operation schema (.read uid.ty uid.eid) = .ok command ∧
        S command w (.ok reader wn) ∧
        PostgresResult.extract schema uid.ty reader wn = .ok result wm ∧
        PostgresSnapshot.tableRows schema uid.ty result = .ok rows ∧
        ((rows = [] ∧ mid = { k with absent := uid :: k.absent }) ∨
         (∃ row, rows = [(uid, row)] ∧ mid = { k with rows := k.rows.put uid.ty uid.eid row }))))))

/-- `LookupsFailed` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`LookupFailedOver`, `LookupTraceOver`). The equations of `select` are in
    those. -/
def LookupsFailedOver (schema : Authz.Schema) (S : SelectAnswers) (uids : List EntityUID) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before uid after mid wm, uids = before ++ uid :: after ∧
    LookupTraceOver schema S before k w mid wm ∧
    LookupFailedOver schema S mid uid wm e w'

/-- `FiltersFailed` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`FilterTraceOver`, `LoadTableFailedOver`). The equations of `select` are
    in those. -/
def FiltersFailedOver (schema : Authz.Schema) (S : SelectAnswers) (tfs : List (Table × List Filter)) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before tf after mid wm, tfs = before ++ tf :: after ∧
    FilterTraceOver schema S before k w mid wm ∧
    LoadTableFailedOver schema S mid tf.1 tf.2 wm e w'

/-- `ReferencesFailed` over a relation `S` in place of the boundary `select`: the same statement, with the forms
    over `S` of the predicates it is built from (`LookupFailedOver`, `ReferenceTraceOver`). The equations of
    `select` are in those. -/
def ReferencesFailedOver (schema : Authz.Schema) (S : SelectAnswers) (uids : List (Option EntityUID)) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before uid after mid wm, uids = before ++ some uid :: after ∧
    ReferenceTraceOver schema S before k w mid wm ∧
    LookupFailedOver schema S mid uid wm e w'

/-- `ClosureFailed` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`LookupTraceOver`, `LookupsFailedOver`). The equations of `select` are
    in those. -/
inductive ClosureFailedOver (schema : Authz.Schema) (S : SelectAnswers) (pending : Known → List EntityUID) :
    Nat → Known → Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop where
  | here {fuel k w uid uids e w'} :
      pending k = uid :: uids →
      LookupsFailedOver schema S (uid :: uids) k w e w' →
      ClosureFailedOver schema S pending (fuel + 1) k w e w'
  | later {fuel k w uid uids mid wm e w'} :
      pending k = uid :: uids →
      LookupTraceOver schema S (uid :: uids) k w mid wm →
      ClosureFailedOver schema S pending fuel mid wm e w' →
      ClosureFailedOver schema S pending (fuel + 1) k w e w'

/-- `DeletePlanFailed` over a relation `S` in place of the boundary `select`: the same statement, with the forms
    over `S` of the predicates it is built from (`ClosureFailedOver`, `DeletePlanTraceOver`). The equations of
    `select` are in those. -/
def DeletePlanFailedOver (schema : Authz.Schema) (S : SelectAnswers) (principal : Principal) (generated : Generated)
    (level : Nat) (entries : List (EntityUID × Table × Key)) (k : Known)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before entry after mid wm, entries = before ++ entry :: after ∧
    DeletePlanTraceOver schema S principal generated level before k w mid wm ∧
    ClosureFailedOver schema S
      (fun k => missing schema k principal generated entry.1 (.delete entry.2.1 entry.2.2) level)
      (level + 1) mid wm e w'

/-- `CascadeReferencesFailed` over a relation `S` in place of the boundary `select`: the same statement, with the
    forms over `S` of the predicates it is built from (`CascadeReferencesTraceOver`, `LoadTableFailedOver`). The
    equations of `select` are in those. -/
def CascadeReferencesFailedOver (schema : Authz.Schema) (S : SelectAnswers) (uid : EntityUID)
    (rs : List Reference) (s : Known × List (Table × Key))
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before r after mid wm, rs = before ++ r :: after ∧
    CascadeReferencesTraceOver schema S uid before s w mid wm ∧
    LoadTableFailedOver schema S mid.1 r.table (Reference.filterOf r.column uid) wm e w'

/-- `CascadeFrontierFailed` over a relation `S` in place of the boundary `select`: the same statement, with the
    forms over `S` of the predicates it is built from (`CascadeFrontierTraceOver`, `CascadeReferencesFailedOver`).
    The equations of `select` are in those. -/
def CascadeFrontierFailedOver (schema : Authz.Schema) (S : SelectAnswers)
    (entries : List (Table × Key)) (s : Known × List (Table × Key))
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ before entry after mid wm, entries = before ++ entry :: after ∧
    CascadeFrontierTraceOver schema S before s w mid wm ∧
    CascadeReferencesFailedOver schema S ⟨entry.1, entry.2⟩
      (schema.constraints.references.filter (·.target == entry.1)) mid wm e w'

/-- `CascadeFailed` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`CascadeFrontierFailedOver`, `CascadeFrontierTraceOver`). The equations
    of `select` are in those. -/
inductive CascadeFailedOver (schema : Authz.Schema) (S : SelectAnswers) :
    Nat → Known → List (Table × Key) → Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop where
  | here {fuel k frontier w e w'} :
      CascadeFrontierFailedOver schema S frontier (k, []) w e w' →
      CascadeFailedOver schema S (fuel + 1) k frontier w e w'
  | later {fuel k frontier w mid next wm e w'} :
      CascadeFrontierTraceOver schema S frontier (k, []) w (mid, next) wm →
      next.isEmpty = false →
      CascadeFailedOver schema S fuel mid next wm e w' →
      CascadeFailedOver schema S (fuel + 1) k frontier w e w'

/-- `IntegrityDone` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`CascadeTraceOver`, `FilterTraceOver`, `ReferenceTraceOver`). The
    equations of `select` are in those. -/
def IntegrityDoneOver (schema : Authz.Schema) (S : SelectAnswers) (k : Known) (op : Operation)
    (w : Void IO.RealWorld) (out : Known) (w' : Void IO.RealWorld) : Prop :=
  ∃ unique wu references wr,
    FilterTraceOver schema S (Authz.uniqueFilters schema k.rows op) k w unique wu ∧
    ((op.newRow unique.rows = none ∧ references = unique ∧ wr = wu) ∨
      (∃ t key new, op.newRow unique.rows = some (t, key, new) ∧
        ReferenceTraceOver schema S (Authz.referencedUIDs schema t new)
          unique wu references wr)) ∧
    (match op with
    | .delete t key =>
      CascadeTraceOver schema S (Authz.cascadeFuel schema) references [(t, key)] wr out w'
    | _ => out = references ∧ w' = wr)

/-- `IntegrityFailed` over a relation `S` in place of the boundary `select`: the same statement, with the forms over
    `S` of the predicates it is built from (`CascadeFailedOver`, `FilterTraceOver`, `FiltersFailedOver`,
    `ReferenceTraceOver`, `ReferencesFailedOver`). The equations of `select` are in those. -/
inductive IntegrityFailedOver (schema : Authz.Schema) (S : SelectAnswers) (k : Known) (op : Operation)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | unique :
      FiltersFailedOver schema S (Authz.uniqueFilters schema k.rows op) k w e w' →
      IntegrityFailedOver schema S k op w e w'
  | references {unique wu t key new} :
      FilterTraceOver schema S (Authz.uniqueFilters schema k.rows op) k w unique wu →
      op.newRow unique.rows = some (t, key, new) →
      ReferencesFailedOver schema S (Authz.referencedUIDs schema t new) unique wu e w' →
      IntegrityFailedOver schema S k op w e w'
  | cascade {unique wu references wr t key} :
      FilterTraceOver schema S (Authz.uniqueFilters schema k.rows op) k w unique wu →
      ((op.newRow unique.rows = none ∧ references = unique ∧ wr = wu) ∨
        (∃ t key new, op.newRow unique.rows = some (t, key, new) ∧
          ReferenceTraceOver schema S (Authz.referencedUIDs schema t new) unique wu references wr)) →
      op = .delete t key →
      CascadeFailedOver schema S (Authz.cascadeFuel schema) references [(t, key)] wr e w' →
      IntegrityFailedOver schema S k op w e w'

/-- `LoadFailed` over a relation `S` in place of the boundary `select`: the same statement, with the forms over `S`
    of the predicates it is built from (`ClosureFailedOver`, `ClosureTraceOver`, `DeletePlanFailedOver`,
    `FilterTraceOver`, `IntegrityDoneOver`, `IntegrityFailedOver`, `LoadTableFailedOver`, `LookupFailedOver`,
    `LookupStepOver`). The equations of `select` are in those. -/
inductive LoadFailedOver (schema : Authz.Schema) (policies : Policies) (S : SelectAnswers)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop where
  | listFetch {effect} :
      schema.effectOf action = some effect → effect.kind = .list →
      LoadTableFailedOver schema S Known.empty effect.table query.filters w e w' →
      LoadFailedOver schema policies S principal generated action key values query w e w'
  | listPrincipal {effect fetched wf} :
      schema.effectOf action = some effect → effect.kind = .list →
      FilterTraceOver schema S [(effect.table, query.filters)] Known.empty w fetched wf →
      LookupFailedOver schema S fetched principal.uid wf e w' →
      LoadFailedOver schema policies S principal generated action key values query w e w'
  | listClosure {effect fetched wf base wb} :
      schema.effectOf action = some effect → effect.kind = .list →
      FilterTraceOver schema S [(effect.table, query.filters)] Known.empty w fetched wf →
      LookupStepOver schema S fetched principal.uid wf base wb →
      ClosureFailedOver schema S
        (fun k => missingList schema k principal generated action effect.table
          ((Authz.matchingRows base.rows effect.table query.filters).map (·.1))
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) base wb e w' →
      LoadFailedOver schema policies S principal generated action key values query w e w'
  | principal {effect} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupFailedOver schema S Known.empty principal.uid w e w' →
      LoadFailedOver schema policies S principal generated action key values query w e w'
  | target {effect base wb} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStepOver schema S Known.empty principal.uid w base wb →
      LookupFailedOver schema S base (Operation.ofEffect effect key values).target wb e w' →
      LoadFailedOver schema policies S principal generated action key values query w e w'
  | integrity {effect base wb target wt} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStepOver schema S Known.empty principal.uid w base wb →
      LookupStepOver schema S base (Operation.ofEffect effect key values).target wb target wt →
      IntegrityFailedOver schema S target (Operation.ofEffect effect key values) wt e w' →
      LoadFailedOver schema policies S principal generated action key values query w e w'
  | closure {effect base wb target wt integrity wi} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStepOver schema S Known.empty principal.uid w base wb →
      LookupStepOver schema S base (Operation.ofEffect effect key values).target wb target wt →
      IntegrityDoneOver schema S target (Operation.ofEffect effect key values) wt integrity wi →
      ClosureFailedOver schema S
        (fun k => missing schema k principal generated action (Operation.ofEffect effect key values)
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity wi e w' →
      LoadFailedOver schema policies S principal generated action key values query w e w'
  | deletePlan {effect base wb target wt integrity wi closed wc} :
      schema.effectOf action = some effect → effect.kind ≠ .list →
      LookupStepOver schema S Known.empty principal.uid w base wb →
      LookupStepOver schema S base (Operation.ofEffect effect key values).target wb target wt →
      IntegrityDoneOver schema S target (Operation.ofEffect effect key values) wt integrity wi →
      ClosureTraceOver schema S
        (fun k => missing schema k principal generated action (Operation.ofEffect effect key values)
          ((Nyxis.Materials.levelOf policies schema.types).getD 0))
        (((Nyxis.Materials.levelOf policies schema.types).getD 0) + 1) integrity wi closed wc →
      DeletePlanFailedOver schema S principal generated
        ((Nyxis.Materials.levelOf policies schema.types).getD 0)
        (Authz.deletePlan schema closed.rows (Operation.ofEffect effect key values)) closed wc e w' →
      LoadFailedOver schema policies S principal generated action key values query w e w'

/-- What the passage from a predicate to its relation form needs of `S`: it holds wherever `select` has the equation,
    for the commands of `Acquires`. -/
private abbrev Into (schema : Authz.Schema) (select : Select) (S : SelectAnswers) : Prop :=
  ∀ command w r, Acquires schema command → select command w = r → S command w r

/-- What the passage back needs: wherever `S` holds, `select` has the equation. -/
private abbrev Back (select : Select) (S : SelectAnswers) : Prop :=
  ∀ command w r, S command w r → select command w = r

private theorem into_on {schema : Authz.Schema} {select : Select} :
    Into schema select ((IOTrace.Answers.of select).on (Acquires schema)) :=
  fun _ _ _ ha hs => ⟨ha, hs⟩

private theorem back_on {schema : Authz.Schema} {select : Select} :
    Back select ((IOTrace.Answers.of select).on (Acquires schema)) :=
  fun _ _ _ hs => hs.2

private theorem delete_imp {op : Operation} {A A' : Table → Key → Prop} {B : Prop}
    (h : ∀ t key, A t key → A' t key) :
    (match op with | .delete t key => A t key | _ => B) → (match op with | .delete t key => A' t key | _ => B) := by
  cases op <;> first | exact id | exact h _ _

private theorem membershipTrace_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {uid : EntityUID} {ms : List Nyxis.Materials.Membership} {k out : Known} {w w' : Void IO.RealWorld} :
    MembershipTrace schema select uid ms k w out w' → MembershipTraceOver schema S uid ms k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | cached hc _ ih => exact .cached hc ih
  | fetched hc hg hs he hr _ ih => exact .fetched hc hg (h _ _ _ (.inl ⟨_, _, hg⟩) hs) he hr ih

private theorem membershipTrace_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {uid : EntityUID} {ms : List Nyxis.Materials.Membership} {k out : Known} {w w' : Void IO.RealWorld} :
    MembershipTraceOver schema S uid ms k w out w' → MembershipTrace schema select uid ms k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | cached hc _ ih => exact .cached hc ih
  | fetched hc hg hs he hr _ ih => exact .fetched hc hg (h _ _ _ hs) he hr ih

private theorem lookupStep_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {k out : Known} {uid : EntityUID} {w w' : Void IO.RealWorld} :
    LookupStep schema select k uid w out w' → LookupStepOver schema S k uid w out w' := by
  intro t
  unfold LookupStep at t
  unfold LookupStepOver
  rcases t with c | ⟨hk, n | ⟨ht, mid, wm, hm, hp⟩⟩
  · exact .inl c
  · exact .inr ⟨hk, .inl n⟩
  · refine .inr ⟨hk, .inr ⟨ht, mid, wm, membershipTrace_into h hm, ?_⟩⟩
    rcases hp with d | ⟨hd, command, reader, wn, result, rows, hg, hs, rest⟩
    · exact .inl d
    · exact .inr ⟨hd, command, reader, wn, result, rows, hg, (h _ _ _ (.inr ⟨uid, hg⟩) hs), rest⟩

private theorem lookupStep_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {k out : Known} {uid : EntityUID} {w w' : Void IO.RealWorld} :
    LookupStepOver schema S k uid w out w' → LookupStep schema select k uid w out w' := by
  intro t
  unfold LookupStepOver at t
  unfold LookupStep
  rcases t with c | ⟨hk, n | ⟨ht, mid, wm, hm, hp⟩⟩
  · exact .inl c
  · exact .inr ⟨hk, .inl n⟩
  · refine .inr ⟨hk, .inr ⟨ht, mid, wm, membershipTrace_back h hm, ?_⟩⟩
    rcases hp with d | ⟨hd, command, reader, wn, result, rows, hg, hs, rest⟩
    · exact .inl d
    · exact .inr ⟨hd, command, reader, wn, result, rows, hg, (h _ _ _ hs), rest⟩

private theorem lookupTrace_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {uids : List EntityUID} {k out : Known} {w w' : Void IO.RealWorld} :
    LookupTrace schema select uids k w out w' → LookupTraceOver schema S uids k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | cons hs _ ih => exact .cons (lookupStep_into h hs) ih

private theorem lookupTrace_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {uids : List EntityUID} {k out : Known} {w w' : Void IO.RealWorld} :
    LookupTraceOver schema S uids k w out w' → LookupTrace schema select uids k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | cons hs _ ih => exact .cons (lookupStep_back h hs) ih

private theorem closureTrace_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {pending : Known → List EntityUID} {fuel : Nat} {k out : Known} {w w' : Void IO.RealWorld} :
    ClosureTrace schema select pending fuel k w out w' → ClosureTraceOver schema S pending fuel k w out w' := by
  intro t
  induction t with
  | zero k w => exact .zero k w
  | stopped hp => exact .stopped hp
  | continued hp hl _ ih => exact .continued hp (lookupTrace_into h hl) ih

private theorem closureTrace_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {pending : Known → List EntityUID} {fuel : Nat} {k out : Known} {w w' : Void IO.RealWorld} :
    ClosureTraceOver schema S pending fuel k w out w' → ClosureTrace schema select pending fuel k w out w' := by
  intro t
  induction t with
  | zero k w => exact .zero k w
  | stopped hp => exact .stopped hp
  | continued hp hl _ ih => exact .continued hp (lookupTrace_back h hl) ih

private theorem filterTrace_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {tfs : List (Table × List Filter)} {k out : Known} {w w' : Void IO.RealWorld} :
    FilterTrace schema select tfs k w out w' → FilterTraceOver schema S tfs k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | cached hc _ ih => exact .cached hc ih
  | fetched hc hg hs he hr _ ih => exact .fetched hc hg (h _ _ _ (.inl ⟨_, _, hg⟩) hs) he hr ih

private theorem filterTrace_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {tfs : List (Table × List Filter)} {k out : Known} {w w' : Void IO.RealWorld} :
    FilterTraceOver schema S tfs k w out w' → FilterTrace schema select tfs k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | cached hc _ ih => exact .cached hc ih
  | fetched hc hg hs he hr _ ih => exact .fetched hc hg (h _ _ _ hs) he hr ih

private theorem referenceTrace_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {uids : List (Option EntityUID)} {k out : Known} {w w' : Void IO.RealWorld} :
    ReferenceTrace schema select uids k w out w' → ReferenceTraceOver schema S uids k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | skipped _ ih => exact .skipped ih
  | lookedUp hs _ ih => exact .lookedUp (lookupStep_into h hs) ih

private theorem referenceTrace_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {uids : List (Option EntityUID)} {k out : Known} {w w' : Void IO.RealWorld} :
    ReferenceTraceOver schema S uids k w out w' → ReferenceTrace schema select uids k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | skipped _ ih => exact .skipped ih
  | lookedUp hs _ ih => exact .lookedUp (lookupStep_back h hs) ih

private theorem cascadeReferencesTrace_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {uid : EntityUID} {rs : List Reference} {s out : Known × List (Table × Key)} {w w' : Void IO.RealWorld} :
    CascadeReferencesTrace schema select uid rs s w out w' → CascadeReferencesTraceOver schema S uid rs s w out w' := by
  intro t
  induction t with
  | nil s w => exact .nil s w
  | cons hf _ ih => exact .cons (filterTrace_into h hf) ih

private theorem cascadeReferencesTrace_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {uid : EntityUID} {rs : List Reference} {s out : Known × List (Table × Key)} {w w' : Void IO.RealWorld} :
    CascadeReferencesTraceOver schema S uid rs s w out w' → CascadeReferencesTrace schema select uid rs s w out w' := by
  intro t
  induction t with
  | nil s w => exact .nil s w
  | cons hf _ ih => exact .cons (filterTrace_back h hf) ih

private theorem cascadeFrontierTrace_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {entries : List (Table × Key)} {s out : Known × List (Table × Key)} {w w' : Void IO.RealWorld} :
    CascadeFrontierTrace schema select entries s w out w' → CascadeFrontierTraceOver schema S entries s w out w' := by
  intro t
  induction t with
  | nil s w => exact .nil s w
  | cons hr _ ih => exact .cons (cascadeReferencesTrace_into h hr) ih

private theorem cascadeFrontierTrace_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {entries : List (Table × Key)} {s out : Known × List (Table × Key)} {w w' : Void IO.RealWorld} :
    CascadeFrontierTraceOver schema S entries s w out w' → CascadeFrontierTrace schema select entries s w out w' := by
  intro t
  induction t with
  | nil s w => exact .nil s w
  | cons hr _ ih => exact .cons (cascadeReferencesTrace_back h hr) ih

private theorem cascadeTrace_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {fuel : Nat} {k out : Known} {frontier : List (Table × Key)} {w w' : Void IO.RealWorld} :
    CascadeTrace schema select fuel k frontier w out w' → CascadeTraceOver schema S fuel k frontier w out w' := by
  intro t
  induction t with
  | zero k frontier w => exact .zero k frontier w
  | stopped hf hn => exact .stopped (cascadeFrontierTrace_into h hf) hn
  | continued hf hn _ ih => exact .continued (cascadeFrontierTrace_into h hf) hn ih

private theorem cascadeTrace_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {fuel : Nat} {k out : Known} {frontier : List (Table × Key)} {w w' : Void IO.RealWorld} :
    CascadeTraceOver schema S fuel k frontier w out w' → CascadeTrace schema select fuel k frontier w out w' := by
  intro t
  induction t with
  | zero k frontier w => exact .zero k frontier w
  | stopped hf hn => exact .stopped (cascadeFrontierTrace_back h hf) hn
  | continued hf hn _ ih => exact .continued (cascadeFrontierTrace_back h hf) hn ih

private theorem deletePlanTrace_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {principal : Principal} {generated : Generated} {level : Nat} {entries : List (EntityUID × Table × Key)}
    {k out : Known} {w w' : Void IO.RealWorld} :
    DeletePlanTrace schema select principal generated level entries k w out w' →
      DeletePlanTraceOver schema S principal generated level entries k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | cons hc _ ih => exact .cons (closureTrace_into h hc) ih

private theorem deletePlanTrace_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {principal : Principal} {generated : Generated} {level : Nat} {entries : List (EntityUID × Table × Key)}
    {k out : Known} {w w' : Void IO.RealWorld} :
    DeletePlanTraceOver schema S principal generated level entries k w out w' →
      DeletePlanTrace schema select principal generated level entries k w out w' := by
  intro t
  induction t with
  | nil k w => exact .nil k w
  | cons hc _ ih => exact .cons (closureTrace_back h hc) ih

private theorem loadTrace_into {schema : Authz.Schema} {policies : Policies} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {principal : Principal} {generated : Generated} {action : EntityUID} {key : Key} {values : Row}
    {query : ListQuery} {out : Known} {w w' : Void IO.RealWorld} :
    LoadTrace schema policies select principal generated action key values query w out w' →
      LoadTraceOver schema policies S principal generated action key values query w out w' := by
  intro t
  cases t with
  | noEffect he => exact .noEffect he
  | list he hk hf hl hc =>
    exact .list he hk (filterTrace_into h hf) (lookupStep_into h hl) (closureTrace_into h hc)
  | operation he hk hb ht hu hr hi hc hd =>
    exact .operation he hk (lookupStep_into h hb) (lookupStep_into h ht) (filterTrace_into h hu)
      (hr.imp id (fun ⟨t, refKey, new, hn, hrt⟩ => ⟨t, refKey, new, hn, referenceTrace_into h hrt⟩))
      (delete_imp (fun _ _ => cascadeTrace_into h) hi) (closureTrace_into h hc) (deletePlanTrace_into h hd)

private theorem loadTrace_back {schema : Authz.Schema} {policies : Policies} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {principal : Principal} {generated : Generated} {action : EntityUID} {key : Key} {values : Row}
    {query : ListQuery} {out : Known} {w w' : Void IO.RealWorld} :
    LoadTraceOver schema policies S principal generated action key values query w out w' →
      LoadTrace schema policies select principal generated action key values query w out w' := by
  intro t
  cases t with
  | noEffect he => exact .noEffect he
  | list he hk hf hl hc =>
    exact .list he hk (filterTrace_back h hf) (lookupStep_back h hl) (closureTrace_back h hc)
  | operation he hk hb ht hu hr hi hc hd =>
    exact .operation he hk (lookupStep_back h hb) (lookupStep_back h ht) (filterTrace_back h hu)
      (hr.imp id (fun ⟨t, refKey, new, hn, hrt⟩ => ⟨t, refKey, new, hn, referenceTrace_back h hrt⟩))
      (delete_imp (fun _ _ => cascadeTrace_back h) hi) (closureTrace_back h hc) (deletePlanTrace_back h hd)

private theorem loadTableFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {k : Known} {table : Table} {filters : List Filter} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LoadTableFailed schema select k table filters w e w' → LoadTableFailedOver schema S k table filters w e w' := by
  intro t
  cases t with
  | generate err hc hg he hw => exact .generate err hc hg he hw
  | select command hc hg hs => exact .select command hc hg (h _ _ _ (.inl ⟨_, _, hg⟩) hs)
  | extract command reader wm hc hg hs hx => exact .extract command reader wm hc hg (h _ _ _ (.inl ⟨_, _, hg⟩) hs) hx
  | decode command reader wm result err hc hg hs hx hd he =>
    exact .decode command reader wm result err hc hg (h _ _ _ (.inl ⟨_, _, hg⟩) hs) hx hd he

private theorem loadTableFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {k : Known} {table : Table} {filters : List Filter} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LoadTableFailedOver schema S k table filters w e w' → LoadTableFailed schema select k table filters w e w' := by
  intro t
  cases t with
  | generate err hc hg he hw => exact .generate err hc hg he hw
  | select command hc hg hs => exact .select command hc hg (h _ _ _ hs)
  | extract command reader wm hc hg hs hx => exact .extract command reader wm hc hg (h _ _ _ hs) hx
  | decode command reader wm result err hc hg hs hx hd he =>
    exact .decode command reader wm result err hc hg (h _ _ _ hs) hx hd he

private theorem membershipsFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {uid : EntityUID} {ms : List Nyxis.Materials.Membership} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    MembershipsFailed schema select uid ms k w e w' → MembershipsFailedOver schema S uid ms k w e w' := by
  intro t
  unfold MembershipsFailed at t
  unfold MembershipsFailedOver
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, membershipTrace_into h ht, loadTableFailed_into h hf⟩

private theorem membershipsFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {uid : EntityUID} {ms : List Nyxis.Materials.Membership} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    MembershipsFailedOver schema S uid ms k w e w' → MembershipsFailed schema select uid ms k w e w' := by
  intro t
  unfold MembershipsFailedOver at t
  unfold MembershipsFailed
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, membershipTrace_back h ht, loadTableFailed_back h hf⟩

private theorem pointReadFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {uid : EntityUID} {e : IO.Error} {w w' : Void IO.RealWorld} :
    PointReadFailed schema select uid w e w' → PointReadFailedOver schema S uid w e w' := by
  intro t
  cases t with
  | generate err hg he hw => exact .generate err hg he hw
  | select command hg hs => exact .select command hg (h _ _ _ (.inr ⟨uid, hg⟩) hs)
  | extract command reader wm hg hs hx => exact .extract command reader wm hg (h _ _ _ (.inr ⟨uid, hg⟩) hs) hx
  | decode command reader wm result err hg hs hx hd he =>
    exact .decode command reader wm result err hg (h _ _ _ (.inr ⟨uid, hg⟩) hs) hx hd he
  | shape command reader wm result rows hg hs hx hr hn hne he =>
    exact .shape command reader wm result rows hg (h _ _ _ (.inr ⟨uid, hg⟩) hs) hx hr hn hne he

private theorem pointReadFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {uid : EntityUID} {e : IO.Error} {w w' : Void IO.RealWorld} :
    PointReadFailedOver schema S uid w e w' → PointReadFailed schema select uid w e w' := by
  intro t
  cases t with
  | generate err hg he hw => exact .generate err hg he hw
  | select command hg hs => exact .select command hg (h _ _ _ hs)
  | extract command reader wm hg hs hx => exact .extract command reader wm hg (h _ _ _ hs) hx
  | decode command reader wm result err hg hs hx hd he =>
    exact .decode command reader wm result err hg (h _ _ _ hs) hx hd he
  | shape command reader wm result rows hg hs hx hr hn hne he =>
    exact .shape command reader wm result rows hg (h _ _ _ hs) hx hr hn hne he

private theorem lookupFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {k : Known} {uid : EntityUID} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LookupFailed schema select k uid w e w' → LookupFailedOver schema S k uid w e w' := by
  intro t
  unfold LookupFailed at t
  unfold LookupFailedOver
  obtain ⟨hk, ht, hrest⟩ := t
  refine ⟨hk, ht, ?_⟩
  rcases hrest with ⟨hd, hp⟩ | ⟨mid, wm, hm, hp⟩
  · exact .inl ⟨hd, pointReadFailed_into h hp⟩
  · refine .inr ⟨mid, wm, membershipsFailed_into h hm, ?_⟩
    rcases hp with d | ⟨hd, command, reader, wn, result, rows, hg, hs, rest⟩
    · exact .inl d
    · exact .inr ⟨hd, command, reader, wn, result, rows, hg, (h _ _ _ (.inr ⟨uid, hg⟩) hs), rest⟩

private theorem lookupFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {k : Known} {uid : EntityUID} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LookupFailedOver schema S k uid w e w' → LookupFailed schema select k uid w e w' := by
  intro t
  unfold LookupFailedOver at t
  unfold LookupFailed
  obtain ⟨hk, ht, hrest⟩ := t
  refine ⟨hk, ht, ?_⟩
  rcases hrest with ⟨hd, hp⟩ | ⟨mid, wm, hm, hp⟩
  · exact .inl ⟨hd, pointReadFailed_back h hp⟩
  · refine .inr ⟨mid, wm, membershipsFailed_back h hm, ?_⟩
    rcases hp with d | ⟨hd, command, reader, wn, result, rows, hg, hs, rest⟩
    · exact .inl d
    · exact .inr ⟨hd, command, reader, wn, result, rows, hg, (h _ _ _ hs), rest⟩

private theorem lookupsFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {uids : List EntityUID} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LookupsFailed schema select uids k w e w' → LookupsFailedOver schema S uids k w e w' := by
  intro t
  unfold LookupsFailed at t
  unfold LookupsFailedOver
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, lookupTrace_into h ht, lookupFailed_into h hf⟩

private theorem lookupsFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {uids : List EntityUID} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LookupsFailedOver schema S uids k w e w' → LookupsFailed schema select uids k w e w' := by
  intro t
  unfold LookupsFailedOver at t
  unfold LookupsFailed
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, lookupTrace_back h ht, lookupFailed_back h hf⟩

private theorem filtersFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {tfs : List (Table × List Filter)} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    FiltersFailed schema select tfs k w e w' → FiltersFailedOver schema S tfs k w e w' := by
  intro t
  unfold FiltersFailed at t
  unfold FiltersFailedOver
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, filterTrace_into h ht, loadTableFailed_into h hf⟩

private theorem filtersFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {tfs : List (Table × List Filter)} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    FiltersFailedOver schema S tfs k w e w' → FiltersFailed schema select tfs k w e w' := by
  intro t
  unfold FiltersFailedOver at t
  unfold FiltersFailed
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, filterTrace_back h ht, loadTableFailed_back h hf⟩

private theorem referencesFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {uids : List (Option EntityUID)} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    ReferencesFailed schema select uids k w e w' → ReferencesFailedOver schema S uids k w e w' := by
  intro t
  unfold ReferencesFailed at t
  unfold ReferencesFailedOver
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, referenceTrace_into h ht, lookupFailed_into h hf⟩

private theorem referencesFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {uids : List (Option EntityUID)} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    ReferencesFailedOver schema S uids k w e w' → ReferencesFailed schema select uids k w e w' := by
  intro t
  unfold ReferencesFailedOver at t
  unfold ReferencesFailed
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, referenceTrace_back h ht, lookupFailed_back h hf⟩

private theorem closureFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {pending : Known → List EntityUID} {fuel : Nat} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    ClosureFailed schema select pending fuel k w e w' → ClosureFailedOver schema S pending fuel k w e w' := by
  intro t
  induction t with
  | here hp hl => exact .here hp (lookupsFailed_into h hl)
  | later hp hl _ ih => exact .later hp (lookupTrace_into h hl) ih

private theorem closureFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {pending : Known → List EntityUID} {fuel : Nat} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    ClosureFailedOver schema S pending fuel k w e w' → ClosureFailed schema select pending fuel k w e w' := by
  intro t
  induction t with
  | here hp hl => exact .here hp (lookupsFailed_back h hl)
  | later hp hl _ ih => exact .later hp (lookupTrace_back h hl) ih

private theorem deletePlanFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {principal : Principal} {generated : Generated} {level : Nat} {entries : List (EntityUID × Table × Key)}
    {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    DeletePlanFailed schema select principal generated level entries k w e w' →
      DeletePlanFailedOver schema S principal generated level entries k w e w' := by
  intro t
  unfold DeletePlanFailed at t
  unfold DeletePlanFailedOver
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, deletePlanTrace_into h ht, closureFailed_into h hf⟩

private theorem deletePlanFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {principal : Principal} {generated : Generated} {level : Nat} {entries : List (EntityUID × Table × Key)}
    {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    DeletePlanFailedOver schema S principal generated level entries k w e w' →
      DeletePlanFailed schema select principal generated level entries k w e w' := by
  intro t
  unfold DeletePlanFailedOver at t
  unfold DeletePlanFailed
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, deletePlanTrace_back h ht, closureFailed_back h hf⟩

private theorem cascadeReferencesFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {uid : EntityUID} {rs : List Reference} {s : Known × List (Table × Key)} {e : IO.Error}
    {w w' : Void IO.RealWorld} :
    CascadeReferencesFailed schema select uid rs s w e w' → CascadeReferencesFailedOver schema S uid rs s w e w' := by
  intro t
  unfold CascadeReferencesFailed at t
  unfold CascadeReferencesFailedOver
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, cascadeReferencesTrace_into h ht, loadTableFailed_into h hf⟩

private theorem cascadeReferencesFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {uid : EntityUID} {rs : List Reference} {s : Known × List (Table × Key)} {e : IO.Error}
    {w w' : Void IO.RealWorld} :
    CascadeReferencesFailedOver schema S uid rs s w e w' → CascadeReferencesFailed schema select uid rs s w e w' := by
  intro t
  unfold CascadeReferencesFailedOver at t
  unfold CascadeReferencesFailed
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, cascadeReferencesTrace_back h ht, loadTableFailed_back h hf⟩

private theorem cascadeFrontierFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {entries : List (Table × Key)} {s : Known × List (Table × Key)} {e : IO.Error} {w w' : Void IO.RealWorld} :
    CascadeFrontierFailed schema select entries s w e w' → CascadeFrontierFailedOver schema S entries s w e w' := by
  intro t
  unfold CascadeFrontierFailed at t
  unfold CascadeFrontierFailedOver
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, cascadeFrontierTrace_into h ht, cascadeReferencesFailed_into h hf⟩

private theorem cascadeFrontierFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {entries : List (Table × Key)} {s : Known × List (Table × Key)} {e : IO.Error} {w w' : Void IO.RealWorld} :
    CascadeFrontierFailedOver schema S entries s w e w' → CascadeFrontierFailed schema select entries s w e w' := by
  intro t
  unfold CascadeFrontierFailedOver at t
  unfold CascadeFrontierFailed
  obtain ⟨before, x, after, mid, wm, hx, ht, hf⟩ := t
  exact ⟨before, x, after, mid, wm, hx, cascadeFrontierTrace_back h ht, cascadeReferencesFailed_back h hf⟩

private theorem cascadeFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {fuel : Nat} {k : Known} {frontier : List (Table × Key)} {e : IO.Error} {w w' : Void IO.RealWorld} :
    CascadeFailed schema select fuel k frontier w e w' → CascadeFailedOver schema S fuel k frontier w e w' := by
  intro t
  induction t with
  | here hf => exact .here (cascadeFrontierFailed_into h hf)
  | later hf hn _ ih => exact .later (cascadeFrontierTrace_into h hf) hn ih

private theorem cascadeFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {fuel : Nat} {k : Known} {frontier : List (Table × Key)} {e : IO.Error} {w w' : Void IO.RealWorld} :
    CascadeFailedOver schema S fuel k frontier w e w' → CascadeFailed schema select fuel k frontier w e w' := by
  intro t
  induction t with
  | here hf => exact .here (cascadeFrontierFailed_back h hf)
  | later hf hn _ ih => exact .later (cascadeFrontierTrace_back h hf) hn ih

private theorem integrityDone_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {k out : Known} {op : Operation} {w w' : Void IO.RealWorld} :
    IntegrityDone schema select k op w out w' → IntegrityDoneOver schema S k op w out w' := by
  intro t
  unfold IntegrityDone at t
  unfold IntegrityDoneOver
  obtain ⟨unique, wu, references, wr, hf, hr, hc⟩ := t
  exact ⟨unique, wu, references, wr, filterTrace_into h hf,
    (hr.imp id (fun ⟨t, refKey, new, hn, hrt⟩ => ⟨t, refKey, new, hn, referenceTrace_into h hrt⟩)),
    delete_imp (fun _ _ => cascadeTrace_into h) hc⟩

private theorem integrityDone_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {k out : Known} {op : Operation} {w w' : Void IO.RealWorld} :
    IntegrityDoneOver schema S k op w out w' → IntegrityDone schema select k op w out w' := by
  intro t
  unfold IntegrityDoneOver at t
  unfold IntegrityDone
  obtain ⟨unique, wu, references, wr, hf, hr, hc⟩ := t
  exact ⟨unique, wu, references, wr, filterTrace_back h hf,
    (hr.imp id (fun ⟨t, refKey, new, hn, hrt⟩ => ⟨t, refKey, new, hn, referenceTrace_back h hrt⟩)),
    delete_imp (fun _ _ => cascadeTrace_back h) hc⟩

private theorem integrityFailed_into {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {k : Known} {op : Operation} {e : IO.Error} {w w' : Void IO.RealWorld} :
    IntegrityFailed schema select k op w e w' → IntegrityFailedOver schema S k op w e w' := by
  intro t
  cases t with
  | unique hf => exact .unique (filtersFailed_into h hf)
  | references hu hn hf => exact .references (filterTrace_into h hu) hn (referencesFailed_into h hf)
  | cascade hu hr hop hc =>
    exact .cascade (filterTrace_into h hu)
      (hr.imp id (fun ⟨t, refKey, new, hn, hrt⟩ => ⟨t, refKey, new, hn, referenceTrace_into h hrt⟩))
      hop (cascadeFailed_into h hc)

private theorem integrityFailed_back {schema : Authz.Schema} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {k : Known} {op : Operation} {e : IO.Error} {w w' : Void IO.RealWorld} :
    IntegrityFailedOver schema S k op w e w' → IntegrityFailed schema select k op w e w' := by
  intro t
  cases t with
  | unique hf => exact .unique (filtersFailed_back h hf)
  | references hu hn hf => exact .references (filterTrace_back h hu) hn (referencesFailed_back h hf)
  | cascade hu hr hop hc =>
    exact .cascade (filterTrace_back h hu)
      (hr.imp id (fun ⟨t, refKey, new, hn, hrt⟩ => ⟨t, refKey, new, hn, referenceTrace_back h hrt⟩))
      hop (cascadeFailed_back h hc)

private theorem loadFailed_into {schema : Authz.Schema} {policies : Policies} {select : Select} {S : SelectAnswers}
    (h : Into schema select S)
    {principal : Principal} {generated : Generated} {action : EntityUID} {key : Key} {values : Row}
    {query : ListQuery} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LoadFailed schema policies select principal generated action key values query w e w' →
      LoadFailedOver schema policies S principal generated action key values query w e w' := by
  intro t
  cases t with
  | listFetch he hk hf => exact .listFetch he hk (loadTableFailed_into h hf)
  | listPrincipal he hk hf hl => exact .listPrincipal he hk (filterTrace_into h hf) (lookupFailed_into h hl)
  | listClosure he hk hf hl hc =>
    exact .listClosure he hk (filterTrace_into h hf) (lookupStep_into h hl) (closureFailed_into h hc)
  | principal he hk hl => exact .principal he hk (lookupFailed_into h hl)
  | target he hk hb hl => exact .target he hk (lookupStep_into h hb) (lookupFailed_into h hl)
  | integrity he hk hb ht hi =>
    exact .integrity he hk (lookupStep_into h hb) (lookupStep_into h ht) (integrityFailed_into h hi)
  | closure he hk hb ht hi hc =>
    exact .closure he hk (lookupStep_into h hb) (lookupStep_into h ht) (integrityDone_into h hi)
      (closureFailed_into h hc)
  | deletePlan he hk hb ht hi hc hd =>
    exact .deletePlan he hk (lookupStep_into h hb) (lookupStep_into h ht) (integrityDone_into h hi)
      (closureTrace_into h hc) (deletePlanFailed_into h hd)

private theorem loadFailed_back {schema : Authz.Schema} {policies : Policies} {select : Select} {S : SelectAnswers}
    (h : Back select S)
    {principal : Principal} {generated : Generated} {action : EntityUID} {key : Key} {values : Row}
    {query : ListQuery} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LoadFailedOver schema policies S principal generated action key values query w e w' →
      LoadFailed schema policies select principal generated action key values query w e w' := by
  intro t
  cases t with
  | listFetch he hk hf => exact .listFetch he hk (loadTableFailed_back h hf)
  | listPrincipal he hk hf hl => exact .listPrincipal he hk (filterTrace_back h hf) (lookupFailed_back h hl)
  | listClosure he hk hf hl hc =>
    exact .listClosure he hk (filterTrace_back h hf) (lookupStep_back h hl) (closureFailed_back h hc)
  | principal he hk hl => exact .principal he hk (lookupFailed_back h hl)
  | target he hk hb hl => exact .target he hk (lookupStep_back h hb) (lookupFailed_back h hl)
  | integrity he hk hb ht hi =>
    exact .integrity he hk (lookupStep_back h hb) (lookupStep_back h ht) (integrityFailed_back h hi)
  | closure he hk hb ht hi hc =>
    exact .closure he hk (lookupStep_back h hb) (lookupStep_back h ht) (integrityDone_back h hi)
      (closureFailed_back h hc)
  | deletePlan he hk hb ht hi hc hd =>
    exact .deletePlan he hk (lookupStep_back h hb) (lookupStep_back h ht) (integrityDone_back h hi)
      (closureTrace_back h hc) (deletePlanFailed_back h hd)

/-- Every equation of `select` that `MembershipTrace` holds is on a command of `Acquires`: `MembershipTrace` over
    the boundary holds exactly when `MembershipTraceOver` holds over the relation that relates a command, an IO
    state and an outcome exactly when the command is one of `Acquires` and `select` returns that outcome for it from
    that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem MembershipTrace.acquires {schema : Authz.Schema} {select : Select}
    {uid : EntityUID} {ms : List Nyxis.Materials.Membership} {k out : Known} {w w' : Void IO.RealWorld} :
    MembershipTrace schema select uid ms k w out w' ↔
      MembershipTraceOver schema ((IOTrace.Answers.of select).on (Acquires schema)) uid ms k w out w' :=
  ⟨membershipTrace_into into_on, membershipTrace_back back_on⟩

/-- Every equation of `select` that `LookupStep` holds, directly or through the predicates it is built from, is on a
    command of `Acquires`: `LookupStep` over the boundary holds exactly when `LookupStepOver` holds over the
    relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires` and
    `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No
    premise. -/
theorem LookupStep.acquires {schema : Authz.Schema} {select : Select}
    {k out : Known} {uid : EntityUID} {w w' : Void IO.RealWorld} :
    LookupStep schema select k uid w out w' ↔
      LookupStepOver schema ((IOTrace.Answers.of select).on (Acquires schema)) k uid w out w' :=
  ⟨lookupStep_into into_on, lookupStep_back back_on⟩

/-- Every equation of `select` that `LookupTrace` holds, directly or through the predicates it is built from, is on
    a command of `Acquires`: `LookupTrace` over the boundary holds exactly when `LookupTraceOver` holds over the
    relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires` and
    `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No
    premise. -/
theorem LookupTrace.acquires {schema : Authz.Schema} {select : Select}
    {uids : List EntityUID} {k out : Known} {w w' : Void IO.RealWorld} :
    LookupTrace schema select uids k w out w' ↔
      LookupTraceOver schema ((IOTrace.Answers.of select).on (Acquires schema)) uids k w out w' :=
  ⟨lookupTrace_into into_on, lookupTrace_back back_on⟩

/-- Every equation of `select` that `ClosureTrace` holds, directly or through the predicates it is built from, is on
    a command of `Acquires`: `ClosureTrace` over the boundary holds exactly when `ClosureTraceOver` holds over the
    relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires` and
    `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No
    premise. -/
theorem ClosureTrace.acquires {schema : Authz.Schema} {select : Select}
    {pending : Known → List EntityUID} {fuel : Nat} {k out : Known} {w w' : Void IO.RealWorld} :
    ClosureTrace schema select pending fuel k w out w' ↔
      ClosureTraceOver schema ((IOTrace.Answers.of select).on (Acquires schema)) pending fuel k w out w' :=
  ⟨closureTrace_into into_on, closureTrace_back back_on⟩

/-- Every equation of `select` that `FilterTrace` holds is on a command of `Acquires`: `FilterTrace` over the
    boundary holds exactly when `FilterTraceOver` holds over the relation that relates a command, an IO state and an
    outcome exactly when the command is one of `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem FilterTrace.acquires {schema : Authz.Schema} {select : Select}
    {tfs : List (Table × List Filter)} {k out : Known} {w w' : Void IO.RealWorld} :
    FilterTrace schema select tfs k w out w' ↔
      FilterTraceOver schema ((IOTrace.Answers.of select).on (Acquires schema)) tfs k w out w' :=
  ⟨filterTrace_into into_on, filterTrace_back back_on⟩

/-- Every equation of `select` that `ReferenceTrace` holds, directly or through the predicates it is built from, is
    on a command of `Acquires`: `ReferenceTrace` over the boundary holds exactly when `ReferenceTraceOver` holds
    over the relation that relates a command, an IO state and an outcome exactly when the command is one of
    `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem ReferenceTrace.acquires {schema : Authz.Schema} {select : Select}
    {uids : List (Option EntityUID)} {k out : Known} {w w' : Void IO.RealWorld} :
    ReferenceTrace schema select uids k w out w' ↔
      ReferenceTraceOver schema ((IOTrace.Answers.of select).on (Acquires schema)) uids k w out w' :=
  ⟨referenceTrace_into into_on, referenceTrace_back back_on⟩

/-- Every equation of `select` that `CascadeReferencesTrace` holds, directly or through the predicates it is built
    from, is on a command of `Acquires`: `CascadeReferencesTrace` over the boundary holds exactly when
    `CascadeReferencesTraceOver` holds over the relation that relates a command, an IO state and an outcome exactly
    when the command is one of `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem CascadeReferencesTrace.acquires {schema : Authz.Schema} {select : Select}
    {uid : EntityUID} {rs : List Reference} {s out : Known × List (Table × Key)} {w w' : Void IO.RealWorld} :
    CascadeReferencesTrace schema select uid rs s w out w' ↔
      CascadeReferencesTraceOver schema ((IOTrace.Answers.of select).on (Acquires schema)) uid rs s w out w' :=
  ⟨cascadeReferencesTrace_into into_on, cascadeReferencesTrace_back back_on⟩

/-- Every equation of `select` that `CascadeFrontierTrace` holds, directly or through the predicates it is built
    from, is on a command of `Acquires`: `CascadeFrontierTrace` over the boundary holds exactly when
    `CascadeFrontierTraceOver` holds over the relation that relates a command, an IO state and an outcome exactly
    when the command is one of `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem CascadeFrontierTrace.acquires {schema : Authz.Schema} {select : Select}
    {entries : List (Table × Key)} {s out : Known × List (Table × Key)} {w w' : Void IO.RealWorld} :
    CascadeFrontierTrace schema select entries s w out w' ↔
      CascadeFrontierTraceOver schema ((IOTrace.Answers.of select).on (Acquires schema)) entries s w out w' :=
  ⟨cascadeFrontierTrace_into into_on, cascadeFrontierTrace_back back_on⟩

/-- Every equation of `select` that `CascadeTrace` holds, directly or through the predicates it is built from, is on
    a command of `Acquires`: `CascadeTrace` over the boundary holds exactly when `CascadeTraceOver` holds over the
    relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires` and
    `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No
    premise. -/
theorem CascadeTrace.acquires {schema : Authz.Schema} {select : Select}
    {fuel : Nat} {k out : Known} {frontier : List (Table × Key)} {w w' : Void IO.RealWorld} :
    CascadeTrace schema select fuel k frontier w out w' ↔
      CascadeTraceOver schema ((IOTrace.Answers.of select).on (Acquires schema)) fuel k frontier w out w' :=
  ⟨cascadeTrace_into into_on, cascadeTrace_back back_on⟩

/-- Every equation of `select` that `DeletePlanTrace` holds, directly or through the predicates it is built from, is
    on a command of `Acquires`: `DeletePlanTrace` over the boundary holds exactly when `DeletePlanTraceOver` holds
    over the relation that relates a command, an IO state and an outcome exactly when the command is one of
    `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem DeletePlanTrace.acquires {schema : Authz.Schema} {select : Select}
    {principal : Principal} {generated : Generated} {level : Nat} {entries : List (EntityUID × Table × Key)}
    {k out : Known} {w w' : Void IO.RealWorld} :
    DeletePlanTrace schema select principal generated level entries k w out w' ↔
      DeletePlanTraceOver schema ((IOTrace.Answers.of select).on (Acquires schema))
        principal generated level entries k w out w' :=
  ⟨deletePlanTrace_into into_on, deletePlanTrace_back back_on⟩

/-- Every equation of `select` that `LoadTrace` holds, directly or through the predicates it is built from, is on a
    command of `Acquires`: `LoadTrace` over the boundary holds exactly when `LoadTraceOver` holds over the relation
    that relates a command, an IO state and an outcome exactly when the command is one of `Acquires` and `select`
    returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem LoadTrace.acquires {schema : Authz.Schema} {policies : Policies} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID} {key : Key} {values : Row}
    {query : ListQuery} {out : Known} {w w' : Void IO.RealWorld} :
    LoadTrace schema policies select principal generated action key values query w out w' ↔
      LoadTraceOver schema policies ((IOTrace.Answers.of select).on (Acquires schema))
        principal generated action key values query w out w' :=
  ⟨loadTrace_into into_on, loadTrace_back back_on⟩

/-- Every equation of `select` that `LoadTableFailed` holds is on a command of `Acquires`: `LoadTableFailed` over
    the boundary holds exactly when `LoadTableFailedOver` holds over the relation that relates a command, an IO
    state and an outcome exactly when the command is one of `Acquires` and `select` returns that outcome for it from
    that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem LoadTableFailed.acquires {schema : Authz.Schema} {select : Select}
    {k : Known} {table : Table} {filters : List Filter} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LoadTableFailed schema select k table filters w e w' ↔
      LoadTableFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) k table filters w e w' :=
  ⟨loadTableFailed_into into_on, loadTableFailed_back back_on⟩

/-- Every equation of `select` that `MembershipsFailed` holds, directly or through the predicates it is built from,
    is on a command of `Acquires`: `MembershipsFailed` over the boundary holds exactly when `MembershipsFailedOver`
    holds over the relation that relates a command, an IO state and an outcome exactly when the command is one of
    `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem MembershipsFailed.acquires {schema : Authz.Schema} {select : Select}
    {uid : EntityUID} {ms : List Nyxis.Materials.Membership} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    MembershipsFailed schema select uid ms k w e w' ↔
      MembershipsFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) uid ms k w e w' :=
  ⟨membershipsFailed_into into_on, membershipsFailed_back back_on⟩

/-- Every equation of `select` that `PointReadFailed` holds is on a command of `Acquires`: `PointReadFailed` over
    the boundary holds exactly when `PointReadFailedOver` holds over the relation that relates a command, an IO
    state and an outcome exactly when the command is one of `Acquires` and `select` returns that outcome for it from
    that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem PointReadFailed.acquires {schema : Authz.Schema} {select : Select}
    {uid : EntityUID} {e : IO.Error} {w w' : Void IO.RealWorld} :
    PointReadFailed schema select uid w e w' ↔
      PointReadFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) uid w e w' :=
  ⟨pointReadFailed_into into_on, pointReadFailed_back back_on⟩

/-- Every equation of `select` that `LookupFailed` holds, directly or through the predicates it is built from, is on
    a command of `Acquires`: `LookupFailed` over the boundary holds exactly when `LookupFailedOver` holds over the
    relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires` and
    `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No
    premise. -/
theorem LookupFailed.acquires {schema : Authz.Schema} {select : Select}
    {k : Known} {uid : EntityUID} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LookupFailed schema select k uid w e w' ↔
      LookupFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) k uid w e w' :=
  ⟨lookupFailed_into into_on, lookupFailed_back back_on⟩

/-- Every equation of `select` that `LookupsFailed` holds, directly or through the predicates it is built from, is
    on a command of `Acquires`: `LookupsFailed` over the boundary holds exactly when `LookupsFailedOver` holds over
    the relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires`
    and `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`).
    No premise. -/
theorem LookupsFailed.acquires {schema : Authz.Schema} {select : Select}
    {uids : List EntityUID} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LookupsFailed schema select uids k w e w' ↔
      LookupsFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) uids k w e w' :=
  ⟨lookupsFailed_into into_on, lookupsFailed_back back_on⟩

/-- Every equation of `select` that `FiltersFailed` holds, directly or through the predicates it is built from, is
    on a command of `Acquires`: `FiltersFailed` over the boundary holds exactly when `FiltersFailedOver` holds over
    the relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires`
    and `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`).
    No premise. -/
theorem FiltersFailed.acquires {schema : Authz.Schema} {select : Select}
    {tfs : List (Table × List Filter)} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    FiltersFailed schema select tfs k w e w' ↔
      FiltersFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) tfs k w e w' :=
  ⟨filtersFailed_into into_on, filtersFailed_back back_on⟩

/-- Every equation of `select` that `ReferencesFailed` holds, directly or through the predicates it is built from,
    is on a command of `Acquires`: `ReferencesFailed` over the boundary holds exactly when `ReferencesFailedOver`
    holds over the relation that relates a command, an IO state and an outcome exactly when the command is one of
    `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem ReferencesFailed.acquires {schema : Authz.Schema} {select : Select}
    {uids : List (Option EntityUID)} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    ReferencesFailed schema select uids k w e w' ↔
      ReferencesFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) uids k w e w' :=
  ⟨referencesFailed_into into_on, referencesFailed_back back_on⟩

/-- Every equation of `select` that `ClosureFailed` holds, directly or through the predicates it is built from, is
    on a command of `Acquires`: `ClosureFailed` over the boundary holds exactly when `ClosureFailedOver` holds over
    the relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires`
    and `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`).
    No premise. -/
theorem ClosureFailed.acquires {schema : Authz.Schema} {select : Select}
    {pending : Known → List EntityUID} {fuel : Nat} {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    ClosureFailed schema select pending fuel k w e w' ↔
      ClosureFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) pending fuel k w e w' :=
  ⟨closureFailed_into into_on, closureFailed_back back_on⟩

/-- Every equation of `select` that `DeletePlanFailed` holds, directly or through the predicates it is built from,
    is on a command of `Acquires`: `DeletePlanFailed` over the boundary holds exactly when `DeletePlanFailedOver`
    holds over the relation that relates a command, an IO state and an outcome exactly when the command is one of
    `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem DeletePlanFailed.acquires {schema : Authz.Schema} {select : Select}
    {principal : Principal} {generated : Generated} {level : Nat} {entries : List (EntityUID × Table × Key)}
    {k : Known} {e : IO.Error} {w w' : Void IO.RealWorld} :
    DeletePlanFailed schema select principal generated level entries k w e w' ↔
      DeletePlanFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema))
        principal generated level entries k w e w' :=
  ⟨deletePlanFailed_into into_on, deletePlanFailed_back back_on⟩

/-- Every equation of `select` that `CascadeReferencesFailed` holds, directly or through the predicates it is built
    from, is on a command of `Acquires`: `CascadeReferencesFailed` over the boundary holds exactly when
    `CascadeReferencesFailedOver` holds over the relation that relates a command, an IO state and an outcome exactly
    when the command is one of `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem CascadeReferencesFailed.acquires {schema : Authz.Schema} {select : Select}
    {uid : EntityUID} {rs : List Reference} {s : Known × List (Table × Key)} {e : IO.Error}
    {w w' : Void IO.RealWorld} :
    CascadeReferencesFailed schema select uid rs s w e w' ↔
      CascadeReferencesFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) uid rs s w e w' :=
  ⟨cascadeReferencesFailed_into into_on, cascadeReferencesFailed_back back_on⟩

/-- Every equation of `select` that `CascadeFrontierFailed` holds, directly or through the predicates it is built
    from, is on a command of `Acquires`: `CascadeFrontierFailed` over the boundary holds exactly when
    `CascadeFrontierFailedOver` holds over the relation that relates a command, an IO state and an outcome exactly
    when the command is one of `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem CascadeFrontierFailed.acquires {schema : Authz.Schema} {select : Select}
    {entries : List (Table × Key)} {s : Known × List (Table × Key)} {e : IO.Error} {w w' : Void IO.RealWorld} :
    CascadeFrontierFailed schema select entries s w e w' ↔
      CascadeFrontierFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) entries s w e w' :=
  ⟨cascadeFrontierFailed_into into_on, cascadeFrontierFailed_back back_on⟩

/-- Every equation of `select` that `CascadeFailed` holds, directly or through the predicates it is built from, is
    on a command of `Acquires`: `CascadeFailed` over the boundary holds exactly when `CascadeFailedOver` holds over
    the relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires`
    and `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`).
    No premise. -/
theorem CascadeFailed.acquires {schema : Authz.Schema} {select : Select}
    {fuel : Nat} {k : Known} {frontier : List (Table × Key)} {e : IO.Error} {w w' : Void IO.RealWorld} :
    CascadeFailed schema select fuel k frontier w e w' ↔
      CascadeFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) fuel k frontier w e w' :=
  ⟨cascadeFailed_into into_on, cascadeFailed_back back_on⟩

/-- Every equation of `select` that `IntegrityDone` holds, directly or through the predicates it is built from, is
    on a command of `Acquires`: `IntegrityDone` over the boundary holds exactly when `IntegrityDoneOver` holds over
    the relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires`
    and `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`).
    No premise. -/
theorem IntegrityDone.acquires {schema : Authz.Schema} {select : Select}
    {k out : Known} {op : Operation} {w w' : Void IO.RealWorld} :
    IntegrityDone schema select k op w out w' ↔
      IntegrityDoneOver schema ((IOTrace.Answers.of select).on (Acquires schema)) k op w out w' :=
  ⟨integrityDone_into into_on, integrityDone_back back_on⟩

/-- Every equation of `select` that `IntegrityFailed` holds, directly or through the predicates it is built from, is
    on a command of `Acquires`: `IntegrityFailed` over the boundary holds exactly when `IntegrityFailedOver` holds
    over the relation that relates a command, an IO state and an outcome exactly when the command is one of
    `Acquires` and `select` returns that outcome for it from that state
    (`(IOTrace.Answers.of select).on (Acquires schema)`). No premise. -/
theorem IntegrityFailed.acquires {schema : Authz.Schema} {select : Select}
    {k : Known} {op : Operation} {e : IO.Error} {w w' : Void IO.RealWorld} :
    IntegrityFailed schema select k op w e w' ↔
      IntegrityFailedOver schema ((IOTrace.Answers.of select).on (Acquires schema)) k op w e w' :=
  ⟨integrityFailed_into into_on, integrityFailed_back back_on⟩

/-- Every equation of `select` that `LoadFailed` holds, directly or through the predicates it is built from, is on a
    command of `Acquires`: `LoadFailed` over the boundary holds exactly when `LoadFailedOver` holds over the
    relation that relates a command, an IO state and an outcome exactly when the command is one of `Acquires` and
    `select` returns that outcome for it from that state (`(IOTrace.Answers.of select).on (Acquires schema)`). No
    premise. -/
theorem LoadFailed.acquires {schema : Authz.Schema} {policies : Policies} {select : Select}
    {principal : Principal} {generated : Generated} {action : EntityUID} {key : Key} {values : Row}
    {query : ListQuery} {e : IO.Error} {w w' : Void IO.RealWorld} :
    LoadFailed schema policies select principal generated action key values query w e w' ↔
      LoadFailedOver schema policies ((IOTrace.Answers.of select).on (Acquires schema))
        principal generated action key values query w e w' :=
  ⟨loadFailed_into into_on, loadFailed_back back_on⟩

/-- The actual `load` returns exactly when `LoadTraceOver` holds over the boundary's own equations restricted to the
    commands of `Acquires`: `load_ok_iff` followed by `LoadTrace.acquires`. No premise. -/
theorem load_ok_iff_acquires (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) (w w' : Void IO.RealWorld) (out : Known) :
    load schema policies select principal generated action key values query w = .ok out w' ↔
      LoadTraceOver schema policies ((IOTrace.Answers.of select).on (Acquires schema))
        principal generated action key values query w out w' :=
  (load_ok_iff schema policies select principal generated action key values query w w' out).trans LoadTrace.acquires

/-- The actual `load` ends with an error exactly when `LoadFailedOver` holds over the boundary's own equations
    restricted to the commands of `Acquires`: `load_error_iff_failed` followed by `LoadFailed.acquires`. No
    premise. -/
theorem load_error_iff_acquires (schema : Authz.Schema) (policies : Policies) (select : Select)
    (principal : Principal) (generated : Generated) (action : EntityUID)
    (key : Key) (values : Row) (query : ListQuery) (w w' : Void IO.RealWorld) (e : IO.Error) :
    load schema policies select principal generated action key values query w = .error e w' ↔
      LoadFailedOver schema policies ((IOTrace.Answers.of select).on (Acquires schema))
        principal generated action key values query w e w' :=
  (load_error_iff_failed schema policies select principal generated action key values query w w' e).trans
    LoadFailed.acquires

end Nyxis.Internal.PostgresMaterials
