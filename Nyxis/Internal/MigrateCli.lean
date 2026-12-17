import Nyxis.Internal.Migrate

/-! The operator's command for a database's applied sources (Assumption 1 for the code; Assumption 3 for which sources
are applied when). It is an explicit execution separate from HTTP: it is not linked into any server.

`nyxisMigrate <mode> <schema file> <policies file>` with the database `NYXIS_DATABASE_URL`, where the two files are the
approved Cedar sources exactly as approved:

- `init` — `Migrate.initializeDatabase` (a new database only),
- `review` — `Migrate.review` (shows each change as additive or destructive; its one transaction's body is
  `SET TRANSACTION READ ONLY` and a read, `Migrate.review_success`, `Migrate.review_ok_iff`),
- `migrate` — `Migrate.migrate` (`migrate … --destructive` allows destructive changes),
- `adopt` — `Migrate.adoptDatabase` (a database with the tables but no applied history; it reads the names of the
  tables first, in a READ ONLY transaction of its own, `Migrate.readTables`, and its transaction locks them before its
  first read).

A run with exit code 0 prints `nyxis migrate: `, the mode's word, `: ` and the reported text on standard output
(`run_zero`); the printed text holds no line break exactly when the reported text holds none (`run_zero_line`,
`outputLine_unbroken_iff`). The fixed texts of `init` and `adopt` hold none, and the report of `review` or `migrate`
holds none exactly when the texts it copies (a rejection reason, table ids, column names, stored defaults) hold none
(`action_success`, `action_line`, `describeReview_unbroken_iff`, `describeOutcome_unbroken_iff`); those copied texts
are not restricted, as for a failure below. A failure prints a text starting with
`nyxis migrate failed: ` on standard error and exits 1 (a statement handed to libpq that failed, or a failed
connection, writes the fixed line of `Log` before it: `Postgres.exec_error`, `Postgres.connect_error`); rejected
arguments print the usage line
instead (`main_code`), and a missing or invalid environment variable and an unreadable file print one of the fixed
lines of `run_two`; these three exit 2, and none of the five fixed texts holds a line break
(`fixedRefusals_unbroken`, `main_two_line`). What the text of a failure with exit code 1 holds after the mode's word is
`run_one_text`: one of the fixed texts of `fixedErrors`, or one of four texts built by pure functions from the two
sources, applied sources that some connection read from the history and, for a rejected adoption, two descriptions
that some connection read from the catalog (`ErrorText`, which does not tie that connection to this run: where this
run stopped is `run_one_stopped`). The connection string, the values of the rows of the application's tables and
what libpq or PostgreSQL said in an error are not among what those texts are computed from. The text of a failure
handed to `IO.eprintln` (which ends it with a line feed) is one line — holds no line feed and no carriage return —
exactly when the error's text is (`run_one_line`, `errorLine_unbroken_iff`). A fixed text is (`fixedErrors_unbroken`),
and a built text is exactly when the texts it copies are: the error of `Migrate.plan`, the table ids and column names
of the destructive changes, the id of the table whose rows were checked, the items of the two catalog descriptions
that differ (`rejected_unbroken_iff`, `designation_unbroken_iff`, `rowCheck_unbroken_iff`, `adoption_unbroken_iff`).
Those copied texts are strings that their types do not restrict, and no theorem here restricts their characters; so
no theorem says that the text of a failure is one line for every input.

Proved here, for the actual functions: which argument lists are accepted and that only the explicit four-argument form
allows destructive changes (`parse_some`, `parse_destructive`); and that a run ending with exit code 0 read the
environment variable and the two files, ran exactly the one operation of the mode on those texts and printed its line
(`main_zero`, `run_zero`, `action_success`, `readSource_some`); that a returned run ends with exit code 0, 1 or 2
(`run_codes`, `main_code`), that exit code 2 attempted nothing on the database (`run_two`, `refuse_success`,
`readSource_none`) and that exit code 1 is a failed `action` after the same reads (`run_one`); and that a run with exit
code 0 whose arguments are not the four-argument form is one whose plan statements were all additive when it
applied a migration
(`main_not_destructive`, `run_additive`). Unproved: what the operating system returns for the variable and the files,
and what the printed lines say beyond the definitions and the statements above about line breaks and about the text
of a failure.
`run_one_stopped` lists every way a run with exit code 1 can have stopped; the section of the converses states them
(among them `parse_iff`, `run_zero_iff`, `run_one_iff`, `run_two_iff`, `main_code_iff`, `run_error_iff`,
`main_error_iff`, and `action_stopped_iff` / `run_one_stopped_iff`).
The last section writes `OperationFailed`, `ErrorText` and `Migrate.AdditiveRun` a second time over the relation
`Postgres.issued` of the connection restricted to a set of statements, which says on which statements the equations
are, not that they were issued (`run_one_iff_listed`, `run_one_text_listed`, `run_additive_listed`).
A run that ends with an exception is always a failed print, after the steps of a run that returns (`run_error`,
`main_error`, `refuse_error`, `readSource_ne_error`, `action_error`). -/
namespace Nyxis.Internal.MigrateCli
open Nyxis.Internal

def describeReview : Migrate.Review → String
  | .upToDate v => s!"up to date at version {v}"
  | .changes v cs => s!"from version {v}: " ++ Migrate.summary cs
  | .rejected v reason => s!"from version {v}: rejected: {reason}"

def describeOutcome : Migrate.Outcome → String
  | .upToDate v => s!"up to date at version {v}"
  | .applied v [] => s!"applied version {v} (no table changes)"
  | .applied v cs => s!"applied version {v}: " ++ "; ".intercalate (cs.map Migrate.Change.describe)

def usage : String :=
  "usage: nyxisMigrate init|review|adopt|migrate <schema file> <policies file> | migrate <schema file> <policies file> --destructive"

/-- The four modes of the command. -/
inductive Mode where
  | init | review | adopt | migrate
  deriving DecidableEq, Repr

/-- The word of a mode on the command line and in the printed lines. -/
def Mode.name : Mode → String
  | .init => "init"
  | .review => "review"
  | .adopt => "adopt"
  | .migrate => "migrate"

def Mode.parse (word : String) : Option Mode :=
  if word == "init" then some .init
  else if word == "review" then some .review
  else if word == "adopt" then some .adopt
  else if word == "migrate" then some .migrate
  else none

/-- What the arguments ask for. -/
structure Invocation where
  mode : Mode
  schemaPath : String
  policiesPath : String
  destructive : Bool

/-- The accepted argument lists: a mode and the two files, or `migrate`, the two files and `--destructive`. Pure. -/
def parse : List String → Option Invocation
  | [mode, s, p] => (Mode.parse mode).map fun m => ⟨m, s, p, false⟩
  | [mode, s, p, flag] => if mode == "migrate" && flag == "--destructive" then some ⟨.migrate, s, p, true⟩ else none
  | _ => none

/-- A mode that was read is the mode whose word was given. -/
theorem Mode.parse_some (word : String) (mode : Mode) (h : Mode.parse word = some mode) : word = mode.name := by
  unfold Mode.parse at h
  by_cases h1 : (word == "init") = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; exact eq_of_beq h1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (word == "review") = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; exact eq_of_beq h2
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (word == "adopt") = true
      · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h; exact eq_of_beq h3
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h4 : (word == "migrate") = true
        · simp only [h4, ↓reduceIte, Option.some.injEq] at h; subst h; exact eq_of_beq h4
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- The arguments of an accepted invocation, for the actual pure `parse`: either exactly the mode's word and the two
    paths, and then destructive changes are not allowed; or exactly `migrate`, the two paths and `--destructive`, and
    then the mode is `migrate`. No other argument list is accepted. -/
theorem parse_some (args : List String) (inv : Invocation) (h : parse args = some inv) :
    (args = [inv.mode.name, inv.schemaPath, inv.policiesPath] ∧ inv.destructive = false) ∨
      (args = ["migrate", inv.schemaPath, inv.policiesPath, "--destructive"] ∧ inv.mode = .migrate ∧
        inv.destructive = true) := by
  unfold parse at h
  split at h
  · rename_i word s p
    cases hm : Mode.parse word with
    | none => simp only [hm, Option.map_none, reduceCtorEq] at h
    | some m =>
      simp only [hm, Option.map_some, Option.some.injEq] at h
      subst h
      exact .inl ⟨by rw [Mode.parse_some word m hm], rfl⟩
  · rename_i word s p flag
    by_cases hc : (word == "migrate" && flag == "--destructive") = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact .inr ⟨by rw [hc.1, hc.2], rfl, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · cases h

/-- Destructive changes are allowed only by the explicit four-argument form. -/
theorem parse_destructive (args : List String) (inv : Invocation) (h : parse args = some inv)
    (hd : inv.destructive = true) :
    args = ["migrate", inv.schemaPath, inv.policiesPath, "--destructive"] ∧ inv.mode = .migrate := by
  rcases parse_some args inv h with ⟨_, hf⟩ | ⟨ha, hm, _⟩
  · rw [hf] at hd; cases hd
  · exact ⟨ha, hm⟩

/-- The text of a file, or `none` when it cannot be read. -/
def readSource (path : String) : IO (Option String) := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .ok text => return some text
  | .error _ => return none

/-- The one operation of a mode and the line it reports. Only `migrate` receives `destructive`. -/
def action (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool) : IO String :=
  match mode with
  | .init => do Migrate.initializeDatabase conninfo sources; pure "initialized version 1"
  | .review => describeReview <$> Migrate.review conninfo sources
  | .adopt => do Migrate.adoptDatabase conninfo sources; pure "adopted as version 1"
  | .migrate => describeOutcome <$> Migrate.migrate conninfo sources (destructive := destructive)

/-- Prints the message on standard error and returns exit code 2 (nothing was attempted on the database). -/
def refuse (message : String) : IO UInt32 := do
  IO.eprintln message; return 2

def run (inv : Invocation) : IO UInt32 := do
  let some conninfo ← IO.getEnv "NYXIS_DATABASE_URL" | refuse "nyxis migrate failed: NYXIS_DATABASE_URL is required"
  if conninfo.trimAscii.isEmpty || conninfo.contains '\x00' then
    refuse "nyxis migrate failed: NYXIS_DATABASE_URL is invalid"
  else
    let some schema ← readSource inv.schemaPath | refuse "nyxis migrate failed: the schema file cannot be read"
    let some policies ← readSource inv.policiesPath | refuse "nyxis migrate failed: the policies file cannot be read"
    match ← (action inv.mode conninfo ⟨schema, policies⟩ inv.destructive).toBaseIO with
    | .ok line => IO.println s!"nyxis migrate: {inv.mode.name}: {line}"; return 0
    | .error e => IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}"; return 1

def main (args : List String) : IO UInt32 :=
  match parse args with
  | none => refuse usage
  | some inv => run inv

private theorem toBaseIO_ok {α : Type} (x : IO α) (w w' : Void IO.RealWorld) (r : Except IO.Error α)
    (h : (x.toBaseIO : IO (Except IO.Error α)) w = .ok r w') :
    (∃ a, r = .ok a ∧ x w = .ok a w') ∨ (∃ e, r = .error e ∧ x w = .error e w') := by
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO] at h
  cases hx : x w with
  | ok a wa => rw [hx] at h; cases h; exact .inl ⟨a, rfl, rfl⟩
  | error e wa => rw [hx] at h; cases h; exact .inr ⟨e, rfl, rfl⟩

private theorem refuse_code (message : String) (w w' : Void IO.RealWorld) (code : UInt32)
    (h : refuse message w = .ok code w') : code = 2 := by
  unfold refuse at h
  obtain ⟨_, wm, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases h
  rfl

/-- If the actual `readSource` returns a text, the read of that file returned exactly that text. -/
theorem readSource_some (path : String) (w w' : Void IO.RealWorld) (text : String)
    (h : readSource path w = .ok (some text) w') : IO.FS.readFile path w = .ok text w' := by
  unfold readSource at h
  obtain ⟨r, wm, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  rcases toBaseIO_ok _ _ _ _ hr with ⟨a, rfl, hx⟩ | ⟨e, rfl, _⟩
  · cases h; exact hx
  · cases h

/-- If the actual `action` returns a line, exactly the one operation of the mode returned normally, from the same state
    to the same state, with the given connection string and sources, and the line is the fixed text or the description
    of what that operation returned. Only `migrate` was given `destructive`. -/
theorem action_success (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool)
    (w w' : Void IO.RealWorld) (line : String) (h : action mode conninfo sources destructive w = .ok line w') :
    (mode = .init ∧ Migrate.initializeDatabase conninfo sources w = .ok () w' ∧ line = "initialized version 1") ∨
    (mode = .review ∧ ∃ r, Migrate.review conninfo sources w = .ok r w' ∧ line = describeReview r) ∨
    (mode = .adopt ∧ Migrate.adoptDatabase conninfo sources w = .ok () w' ∧ line = "adopted as version 1") ∨
    (mode = .migrate ∧ ∃ o, Migrate.migrate conninfo sources (destructive := destructive) w = .ok o w' ∧
      line = describeOutcome o) := by
  cases mode with
  | init =>
    obtain ⟨u, wm, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases h; cases u
    exact .inl ⟨rfl, hx, rfl⟩
  | review =>
    obtain ⟨r, wm, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases h
    exact .inr (.inl ⟨rfl, r, hx, rfl⟩)
  | adopt =>
    obtain ⟨u, wm, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases h; cases u
    exact .inr (.inr (.inl ⟨rfl, hx, rfl⟩))
  | migrate =>
    obtain ⟨o, wm, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases h
    exact .inr (.inr (.inr ⟨rfl, o, hx, rfl⟩))

/-- If the actual `run` ends with exit code 0: `NYXIS_DATABASE_URL` was read once, was present, not blank and without
    NUL; then the schema file and then the policies file were read; then the `action` of the invocation's mode returned
    a line for exactly that connection string, those two texts and the invocation's `destructive`; and the last step
    printed the line. Nothing else ran between these steps (each starts from the state the one before left). -/
theorem run_zero (inv : Invocation) (w w' : Void IO.RealWorld) (h : run inv w = .ok 0 w') :
    ∃ conninfo schema policies line w₁ w₂ w₃ w₄,
      (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
      IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
      IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
      action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .ok line w₄ ∧
      IO.println s!"nyxis migrate: {inv.mode.name}: {line}" w₄ = .ok () w' := by
  unfold run at h
  obtain ⟨o, w₁, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases o with
  | none => exact absurd (refuse_code _ _ _ _ h) (by decide)
  | some conninfo =>
    dsimp only at h
    split at h
    · exact absurd (refuse_code _ _ _ _ h) (by decide)
    · rename_i hv
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv
      obtain ⟨os, w₂, hs, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases os with
      | none => exact absurd (refuse_code _ _ _ _ h) (by decide)
      | some schema =>
        dsimp only at h
        obtain ⟨op, w₃, hp, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
        cases op with
        | none => exact absurd (refuse_code _ _ _ _ h) (by decide)
        | some policies =>
          dsimp only at h
          obtain ⟨r, w₄, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
          rcases toBaseIO_ok _ _ _ _ hr with ⟨line, rfl, hx⟩ | ⟨e, rfl, _⟩
          · dsimp only at h
            obtain ⟨u, w₅, hl, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            cases h; cases u
            exact ⟨conninfo, schema, policies, line, w₁, w₂, w₃, w₄, hg, hv.1, hv.2,
              readSource_some _ _ _ _ hs, readSource_some _ _ _ _ hp, hx, hl⟩
          · dsimp only at h
            obtain ⟨u, w₅, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            cases h

/-- If the actual `main` ends with exit code 0, the arguments were an accepted invocation (`parse`) and its `run` ended
    with exit code 0 from the same state to the same state: nothing ran before it. -/
theorem main_zero (args : List String) (w w' : Void IO.RealWorld) (h : main args w = .ok 0 w') :
    ∃ inv, parse args = some inv ∧ run inv w = .ok 0 w' := by
  unfold main at h
  cases hp : parse args with
  | none => simp only [hp] at h; exact absurd (refuse_code _ _ _ _ h) (by decide)
  | some inv => simp only [hp] at h; exact ⟨inv, rfl, h⟩

/-- A returned `refuse` printed exactly its message on standard error, and its exit code is 2. -/
theorem refuse_success (message : String) (w w' : Void IO.RealWorld) (code : UInt32)
    (h : refuse message w = .ok code w') : code = 2 ∧ IO.eprintln message w = .ok () w' := by
  unfold refuse at h
  obtain ⟨u, wm, he, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases h; cases u
  exact ⟨rfl, he⟩

/-- If the actual `readSource` returns `none`, the read of that file failed. -/
theorem readSource_none (path : String) (w w' : Void IO.RealWorld) (h : readSource path w = .ok none w') :
    ∃ e, IO.FS.readFile path w = .error e w' := by
  unfold readSource at h
  obtain ⟨r, wm, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  rcases toBaseIO_ok _ _ _ _ hr with ⟨a, rfl, _⟩ | ⟨e, rfl, hx⟩
  · cases h
  · cases h; exact ⟨e, hx⟩

/-- If the actual `main` returns an exit code: either `parse` rejected the arguments, the code is 2 and the only step
    was printing the usage line on standard error; or `parse` accepted them and the actual `run` of that invocation
    returned that code from the same state to the same state. -/
theorem main_code (args : List String) (w w' : Void IO.RealWorld) (code : UInt32) (h : main args w = .ok code w') :
    (parse args = none ∧ code = 2 ∧ IO.eprintln usage w = .ok () w') ∨
      ∃ inv, parse args = some inv ∧ run inv w = .ok code w' := by
  unfold main at h
  cases hp : parse args with
  | none => simp only [hp] at h; exact .inl ⟨rfl, refuse_success _ _ _ _ h⟩
  | some inv => simp only [hp] at h; exact .inr ⟨inv, rfl, h⟩

/-- If the actual `run` ends with exit code 2, no operation on the database was attempted: the whole run, from its
    first state to its last, was the read of `NYXIS_DATABASE_URL`, then possibly the reads of the two files, then one
    line on standard error. Either the variable was absent; or it was blank or held NUL; or the schema file could not
    be read; or the schema file was read and the policies file could not be read. -/
theorem run_two (inv : Invocation) (w w' : Void IO.RealWorld) (h : run inv w = .ok 2 w') :
    (∃ w₁, (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok none w₁ ∧
      IO.eprintln "nyxis migrate failed: NYXIS_DATABASE_URL is required" w₁ = .ok () w') ∨
    ∃ conninfo w₁, (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      (((conninfo.trimAscii.isEmpty = true ∨ conninfo.contains '\x00' = true) ∧
          IO.eprintln "nyxis migrate failed: NYXIS_DATABASE_URL is invalid" w₁ = .ok () w') ∨
        (∃ e w₂, IO.FS.readFile inv.schemaPath w₁ = .error e w₂ ∧
          IO.eprintln "nyxis migrate failed: the schema file cannot be read" w₂ = .ok () w') ∨
        ∃ schema e w₂ w₃, IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
          IO.FS.readFile inv.policiesPath w₂ = .error e w₃ ∧
          IO.eprintln "nyxis migrate failed: the policies file cannot be read" w₃ = .ok () w') := by
  unfold run at h
  obtain ⟨o, w₁, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases o with
  | none => exact .inl ⟨w₁, hg, (refuse_success _ _ _ _ h).2⟩
  | some conninfo =>
    refine .inr ⟨conninfo, w₁, hg, ?_⟩
    dsimp only at h
    split at h
    · rename_i hv
      exact .inl ⟨by simpa only [Bool.or_eq_true] using hv, (refuse_success _ _ _ _ h).2⟩
    · obtain ⟨os, w₂, hs, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases os with
      | none =>
        obtain ⟨e, he⟩ := readSource_none _ _ _ hs
        exact .inr (.inl ⟨e, w₂, he, (refuse_success _ _ _ _ h).2⟩)
      | some schema =>
        dsimp only at h
        obtain ⟨op, w₃, hp, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
        cases op with
        | none =>
          obtain ⟨e, he⟩ := readSource_none _ _ _ hp
          exact .inr (.inr ⟨schema, e, w₂, w₃, readSource_some _ _ _ _ hs, he, (refuse_success _ _ _ _ h).2⟩)
        | some policies =>
          dsimp only at h
          obtain ⟨r, w₄, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
          rcases toBaseIO_ok _ _ _ _ hr with ⟨line, rfl, _⟩ | ⟨e, rfl, _⟩
          · dsimp only at h
            obtain ⟨u, w₅, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            cases h
          · dsimp only at h
            obtain ⟨u, w₅, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            cases h

/-- If the actual `run` ends with exit code 1: the variable and the two files were read as in `run_zero`; then the
    `action` of the invocation's mode failed with an error, for exactly that connection string, those two texts and the
    invocation's `destructive`; and the last step printed that error's text on standard error. -/
theorem run_one (inv : Invocation) (w w' : Void IO.RealWorld) (h : run inv w = .ok 1 w') :
    ∃ conninfo schema policies e w₁ w₂ w₃ w₄,
      (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
      IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
      IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
      action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .error e w₄ ∧
      IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' := by
  unfold run at h
  obtain ⟨o, w₁, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases o with
  | none => exact absurd (refuse_code _ _ _ _ h) (by decide)
  | some conninfo =>
    dsimp only at h
    split at h
    · exact absurd (refuse_code _ _ _ _ h) (by decide)
    · rename_i hv
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv
      obtain ⟨os, w₂, hs, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases os with
      | none => exact absurd (refuse_code _ _ _ _ h) (by decide)
      | some schema =>
        dsimp only at h
        obtain ⟨op, w₃, hp, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
        cases op with
        | none => exact absurd (refuse_code _ _ _ _ h) (by decide)
        | some policies =>
          dsimp only at h
          obtain ⟨r, w₄, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
          rcases toBaseIO_ok _ _ _ _ hr with ⟨line, rfl, _⟩ | ⟨e, rfl, hx⟩
          · dsimp only at h
            obtain ⟨u, w₅, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            cases h
          · dsimp only at h
            obtain ⟨u, w₅, hl, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            cases h; cases u
            exact ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, hv.1, hv.2,
              readSource_some _ _ _ _ hs, readSource_some _ _ _ _ hp, hx, hl⟩

/-- A `run` that returns ends with exit code 0, 1 or 2. -/
theorem run_codes (inv : Invocation) (w w' : Void IO.RealWorld) (code : UInt32) (h : run inv w = .ok code w') :
    code = 0 ∨ code = 1 ∨ code = 2 := by
  unfold run at h
  obtain ⟨o, w₁, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases o with
  | none => exact .inr (.inr (refuse_code _ _ _ _ h))
  | some conninfo =>
    dsimp only at h
    split at h
    · exact .inr (.inr (refuse_code _ _ _ _ h))
    · obtain ⟨os, w₂, hs, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases os with
      | none => exact .inr (.inr (refuse_code _ _ _ _ h))
      | some schema =>
        dsimp only at h
        obtain ⟨op, w₃, hp, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
        cases op with
        | none => exact .inr (.inr (refuse_code _ _ _ _ h))
        | some policies =>
          dsimp only at h
          obtain ⟨r, w₄, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
          cases r with
          | ok line =>
            dsimp only at h
            obtain ⟨u, w₅, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            cases h; exact .inl rfl
          | error e =>
            dsimp only at h
            obtain ⟨u, w₅, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            cases h; exact .inr (.inl rfl)

/-- If the actual `main` ends with exit code 0 and the arguments are not the four-argument form
    `migrate <schema> <policies> --destructive`, the accepted invocation does not allow destructive changes. -/
theorem main_not_destructive (args : List String) (w w' : Void IO.RealWorld) (h : main args w = .ok 0 w')
    (hargs : ∀ s p, args ≠ ["migrate", s, p, "--destructive"]) :
    ∃ inv, parse args = some inv ∧ inv.destructive = false ∧ run inv w = .ok 0 w' := by
  obtain ⟨inv, hp, hr⟩ := main_zero args w w' h
  refine ⟨inv, hp, ?_, hr⟩
  cases hd : inv.destructive with
  | false => rfl
  | true => exact absurd (parse_destructive args inv hp hd).1 (hargs _ _)

/-- The composition with `Migrate.migrate_additive`, for the actual `run` of a `migrate` invocation that does not allow
    destructive changes and ended with exit code 0: the variable and the two files were read as in `run_zero`; from the
    state that left, the actual `Migrate.migrate` returned for that connection string and those two texts without the
    designation; and when it returned `applied`, that call was a `Migrate.AdditiveRun` for that connection string and
    those two texts between those same two states: the read of the history before the transaction (on its own
    connection), the connection it then opened and read as idle, its `BEGIN`, the lock, the early table locks, the
    read of the history, the plan's statements (all additive), the checks of the rows, the record, its `COMMIT`
    and the idle check after it, each from the state the one before left. -/
theorem run_additive (inv : Invocation) (hm : inv.mode = .migrate) (hd : inv.destructive = false)
    (w w' : Void IO.RealWorld) (h : run inv w = .ok 0 w') :
    ∃ conninfo schemaText policiesText outcome w₁ w₂ w₃ w₄,
      (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂ ∧
      IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃ ∧
      Migrate.migrate conninfo ⟨schemaText, policiesText⟩ false w₃ = .ok outcome w₄ ∧
      ∀ version changes, outcome = .applied version changes →
        Migrate.AdditiveRun conninfo ⟨schemaText, policiesText⟩ w₃ w₄ version changes := by
  obtain ⟨conninfo, schemaText, policiesText, line, w₁, w₂, w₃, w₄, hg, _, _, hs, hp, ha, _⟩ := run_zero inv w w' h
  rw [hm, hd] at ha
  rcases action_success _ _ _ _ _ _ _ ha with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, outcome, ho, _⟩
  · cases hx
  · cases hx
  · cases hx
  · refine ⟨conninfo, schemaText, policiesText, outcome, w₁, w₂, w₃, w₄, hg, hs, hp, ho, ?_⟩
    intro version changes heq
    subst heq
    exact Migrate.migrate_additive _ _ _ _ _ _ ho

private theorem toBaseIO_of_ok {α : Type} (x : IO α) (w w' : Void IO.RealWorld) (a : α) (h : x w = .ok a w') :
    (x.toBaseIO : IO (Except IO.Error α)) w = .ok (.ok a) w' := by
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [h]

private theorem toBaseIO_of_error {α : Type} (x : IO α) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : x w = .error e w') : (x.toBaseIO : IO (Except IO.Error α)) w = .ok (.error e) w' := by
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [h]

/-- The converse of `readSource_some`: when the read of the file returned a text, the actual `readSource` returns
    exactly that text, from the same state to the same state. -/
theorem readSource_of_read (path : String) (w w' : Void IO.RealWorld) (text : String)
    (h : IO.FS.readFile path w = .ok text w') : readSource path w = .ok (some text) w' := by
  unfold readSource
  rw [IOTrace.bind_of_ok (toBaseIO_of_ok _ _ _ _ h)]
  rfl

/-- The converse of `run_one`, for the actual `run`: when `NYXIS_DATABASE_URL` was read, present, not blank and without
    NUL, the schema file and then the policies file were read, the `action` of the invocation's mode failed with the
    error `e` for exactly that connection string, those two texts and the invocation's `destructive`, and the line of
    that error was printed on standard error — each step from the state the one before left — then the run ends with
    exit code 1 in the state the print left. A failed operation is never reported with exit code 0. -/
theorem run_failed (inv : Invocation) (w w₁ w₂ w₃ w₄ w' : Void IO.RealWorld) (conninfo schema policies : String)
    (e : IO.Error)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃)
    (ha : action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .error e w₄)
    (hl : IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w') :
    run inv w = .ok 1 w' := by
  unfold run
  rw [IOTrace.bind_of_ok hg]
  simp only [he, hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [IOTrace.bind_of_ok (readSource_of_read _ _ _ _ hs)]
  dsimp only
  rw [IOTrace.bind_of_ok (readSource_of_read _ _ _ _ hp)]
  dsimp only
  rw [IOTrace.bind_of_ok (toBaseIO_of_error _ _ _ _ ha)]
  dsimp only
  rw [IOTrace.bind_of_ok hl]
  rfl

/-- The composition of `run_failed` with `Migrate.migrate_refused`, for the actual `run` of a `migrate` invocation that
    does not allow destructive changes. When the variable and the two files were read as in `run_one` (ending at the
    state `w₃`), and from `w₃` the premises of `Migrate.migrate_refused` hold for that connection string and those
    two texts — the new sources parsed, the history was read before the transaction (`Migrate.readLatest`, from
    `w₃`, returning `seen`), the transaction began on a connection opened from the state that left, the lock on the
    applied history and the early table locks (`Migrate.earlyLocks` for `seen`) were taken, the latest applied
    sources were read (ending at the state `wr`), they differ from the new ones, are those of `seen` and parsed, and
    the actual `Migrate.plan` of the difference returned changes of which at least one is destructive — then the only IO after
    the read of the history is the one ROLLBACK attempt from `wr`, ending at a state `w₄`, followed by the print of
    the fixed rejection naming the destructive changes; and if that print returned, the run ends with exit code 1.
    No statement of the plan was issued. -/
theorem run_refused (inv : Invocation) (hm : inv.mode = .migrate) (hdes : inv.destructive = false)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl wm wr : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (conn : LeanPq.Handle) (r : LeanPq.Extern.PGresult) (version : Nat)
    (current : Migrate.Sources) (old : Authz.Schema) (oldPolicies : Cedar.Spec.Policies)
    (changes : List Migrate.Change) (commands : List (PostgresSql.Command × String))
    (seen : Nat × Migrate.Sources)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Postgres.exec conn PostgresSql.lockApplied.sql #[] .commandOk w₆ = .ok r wl)
    (hearly : Migrate.Issued conn (Migrate.earlyLocks ⟨schemaText, policiesText⟩ schema declared seen.2) wl wm)
    (hlatest : Migrate.LatestRead conn version current wm wr)
    (hdiff : ¬(current.schema = schemaText ∧ current.policies = policiesText))
    (hsn : version = seen.1 ∧ current.schema = seen.2.schema ∧ current.policies = seen.2.policies)
    (hpc : Migrate.parse current = .ok (old, oldPolicies))
    (hplan : Migrate.plan old schema declared = .ok (changes, commands))
    (hbad : ∃ c ∈ changes, c.destructive = true) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) wr w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {IO.userError
          ("migration rejected: destructive changes need the explicit designation: " ++
            "; ".intercalate ((changes.filter (·.destructive)).map Migrate.Change.describe))}" w₄ = .ok () w' →
        run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.migrate_refused conninfo ⟨schemaText, policiesText⟩ w₃ wp wc w₀ w₅ w₆ wl wm wr
    schema policies declared shape conn r version current old oldPolicies changes commands seen hparse hd hshape hseen
    hconn hidle hbegin hin hlock hearly hlatest hdiff hsn hpc hplan hbad
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm, hdes]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.migrate_rejected`, for the actual `run` of a `migrate` invocation,
    with or without the designation. When the variable and the two files were read as in `run_one` (ending at the
    state `w₃`), and from `w₃` the premises of `Migrate.migrate_rejected` hold — up to the parse of the applied
    sources as in `run_refused` (the read before the transaction, the early locks and the comparison with `seen`
    included), and the actual `Migrate.plan` of the difference returned an error `reason` — then the
    only IO after the read of the history is the one ROLLBACK attempt from `wr`, ending at a state `w₄`, followed by
    the print of `migration rejected: ` and that reason; and if that print returned, the run ends with exit code 1. -/
theorem run_rejected (inv : Invocation) (hm : inv.mode = .migrate)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl wm wr : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (conn : LeanPq.Handle) (r : LeanPq.Extern.PGresult) (version : Nat)
    (current : Migrate.Sources) (old : Authz.Schema) (oldPolicies : Cedar.Spec.Policies) (reason : String)
    (seen : Nat × Migrate.Sources)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Postgres.exec conn PostgresSql.lockApplied.sql #[] .commandOk w₆ = .ok r wl)
    (hearly : Migrate.Issued conn (Migrate.earlyLocks ⟨schemaText, policiesText⟩ schema declared seen.2) wl wm)
    (hlatest : Migrate.LatestRead conn version current wm wr)
    (hdiff : ¬(current.schema = schemaText ∧ current.policies = policiesText))
    (hsn : version = seen.1 ∧ current.schema = seen.2.schema ∧ current.policies = seen.2.policies)
    (hpc : Migrate.parse current = .ok (old, oldPolicies))
    (hplan : Migrate.plan old schema declared = .error reason) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) wr w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {IO.userError
          ("migration rejected: " ++ reason)}" w₄ = .ok () w' →
        run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.migrate_rejected conninfo ⟨schemaText, policiesText⟩ inv.destructive
    w₃ wp wc w₀ w₅ w₆ wl wm wr schema policies declared shape conn r version current old oldPolicies reason seen hparse hd
    hshape hseen hconn hidle hbegin hin hlock hearly hlatest hdiff hsn hpc hplan
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.migrate_statement_failed`, for the actual `run` of a `migrate`
    invocation. When the variable and the two files were read as in `run_one` (ending at the state `w₃`), and from
    `w₃` the premises of `Migrate.migrate_statement_failed` hold — up to the plan as in `run_refused`, the invocation
    allows destructive changes or no change is destructive, and the plan's statements, issued from `wr`, stopped at
    one that did not complete (`Migrate.IssueFailed`, ending at the state `we`) — then the only IO after the failing
    statement is the one ROLLBACK attempt from `we`, ending at a state `w₄`, followed by the print of the fixed
    `migration failed: a statement of the migration failed` text; and if that print returned, the run ends with exit
    code 1. The driver's own error is not printed. -/
theorem run_statement_failed (inv : Invocation) (hm : inv.mode = .migrate)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl wm wr we : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (conn : LeanPq.Handle) (r : LeanPq.Extern.PGresult) (version : Nat)
    (current : Migrate.Sources) (old : Authz.Schema) (oldPolicies : Cedar.Spec.Policies)
    (changes : List Migrate.Change) (commands : List (PostgresSql.Command × String)) (e : IO.Error)
    (seen : Nat × Migrate.Sources)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Postgres.exec conn PostgresSql.lockApplied.sql #[] .commandOk w₆ = .ok r wl)
    (hearly : Migrate.Issued conn (Migrate.earlyLocks ⟨schemaText, policiesText⟩ schema declared seen.2) wl wm)
    (hlatest : Migrate.LatestRead conn version current wm wr)
    (hdiff : ¬(current.schema = schemaText ∧ current.policies = policiesText))
    (hsn : version = seen.1 ∧ current.schema = seen.2.schema ∧ current.policies = seen.2.policies)
    (hpc : Migrate.parse current = .ok (old, oldPolicies))
    (hplan : Migrate.plan old schema declared = .ok (changes, commands))
    (hdes : inv.destructive = true ∨ ∀ c ∈ changes, c.destructive = false)
    (hfail : Migrate.IssueFailed conn commands wr e we) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) we w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {IO.userError
          "migration failed: a statement of the migration failed (the existing rows may not satisfy the new sources)"}"
          w₄ = .ok () w' →
        run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.migrate_statement_failed conninfo ⟨schemaText, policiesText⟩ inv.destructive
    w₃ wp wc w₀ w₅ w₆ wl wm wr we schema policies declared shape conn r version current old oldPolicies changes commands e
    seen hparse hd hshape hseen hconn hidle hbegin hin hlock hearly hlatest hdiff hsn hpc hplan hdes hfail
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.migrate_check_failed`, for the actual `run` of a `migrate`
    invocation. When the variable and the two files were read as in `run_one` (ending at the state `w₃`), and from
    `w₃` the premises of `Migrate.migrate_check_failed` hold — up to the plan as in `run_statement_failed`, the plan's
    statements were all issued (ending at the state `we`), and the check of the tables of `Migrate.checkedTables`,
    started from `we`, stopped at a table that did not pass (`Migrate.CheckFailed`, ending at the state `wk` with the
    error `e`) — then the only IO after the failing step is the one ROLLBACK attempt from `wk`, ending at a state
    `w₄`, followed by the print of that error's text; and if that print returned, the run ends with exit code 1. -/
theorem run_check_failed (inv : Invocation) (hm : inv.mode = .migrate)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl wm wr we wk : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (conn : LeanPq.Handle) (r : LeanPq.Extern.PGresult) (version : Nat)
    (current : Migrate.Sources) (old : Authz.Schema) (oldPolicies : Cedar.Spec.Policies)
    (changes : List Migrate.Change) (commands : List (PostgresSql.Command × String)) (e : IO.Error)
    (seen : Nat × Migrate.Sources)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Postgres.exec conn PostgresSql.lockApplied.sql #[] .commandOk w₆ = .ok r wl)
    (hearly : Migrate.Issued conn (Migrate.earlyLocks ⟨schemaText, policiesText⟩ schema declared seen.2) wl wm)
    (hlatest : Migrate.LatestRead conn version current wm wr)
    (hdiff : ¬(current.schema = schemaText ∧ current.policies = policiesText))
    (hsn : version = seen.1 ∧ current.schema = seen.2.schema ∧ current.policies = seen.2.policies)
    (hpc : Migrate.parse current = .ok (old, oldPolicies))
    (hplan : Migrate.plan old schema declared = .ok (changes, commands))
    (hdes : inv.destructive = true ∨ ∀ c ∈ changes, c.destructive = false)
    (hissued : Migrate.Issued conn commands wr we)
    (hfail : Migrate.CheckFailed conn schema shape (Migrate.checkedTables changes) we e wk) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) wk w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' → run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.migrate_check_failed conninfo ⟨schemaText, policiesText⟩ inv.destructive
    w₃ wp wc w₀ w₅ w₆ wl wm wr we wk schema policies declared shape conn r version current old oldPolicies changes
    commands e seen hparse hd hshape hseen hconn hidle hbegin hin hlock hearly hlatest hdiff hsn hpc hplan hdes hissued hfail
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.migrate_record_failed`, for the actual `run` of a `migrate`
    invocation. Under the premises of `run_check_failed` up to the plan's statements, when every table of
    `Migrate.checkedTables` was checked (`Migrate.Checked`, ending at the state `wk`) and the one record of the next
    version, issued from `wk`, did not complete (`Migrate.IssueFailed`, ending at the state `wz` with the error `e`)
    — then the only IO after the failing record is the one ROLLBACK attempt from `wz`, ending at a state `w₄`,
    followed by the print of that error's text; and if that print returned, the run ends with exit code 1, never
    with `applied version`. -/
theorem run_record_failed (inv : Invocation) (hm : inv.mode = .migrate)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl wm wr we wk wz : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (conn : LeanPq.Handle) (r : LeanPq.Extern.PGresult) (version : Nat)
    (current : Migrate.Sources) (old : Authz.Schema) (oldPolicies : Cedar.Spec.Policies)
    (changes : List Migrate.Change) (commands : List (PostgresSql.Command × String)) (e : IO.Error)
    (seen : Nat × Migrate.Sources)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Postgres.exec conn PostgresSql.lockApplied.sql #[] .commandOk w₆ = .ok r wl)
    (hearly : Migrate.Issued conn (Migrate.earlyLocks ⟨schemaText, policiesText⟩ schema declared seen.2) wl wm)
    (hlatest : Migrate.LatestRead conn version current wm wr)
    (hdiff : ¬(current.schema = schemaText ∧ current.policies = policiesText))
    (hsn : version = seen.1 ∧ current.schema = seen.2.schema ∧ current.policies = seen.2.policies)
    (hpc : Migrate.parse current = .ok (old, oldPolicies))
    (hplan : Migrate.plan old schema declared = .ok (changes, commands))
    (hdes : inv.destructive = true ∨ ∀ c ∈ changes, c.destructive = false)
    (hissued : Migrate.Issued conn commands wr we)
    (hchecked : Migrate.Checked conn schema shape (Migrate.checkedTables changes) we wk)
    (hfail : Migrate.IssueFailed conn [(PostgresSql.recordApplied (version + 1) schemaText policiesText,
      "INSERT 0 1")] wk e wz) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) wz w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' → run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.migrate_record_failed conninfo ⟨schemaText, policiesText⟩ inv.destructive
    w₃ wp wc w₀ w₅ w₆ wl wm wr we wk wz schema policies declared shape conn r version current old oldPolicies changes
    commands e seen hparse hd hshape hseen hconn hidle hbegin hin hlock hearly hlatest hdiff hsn hpc hplan hdes hissued hchecked hfail
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.initializeDatabase_statement_failed`, for the actual `run` of an
    `init` invocation. When the variable and the two files were read as in `run_one` (ending at the state `w₃`), and
    from `w₃` the premises of `Migrate.initializeDatabase_statement_failed` hold — the sources parsed and were laid
    out, the transaction began (ending at the state `w₆`), and the statements of initialization, issued from `w₆`,
    stopped at one that did not complete (`Migrate.IssueFailed`, ending at the state `we` with the error `e`) — then
    the only IO after the failing statement is the one ROLLBACK attempt from `we`, ending at a state `w₄`, followed
    by the print of that error's text; and if that print returned, the run ends with exit code 1, never with
    `initialized version 1`. -/
theorem run_init_failed (inv : Invocation) (hm : inv.mode = .init)
    (w w₁ w₂ w₃ wc w₀ w₅ w₆ we : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (commands : List (PostgresSql.Command × String))
    (conn : LeanPq.Handle) (e : IO.Error)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hc : PostgresInit.plan schema = .ok commands)
    (hconn : Postgres.connect conninfo w₃ = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hfail : Migrate.IssueFailed conn (commands ++ PostgresSql.applied ++
      [(PostgresSql.recordApplied 1 schemaText policiesText, "INSERT 0 1")]) w₆ e we) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) we w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' → run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.initializeDatabase_statement_failed conninfo ⟨schemaText, policiesText⟩
    w₃ wc w₀ w₅ w₆ we schema policies commands conn e hparse hc hconn hidle hbegin hin hfail
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.migrate_lock_failed`, for the actual `run` of a `migrate`
    invocation. When the variable and the two files were read as in `run_one` (ending at the state `w₃`), and from
    `w₃` the premises of `Migrate.migrate_lock_failed` hold — the new sources parsed, the history was read before the
    transaction (`Migrate.readLatest`, returning `seen`), the transaction began (ending at
    the state `w₆`), and issuing the lock on the applied history from `w₆` failed with the error `e` at the state `wl`
    (in PostgreSQL, for example, when the table of the applied history was removed after the read before the
    transaction; PostgreSQL's behaviour, not stated here) — then the only IO after the failing statement is the one
    ROLLBACK attempt from `wl`, ending at a state `w₄`, followed by the print of that error's text; and if that print
    returned, the run ends with exit code 1. The history was not read under the lock and no statement of a plan was
    issued. -/
theorem run_lock_failed (inv : Invocation) (hm : inv.mode = .migrate)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (conn : LeanPq.Handle) (e : IO.Error)
    (seen : Nat × Migrate.Sources)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Postgres.exec conn PostgresSql.lockApplied.sql #[] .commandOk w₆ = .error e wl) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) wl w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' → run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.migrate_lock_failed conninfo ⟨schemaText, policiesText⟩ inv.destructive
    w₃ wp wc w₀ w₅ w₆ wl schema policies declared shape conn e seen hparse hd hshape hseen hconn hidle hbegin hin hlock
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.migrate_read_failed`, for the actual `run` of a `migrate`
    invocation. Under the premises of `run_lock_failed` up to the transaction, when the lock on the applied history
    was taken, the early locks were issued (`Migrate.Issued`, ending at `wm`) and the read of the latest applied
    sources, started from `wm`, ended with the error `e` at the state `wr` (`Migrate.LatestFailed`; where it stopped is `Migrate.latest_error`) — then the only
    IO after the failing read is the one ROLLBACK attempt from `wr`, ending at a state `w₄`, followed by the print of
    that error's text; and if that print returned, the run ends with exit code 1. No statement of a plan was
    issued. -/
theorem run_read_failed (inv : Invocation) (hm : inv.mode = .migrate)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl wm wr : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (conn : LeanPq.Handle) (r : LeanPq.Extern.PGresult) (e : IO.Error)
    (seen : Nat × Migrate.Sources)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Postgres.exec conn PostgresSql.lockApplied.sql #[] .commandOk w₆ = .ok r wl)
    (hearly : Migrate.Issued conn (Migrate.earlyLocks ⟨schemaText, policiesText⟩ schema declared seen.2) wl wm)
    (hlatest : Migrate.LatestFailed conn wm e wr) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) wr w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' → run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.migrate_read_failed conninfo ⟨schemaText, policiesText⟩ inv.destructive
    w₃ wp wc w₀ w₅ w₆ wl wm wr schema policies declared shape conn r e seen hparse hd hshape hseen hconn hidle hbegin hin hlock
    hearly hlatest
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.migrate_prepare_failed`, for the actual `run` of a `migrate`
    invocation. When the variable and the two files were read as in `run_one` (ending at the state `w₃`), and from
    `w₃` the premises of `Migrate.migrate_prepare_failed` hold — the new sources parsed, their defaults were stored,
    their shape compiled, and the read of the applied history before the transaction (`Migrate.readLatest`) ended
    with the error `e` at the state `wp` — then the print of that error's text from `wp` is the next and last IO; and
    if that print returned, the run ends with exit code 1. No transaction of the migration began. -/
theorem run_prepare_failed (inv : Invocation) (hm : inv.mode = .migrate)
    (w w₁ w₂ w₃ wp : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (e : IO.Error)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .error e wp) :
    ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" wp = .ok () w' → run inv w = .ok 1 w' := by
  intro w' hl
  refine run_failed inv w w₁ w₂ w₃ wp w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl
    (Migrate.migrate_prepare_failed conninfo ⟨schemaText, policiesText⟩ inv.destructive w₃ wp schema policies
      declared shape e hparse hd hshape hseen))

/-- The composition of `run_failed` with `Migrate.migrate_early_failed`, for the actual `run` of a `migrate`
    invocation. Under the premises of `run_lock_failed` up to the transaction, when the lock on the applied history
    was taken and the early locks (`Migrate.earlyLocks` for `seen`), issued from `wl`, stopped at one that did not
    complete (`Migrate.IssueFailed`, ending at the state `we` with the error `e`) — then the only IO after the
    failing statement is the one ROLLBACK attempt from `we`, ending at a state `w₄`, followed by the print of that
    error's text; and if that print returned, the run ends with exit code 1. The history was not read under the
    lock and no statement of a plan was issued. -/
theorem run_early_failed (inv : Invocation) (hm : inv.mode = .migrate)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl we : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (conn : LeanPq.Handle) (r : LeanPq.Extern.PGresult) (e : IO.Error)
    (seen : Nat × Migrate.Sources)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Postgres.exec conn PostgresSql.lockApplied.sql #[] .commandOk w₆ = .ok r wl)
    (hfail : Migrate.IssueFailed conn (Migrate.earlyLocks ⟨schemaText, policiesText⟩ schema declared seen.2) wl e we) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) we w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' → run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.migrate_early_failed conninfo ⟨schemaText, policiesText⟩ inv.destructive
    w₃ wp wc w₀ w₅ w₆ wl we schema policies declared shape conn r e seen hparse hd hshape hseen hconn hidle hbegin
    hin hlock hfail
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.migrate_changed`, for the actual `run` of a `migrate` invocation.
    Under the premises of `run_refused` up to the read of the history (the read before the transaction, the early
    locks and the read under the lock, ending at the state `wr`), when the sources read differ from the new ones and
    the version, schema text or policies text read is not that of `seen` — then the only IO after the read of the
    history is the one ROLLBACK attempt from `wr`, ending at a state `w₄`, followed by the print of the fixed
    `migration stopped: the applied sources changed while the migration was being prepared (run it again)`; and if
    that print returned, the run ends with exit code 1. No statement of a plan was issued. -/
theorem run_changed (inv : Invocation) (hm : inv.mode = .migrate)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl wm wr : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (shape : PostgresShape.Shape) (conn : LeanPq.Handle) (r : LeanPq.Extern.PGresult) (version : Nat)
    (current : Migrate.Sources) (seen : Nat × Migrate.Sources)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hshape : PostgresShape.compile schemaText = .ok shape)
    (hseen : Migrate.readLatest conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Postgres.exec conn PostgresSql.lockApplied.sql #[] .commandOk w₆ = .ok r wl)
    (hearly : Migrate.Issued conn (Migrate.earlyLocks ⟨schemaText, policiesText⟩ schema declared seen.2) wl wm)
    (hlatest : Migrate.LatestRead conn version current wm wr)
    (hdiff : ¬(current.schema = schemaText ∧ current.policies = policiesText))
    (hchanged : ¬(version = seen.1 ∧ current.schema = seen.2.schema ∧ current.policies = seen.2.policies)) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) wr w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {IO.userError
          "migration stopped: the applied sources changed while the migration was being prepared (run it again)"}"
          w₄ = .ok () w' →
        run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.migrate_changed conninfo ⟨schemaText, policiesText⟩ inv.destructive
    w₃ wp wc w₀ w₅ w₆ wl wm wr schema policies declared shape conn r version current seen hparse hd hshape hseen
    hconn hidle hbegin hin hlock hearly hlatest hdiff hchanged
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.review_read_failed`, for the actual `run` of a `review` invocation.
    When the variable and the two files were read as in `run_one` (ending at the state `w₃`), and from `w₃` the
    premises of `Migrate.review_read_failed` hold — the new sources parsed, the transaction began,
    `SET TRANSACTION READ ONLY` was answered, and the read of the latest applied sources, started from the state `wl`
    it left, ended with the error `e` at the state `wr` (`Migrate.LatestFailed`) — then the only IO after the failing
    read is the one ROLLBACK attempt from `wr`, ending at a state `w₄`, followed by the print of that error's text;
    and if that print returned, the run ends with exit code 1. -/
theorem run_review_read_failed (inv : Invocation) (hm : inv.mode = .review)
    (w w₁ w₂ w₃ wc w₀ w₅ w₆ wl wr : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (declared : List (Db.Table × Db.Column × String))
    (conn : LeanPq.Handle) (r : LeanPq.Extern.PGresult) (e : IO.Error)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hd : Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared)
    (hconn : Postgres.connect conninfo w₃ = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hset : Postgres.exec conn "SET TRANSACTION READ ONLY" #[] .commandOk w₆ = .ok r wl)
    (hlatest : Migrate.LatestFailed conn wl e wr) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) wr w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' → run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.review_read_failed conninfo ⟨schemaText, policiesText⟩
    w₃ wc w₀ w₅ w₆ wl wr schema policies declared conn r e hparse hd hconn hidle hbegin hin hset hlatest
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.adoptDatabase_failed`, for the actual `run` of an `adopt`
    invocation. When the variable and the two files were read as in `run_one` (ending at the state `w₃`), and from
    `w₃` the premises of `Migrate.adoptDatabase_failed` hold — the sources parsed and were laid out, the read of the
    table names before the transaction (`Migrate.readTables`) returned `seen` (ending at the state `wp`), the
    transaction began (ending at the state `w₆`), and the body of the adoption, started from `w₆`, ended with the
    error `e` at the state `we` (`Migrate.AdoptFailed`; by `Migrate.adoptFailed_refused`, among others, the lock of
    `seen` failed, the database already has applied sources, the tables changed or the database does not match the
    sources) — then the only IO after the body's failure is the one ROLLBACK attempt from `we`, ending at a state
    `w₄`, followed by the print of that error's text; and if that print returned, the run ends with exit code 1, never
    with `adopted as version 1`. -/
theorem run_adopt_failed (inv : Invocation) (hm : inv.mode = .adopt)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ we : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (commands : List (PostgresSql.Command × String))
    (conn : LeanPq.Handle) (e : IO.Error) (seen : String)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hc : PostgresInit.plan schema = .ok commands)
    (hseen : Migrate.readTables conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hfail : Migrate.AdoptFailed conn commands ⟨schemaText, policiesText⟩ seen w₆ e we) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) we w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' → run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.adoptDatabase_failed conninfo ⟨schemaText, policiesText⟩
    w₃ wp wc w₀ w₅ w₆ we schema policies commands conn e seen hparse hc hseen hconn hidle hbegin hin hfail
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The composition of `run_failed` with `Migrate.adoptDatabase_prepare_failed`, for the actual `run` of an `adopt`
    invocation. When the variable and the two files were read as in `run_one` (ending at the state `w₃`), and from
    `w₃` the premises of `Migrate.adoptDatabase_prepare_failed` hold — the sources parsed and were laid out, and the
    read of the table names before the transaction (`Migrate.readTables`, which also refuses a database that already
    has applied sources) ended with the error `e` at the state `wp` — then the print of that error's text from `wp` is
    the next and last IO; and if that print returned, the run ends with exit code 1. The adoption's own transaction did not
    begin (the read is a READ ONLY transaction of its own, `Migrate.readTables_error_iff`) and no `LOCK TABLE` was issued. -/
theorem run_adopt_prepare_failed (inv : Invocation) (hm : inv.mode = .adopt)
    (w w₁ w₂ w₃ wp : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (commands : List (PostgresSql.Command × String))
    (e : IO.Error)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hc : PostgresInit.plan schema = .ok commands)
    (hseen : Migrate.readTables conninfo w₃ = .error e wp) :
    ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" wp = .ok () w' → run inv w = .ok 1 w' := by
  intro w' hl
  refine run_failed inv w w₁ w₂ w₃ wp w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl
    (Migrate.adoptDatabase_prepare_failed conninfo ⟨schemaText, policiesText⟩ w₃ wp schema policies commands e
      hparse hc hseen))

/-- The composition of `run_failed` with `Migrate.adoptDatabase_changed`, for the actual `run` of an `adopt`
    invocation. Under the premises of `run_adopt_failed` up to the transaction (the read of the table names before
    it returned `seen`), when the lock of `seen` passed (`Migrate.TablesLocked`, from `w₆` to `wl`), `appliedExists`
    was read and is `false` (`Migrate.Unrecorded`) and the table names were read as `names`
    (`Migrate.TablesRead`, ending at the state `wk`) with `names ≠ seen` — then the only IO after the read of the
    names is the one ROLLBACK attempt from `wk`, ending at a state `w₄`, followed by the print of the fixed
    `adoption stopped: the tables changed while the adoption was being prepared (run it again)`; and if that print
    returned, the run ends with exit code 1. No savepoint was issued, no description was read and no record was
    written. -/
theorem run_adopt_changed (inv : Invocation) (hm : inv.mode = .adopt)
    (w w₁ w₂ w₃ wp wc w₀ w₅ w₆ wl wd wk : Void IO.RealWorld) (conninfo schemaText policiesText : String)
    (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (commands : List (PostgresSql.Command × String))
    (conn : LeanPq.Handle) (seen names : String)
    (hg : (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁)
    (he : conninfo.trimAscii.isEmpty = false) (hn : conninfo.contains '\x00' = false)
    (hs : IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂)
    (hp : IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃)
    (hparse : Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies))
    (hc : PostgresInit.plan schema = .ok commands)
    (hseen : Migrate.readTables conninfo w₃ = .ok seen wp)
    (hconn : Postgres.connect conninfo wp = .ok conn wc)
    (hidle : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hbegin : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₅)
    (hin : (Postgres.driver conn).status w₅ = .ok .inTransaction w₆)
    (hlock : Migrate.TablesLocked conn seen w₆ wl) (hun : Migrate.Unrecorded conn wl wd)
    (hread : Migrate.TablesRead conn names wd wk) (hne : names ≠ seen) :
    ∃ w₄, Postgres.RollbackAttempt (Postgres.driver conn) wk w₄ ∧
      ∀ w', IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {IO.userError
          "adoption stopped: the tables changed while the adoption was being prepared (run it again)"}"
          w₄ = .ok () w' →
        run inv w = .ok 1 w' := by
  obtain ⟨w₄, hx, hroll⟩ := Migrate.adoptDatabase_changed conninfo ⟨schemaText, policiesText⟩
    w₃ wp wc w₀ w₅ w₆ wl wd wk schema policies commands conn seen names hparse hc hseen hconn hidle hbegin hin
    hlock hun hread hne
  refine ⟨w₄, hroll, fun w' hl =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schemaText policiesText _ hg he hn hs hp ?_ hl⟩
  rw [hm]
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-! ### Runs that end with an exception

The functions above return exit code 1 for every failure of the database operation whose error line was printed
(`run_failed`, `run_one_iff`); a failed print ends the run with an exception instead. What is left is a run
that itself ends with an exception. The theorems below say, for the actual functions, that this is always a failed print
(the line on standard output or on standard error) and nothing else: the read of the variable, the reads of the two files
and the `action` never make the run end with an exception. -/

private theorem toBaseIO_ne_error {α : Type} (x : IO α) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (x.toBaseIO : IO (Except IO.Error α)) w ≠ .error e w' := by
  intro h
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO] at h
  cases hx : x w with
  | ok a wa => rw [hx] at h; cases h
  | error e₀ wa => rw [hx] at h; cases h

/-- A `refuse` that ends with an exception: the print of its message on standard error failed with that exception, and
    nothing ran after it. -/
theorem refuse_error (message : String) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : refuse message w = .error e w') : IO.eprintln message w = .error e w' := by
  unfold refuse at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with h | ⟨_, _, _, h⟩
  · exact h
  · cases h

/-- The actual `readSource` never ends with an exception: a failed read of the file is returned as `none`
    (`readSource_none`). -/
theorem readSource_ne_error (path : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    readSource path w ≠ .error e w' := by
  intro h
  unfold readSource at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with h | ⟨r, wm, _, h⟩
  · exact toBaseIO_ne_error _ _ _ _ h
  · cases r <;> cases h

/-- If the actual `action` fails, exactly the one operation of the mode failed with the same error, from the same state
    to the same state, with the given connection string and sources: no other operation ran and the error is not
    replaced. Only `migrate` was given `destructive`. What that operation did before it failed is stated by
    `Migrate.initializeDatabase_error`, `review_error`, `adoptDatabase_error` and `migrate_error`. -/
theorem action_error (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool)
    (w w' : Void IO.RealWorld) (e : IO.Error) (h : action mode conninfo sources destructive w = .error e w') :
    (mode = .init ∧ Migrate.initializeDatabase conninfo sources w = .error e w') ∨
    (mode = .review ∧ Migrate.review conninfo sources w = .error e w') ∨
    (mode = .adopt ∧ Migrate.adoptDatabase conninfo sources w = .error e w') ∨
    (mode = .migrate ∧ Migrate.migrate conninfo sources (destructive := destructive) w = .error e w') := by
  cases mode with
  | init =>
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨_, _, _, h⟩
    · exact .inl ⟨rfl, hx⟩
    · cases h
  | review =>
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨_, _, _, h⟩
    · exact .inr (.inl ⟨rfl, hx⟩)
    · cases h
  | adopt =>
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨_, _, _, h⟩
    · exact .inr (.inr (.inl ⟨rfl, hx⟩))
    · cases h
  | migrate =>
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨_, _, _, h⟩
    · exact .inr (.inr (.inr ⟨rfl, hx⟩))
    · cases h

/-- If the actual `run` ends with an exception, the exception is that of exactly one failed print, the last step of the
    run, and the steps before it are those of a run that returns: `NYXIS_DATABASE_URL` was read; then either one of the
    four refusals of `run_two` was being printed on standard error (the variable absent; blank or holding NUL; the
    schema file unreadable; the schema file read and the policies file unreadable), or both files were read and the
    `action` of the invocation's mode ended — with a line, whose print on standard output failed, or with an error
    `e₀`, whose line's print on standard error failed. The read of the variable, the reads of the files and the `action`
    never end the run with an exception themselves.

    In the case where the `action` returned a line, the operation of the mode had already returned normally when the
    print failed (`action_success`; what a returned operation did is stated by the `_success` theorems of `Migrate`):
    a run that ends with an exception is not thereby a run that changed nothing. -/
theorem run_error (inv : Invocation) (w w' : Void IO.RealWorld) (e : IO.Error) (h : run inv w = .error e w') :
    (∃ w₁, (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok none w₁ ∧
      IO.eprintln "nyxis migrate failed: NYXIS_DATABASE_URL is required" w₁ = .error e w') ∨
    ∃ conninfo w₁, (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      (((conninfo.trimAscii.isEmpty = true ∨ conninfo.contains '\x00' = true) ∧
          IO.eprintln "nyxis migrate failed: NYXIS_DATABASE_URL is invalid" w₁ = .error e w') ∨
        (∃ e₀ w₂, IO.FS.readFile inv.schemaPath w₁ = .error e₀ w₂ ∧
          IO.eprintln "nyxis migrate failed: the schema file cannot be read" w₂ = .error e w') ∨
        ∃ schema w₂, IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
          ((∃ e₀ w₃, IO.FS.readFile inv.policiesPath w₂ = .error e₀ w₃ ∧
              IO.eprintln "nyxis migrate failed: the policies file cannot be read" w₃ = .error e w') ∨
            ∃ policies w₃, IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
              ((∃ line w₄, action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .ok line w₄ ∧
                  IO.println s!"nyxis migrate: {inv.mode.name}: {line}" w₄ = .error e w') ∨
                ∃ e₀ w₄, action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .error e₀ w₄ ∧
                  IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e₀}" w₄ = .error e w'))) := by
  unfold run at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨o, w₁, hg, h⟩
  · exact absurd hx (IOTrace.baseIO_ne_error _ w w' e)
  cases o with
  | none => exact .inl ⟨w₁, hg, refuse_error _ _ _ _ h⟩
  | some conninfo =>
    refine .inr ⟨conninfo, w₁, hg, ?_⟩
    dsimp only at h
    split at h
    · rename_i hv
      exact .inl ⟨by simpa only [Bool.or_eq_true] using hv, refuse_error _ _ _ _ h⟩
    · rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨os, w₂, hs, h⟩
      · exact absurd hx (readSource_ne_error _ _ _ _)
      cases os with
      | none =>
        obtain ⟨e₀, he⟩ := readSource_none _ _ _ hs
        exact .inr (.inl ⟨e₀, w₂, he, refuse_error _ _ _ _ h⟩)
      | some schema =>
        refine .inr (.inr ⟨schema, w₂, readSource_some _ _ _ _ hs, ?_⟩)
        dsimp only at h
        rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨op, w₃, hp, h⟩
        · exact absurd hx (readSource_ne_error _ _ _ _)
        cases op with
        | none =>
          obtain ⟨e₀, he⟩ := readSource_none _ _ _ hp
          exact .inl ⟨e₀, w₃, he, refuse_error _ _ _ _ h⟩
        | some policies =>
          refine .inr ⟨policies, w₃, readSource_some _ _ _ _ hp, ?_⟩
          dsimp only at h
          rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨r, w₄, hr, h⟩
          · exact absurd hx (toBaseIO_ne_error _ _ _ _)
          rcases toBaseIO_ok _ _ _ _ hr with ⟨line, rfl, hx⟩ | ⟨e₀, rfl, hx⟩
          · dsimp only at h
            rcases (IOTrace.bind_error _ _ _ _ _).mp h with hl | ⟨_, _, _, h⟩
            · exact .inl ⟨line, w₄, hx, hl⟩
            · cases h
          · dsimp only at h
            rcases (IOTrace.bind_error _ _ _ _ _).mp h with hl | ⟨_, _, _, h⟩
            · exact .inr ⟨e₀, w₄, hx, hl⟩
            · cases h

/-- If the actual `main` ends with an exception: either `parse` rejected the arguments and the print of the usage line
    on standard error failed with that exception (nothing else ran); or `parse` accepted them and the actual `run` of
    that invocation ended with that exception from the same state to the same state (`run_error`). -/
theorem main_error (args : List String) (w w' : Void IO.RealWorld) (e : IO.Error) (h : main args w = .error e w') :
    (parse args = none ∧ IO.eprintln usage w = .error e w') ∨
      ∃ inv, parse args = some inv ∧ run inv w = .error e w' := by
  unfold main at h
  cases hp : parse args with
  | none => simp only [hp] at h; exact .inl ⟨rfl, refuse_error _ _ _ _ h⟩
  | some inv => simp only [hp] at h; exact .inr ⟨inv, rfl, h⟩

/-! ### Where a run with exit code 1 stopped

`run_one` says that a run with exit code 1 is a failed `action`, and `action_error` that a failed `action` is the one
operation of the mode failing. The four `_error` theorems of `Migrate` say every way each of those operations can end
with an error. The theorems below put the three together, for the actual `run`. -/

/-- Every way the one operation of a mode can end with the error `e`, from the state `w` to the state `w'`: for each
    mode, the conclusion of the `_error` theorem of that mode's operation, verbatim (`Migrate.initializeDatabase_error`,
    `Migrate.review_error`, `Migrate.adoptDatabase_error`, `Migrate.migrate_error`). In every case that names a
    connection, either nothing was issued on it but the status read, or the transaction stopped at one of the places
    listed by
    (`Migrate.InitializeStopped`, `Migrate.ReviewStopped`, `Migrate.AdoptStopped`, `Migrate.MigrateStopped`) and one
    `ROLLBACK` was attempted as the last IO — except the last case of `review`, where the READ ONLY transaction
    completed and the applied sources it read do not parse. Only `migrate` reads `destructive`. -/
def OperationFailed : Mode → String → Migrate.Sources → Bool → Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop
  | .init, conninfo, sources, _, w, e, w' =>
    (∃ reason, Migrate.parse sources = .error reason ∧ e = IO.userError "the sources do not parse" ∧ w' = w) ∨
    (∃ schema policies reason, Migrate.parse sources = .ok (schema, policies) ∧
      PostgresInit.plan schema = .error reason ∧ e = IO.userError "the schema cannot be laid out" ∧ w' = w) ∨
    ∃ schema policies commands, Migrate.parse sources = .ok (schema, policies) ∧
      PostgresInit.plan schema = .ok commands ∧
      (Postgres.connect conninfo w = .error e w' ∨
        ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
          ((Postgres.driver conn).status wc = .error e w' ∨
            (∃ actual, (Postgres.driver conn).status wc = .ok actual w' ∧ actual ≠ .idle ∧
              e = IO.userError "PostgreSQL transaction requires idle connection") ∨
            ∃ w₀ wf, (Postgres.driver conn).status wc = .ok .idle w₀ ∧
              Migrate.InitializeStopped conn (commands ++ PostgresSql.applied ++
                [(PostgresSql.recordApplied 1 sources.schema sources.policies, "INSERT 0 1")]) w₀ e wf ∧
              Postgres.RollbackAttempt (Postgres.driver conn) wf w'))
  | .review, conninfo, sources, _, w, e, w' =>
    (∃ reason, Migrate.parse sources = .error reason ∧ e = IO.userError "the sources do not parse" ∧ w' = w) ∨
    (∃ schema policies reason, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .error reason ∧ e = IO.userError "the declared defaults cannot be stored" ∧
      w' = w) ∨
    ∃ schema policies declared, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .ok declared ∧
      (Postgres.connect conninfo w = .error e w' ∨
        ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
          ((Postgres.driver conn).status wc = .error e w' ∨
            (∃ actual, (Postgres.driver conn).status wc = .ok actual w' ∧ actual ≠ .idle ∧
              e = IO.userError "PostgreSQL transaction requires idle connection") ∨
            (∃ w₀ wf, (Postgres.driver conn).status wc = .ok .idle w₀ ∧ Migrate.ReviewStopped conn w₀ e wf ∧
              Postgres.RollbackAttempt (Postgres.driver conn) wf w') ∨
            ∃ version current reason w₀ w₁ w₂ w₃ w₄ w₅, (Postgres.driver conn).status wc = .ok .idle w₀ ∧
              (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
              (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
              Migrate.ReviewRead conn version current w₂ w₃ ∧
              (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
              (Postgres.driver conn).command "COMMIT" w₄ = .ok "COMMIT" w₅ ∧
              (Postgres.driver conn).status w₅ = .ok .idle w' ∧
              ¬(current.schema = sources.schema ∧ current.policies = sources.policies) ∧
              Migrate.parse current = .error reason ∧ e = IO.userError "the applied sources do not parse"))
  | .adopt, conninfo, sources, _, w, e, w' =>
    (∃ reason, Migrate.parse sources = .error reason ∧ e = IO.userError "the sources do not parse" ∧ w' = w) ∨
    (∃ schema policies reason, Migrate.parse sources = .ok (schema, policies) ∧
      PostgresInit.plan schema = .error reason ∧ e = IO.userError "the schema cannot be laid out" ∧ w' = w) ∨
    ∃ schema policies commands, Migrate.parse sources = .ok (schema, policies) ∧
      PostgresInit.plan schema = .ok commands ∧
      (Migrate.readTables conninfo w = .error e w' ∨
        ∃ seen wr, Migrate.readTables conninfo w = .ok seen wr ∧
          (Postgres.connect conninfo wr = .error e w' ∨
            ∃ conn wc, Postgres.connect conninfo wr = .ok conn wc ∧
              ((Postgres.driver conn).status wc = .error e w' ∨
                (∃ actual, (Postgres.driver conn).status wc = .ok actual w' ∧ actual ≠ .idle ∧
                  e = IO.userError "PostgreSQL transaction requires idle connection") ∨
                ∃ w₀ wf, (Postgres.driver conn).status wc = .ok .idle w₀ ∧
                  Migrate.AdoptStopped conn commands sources seen w₀ e wf ∧
                  Postgres.RollbackAttempt (Postgres.driver conn) wf w')))
  | .migrate, conninfo, sources, destructive, w, e, w' =>
    (∃ reason, Migrate.parse sources = .error reason ∧ e = IO.userError "the sources do not parse" ∧ w' = w) ∨
    (∃ schema policies reason, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .error reason ∧ e = IO.userError "the declared defaults cannot be stored" ∧
      w' = w) ∨
    (∃ schema policies declared reason, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .ok declared ∧ PostgresShape.compile sources.schema = .error reason ∧
      e = IO.userError "the schema cannot be laid out" ∧ w' = w) ∨
    ∃ schema policies declared shape, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .ok declared ∧ PostgresShape.compile sources.schema = .ok shape ∧
      (Migrate.readLatest conninfo w = .error e w' ∨
        ∃ seen ws, Migrate.readLatest conninfo w = .ok seen ws ∧
          (Postgres.connect conninfo ws = .error e w' ∨
            ∃ conn wc, Postgres.connect conninfo ws = .ok conn wc ∧
              ((Postgres.driver conn).status wc = .error e w' ∨
                (∃ actual, (Postgres.driver conn).status wc = .ok actual w' ∧ actual ≠ .idle ∧
                  e = IO.userError "PostgreSQL transaction requires idle connection") ∨
                ∃ w₀ wf, (Postgres.driver conn).status wc = .ok .idle w₀ ∧
                  Migrate.MigrateStopped conn sources destructive schema declared shape seen w₀ e wf ∧
                  Postgres.RollbackAttempt (Postgres.driver conn) wf w')))

/-- The composition of `action_error` with the four `_error` theorems of `Migrate`, for the actual `action`: an
    `action` that failed with the error `e` is the one operation of its mode failing in one of the ways
    `OperationFailed` lists for that mode, with the same connection string, sources, error and states. -/
theorem action_stopped (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool)
    (w w' : Void IO.RealWorld) (e : IO.Error) (h : action mode conninfo sources destructive w = .error e w') :
    OperationFailed mode conninfo sources destructive w e w' := by
  rcases action_error mode conninfo sources destructive w w' e h with
    ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · exact Migrate.initializeDatabase_error conninfo sources w w' e hx
  · exact Migrate.review_error conninfo sources w w' e hx
  · exact Migrate.adoptDatabase_error conninfo sources w w' e hx
  · exact Migrate.migrate_error conninfo sources destructive w w' e hx

/-- The composition of `run_one` with `action_stopped`, for the actual `run`: every run that ended with exit code 1
    read `NYXIS_DATABASE_URL` (present, not blank, without NUL) and the two files as in `run_one`; then, from the
    state `w₃` those reads left, the one operation of the invocation's mode — for exactly that connection string,
    those two texts and the invocation's `destructive` — ended with an error `e` at a state `w₄` in one of the ways
    `OperationFailed` lists; and the last step, from `w₄`, printed that error's text on standard error. So what a run
    with exit code 1 did between the reads and the print is one of the listed cases, and nothing else. This does not
    say what PostgreSQL did with the statements or the ROLLBACK, nor that the cases exclude one another. -/
theorem run_one_stopped (inv : Invocation) (w w' : Void IO.RealWorld) (h : run inv w = .ok 1 w') :
    ∃ conninfo schema policies e w₁ w₂ w₃ w₄,
      (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
      IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
      IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
      OperationFailed inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ e w₄ ∧
      IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' := by
  obtain ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, hl⟩ := run_one inv w w' h
  exact ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, action_stopped _ _ _ _ _ _ _ ha, hl⟩

/-! ### The converses

The theorems above read a finished run backward. The theorems below add the other direction for the actual functions,
so that each, except `Mode.parse_name`, is an equivalence: which argument lists are accepted, how `refuse`,
`readSource` and `action` return and how `refuse` and `action` fail, and which steps make a `run` end with exit code 0,
1 or 2 or with an exception. For each of the four modes, the cases of `OperationFailed` are exactly the failed `action`s
(`action_stopped_iff`, from `Migrate.initializeDatabase_error_iff`, `Migrate.review_error_iff`,
`Migrate.adoptDatabase_error_iff` and `Migrate.migrate_error_iff`). -/

/-- The word of a mode is read back as that mode. -/
theorem Mode.parse_name (mode : Mode) : Mode.parse mode.name = some mode := by
  cases mode <;> decide

/-- The accepted argument lists, in both directions, for the actual pure `parse`: an argument list is read as the
    invocation `inv` exactly when it is the mode's word and the two paths and `inv` does not allow destructive
    changes, or it is `migrate`, the two paths and `--destructive` and `inv` is a `migrate` that allows them. -/
theorem parse_iff (args : List String) (inv : Invocation) :
    parse args = some inv ↔
      ((args = [inv.mode.name, inv.schemaPath, inv.policiesPath] ∧ inv.destructive = false) ∨
        (args = ["migrate", inv.schemaPath, inv.policiesPath, "--destructive"] ∧ inv.mode = .migrate ∧
          inv.destructive = true)) := by
  refine ⟨parse_some args inv, ?_⟩
  obtain ⟨mode, s, p, d⟩ := inv
  rintro (⟨rfl, hd⟩ | ⟨rfl, hm, hd⟩)
  · dsimp only at hd
    subst hd
    simp only [parse, Mode.parse_name, Option.map_some]
  · dsimp only at hm hd
    subst hm
    subst hd
    simp [parse]

/-- The rejected argument lists, for the actual pure `parse`: an argument list is rejected exactly when it is neither
    the word of one of the four modes followed by two arguments, nor `migrate`, two arguments and `--destructive`. -/
theorem parse_none_iff (args : List String) :
    parse args = none ↔
      ((∀ mode s p, args ≠ [Mode.name mode, s, p]) ∧ ∀ s p, args ≠ ["migrate", s, p, "--destructive"]) := by
  constructor
  · intro h
    refine ⟨fun mode s p heq => ?_, fun s p heq => ?_⟩
    · have hsome := (parse_iff args ⟨mode, s, p, false⟩).mpr (.inl ⟨heq, rfl⟩)
      rw [h] at hsome
      cases hsome
    · have hsome := (parse_iff args ⟨.migrate, s, p, true⟩).mpr (.inr ⟨heq, rfl, rfl⟩)
      rw [h] at hsome
      cases hsome
  · intro ⟨h3, h4⟩
    cases hp : parse args with
    | none => rfl
    | some inv =>
      rcases parse_some args inv hp with ⟨ha, _⟩ | ⟨ha, _, _⟩
      · exact absurd ha (h3 _ _ _)
      · exact absurd ha (h4 _ _)

/-- The actual `refuse` returns a code exactly when the code is 2 and the print of its message on standard error
    returned, from the same state to the same state. -/
theorem refuse_ok_iff (message : String) (w w' : Void IO.RealWorld) (code : UInt32) :
    refuse message w = .ok code w' ↔ (code = 2 ∧ IO.eprintln message w = .ok () w') := by
  refine ⟨refuse_success message w w' code, ?_⟩
  rintro ⟨rfl, h⟩
  unfold refuse
  rw [IOTrace.bind_of_ok h]
  rfl

/-- The actual `refuse` ends with an exception exactly when the print of its message on standard error failed with
    that exception, from the same state to the same state. -/
theorem refuse_error_iff (message : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    refuse message w = .error e w' ↔ IO.eprintln message w = .error e w' :=
  ⟨refuse_error message w w' e, fun h => by
    unfold refuse
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl h)⟩

/-- The actual `readSource` returns a text exactly when the read of that file returned that text, from the same state
    to the same state. -/
theorem readSource_some_iff (path : String) (w w' : Void IO.RealWorld) (text : String) :
    readSource path w = .ok (some text) w' ↔ IO.FS.readFile path w = .ok text w' :=
  ⟨readSource_some path w w' text, readSource_of_read path w w' text⟩

/-- The actual `readSource` returns `none` exactly when the read of that file failed, from the same state to the same
    state. -/
theorem readSource_none_iff (path : String) (w w' : Void IO.RealWorld) :
    readSource path w = .ok none w' ↔ ∃ e, IO.FS.readFile path w = .error e w' := by
  refine ⟨readSource_none path w w', ?_⟩
  rintro ⟨e, h⟩
  unfold readSource
  rw [IOTrace.bind_of_ok (toBaseIO_of_error _ _ _ _ h)]
  rfl

/-- The actual `action` returns a line exactly in the four ways `action_success` names: the one operation of the mode
    returned normally from the same state to the same state, and the line is the fixed text or the description of
    what it returned. -/
theorem action_ok_iff (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool)
    (w w' : Void IO.RealWorld) (line : String) :
    action mode conninfo sources destructive w = .ok line w' ↔
      ((mode = .init ∧ Migrate.initializeDatabase conninfo sources w = .ok () w' ∧ line = "initialized version 1") ∨
      (mode = .review ∧ ∃ r, Migrate.review conninfo sources w = .ok r w' ∧ line = describeReview r) ∨
      (mode = .adopt ∧ Migrate.adoptDatabase conninfo sources w = .ok () w' ∧ line = "adopted as version 1") ∨
      (mode = .migrate ∧ ∃ o, Migrate.migrate conninfo sources (destructive := destructive) w = .ok o w' ∧
        line = describeOutcome o)) := by
  refine ⟨action_success mode conninfo sources destructive w w' line, ?_⟩
  rintro (⟨rfl, hx, rfl⟩ | ⟨rfl, r, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, o, hx, rfl⟩)
  · exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), w', hx, rfl⟩
  · exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨r, w', hx, rfl⟩
  · exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), w', hx, rfl⟩
  · exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨o, w', hx, rfl⟩

/-- The actual `action` fails with an error exactly when the one operation of the mode failed with that error, from
    the same state to the same state. -/
theorem action_error_iff (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    action mode conninfo sources destructive w = .error e w' ↔
      ((mode = .init ∧ Migrate.initializeDatabase conninfo sources w = .error e w') ∨
      (mode = .review ∧ Migrate.review conninfo sources w = .error e w') ∨
      (mode = .adopt ∧ Migrate.adoptDatabase conninfo sources w = .error e w') ∨
      (mode = .migrate ∧ Migrate.migrate conninfo sources (destructive := destructive) w = .error e w')) := by
  refine ⟨action_error mode conninfo sources destructive w w' e, ?_⟩
  rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The actual `run` ends with exit code 0 exactly when the steps of `run_zero` happened, each from the state the one
    before left: the variable was read, present, not blank and without NUL; the two files were read; the `action`
    returned a line; and the print of that line on standard output returned. -/
theorem run_zero_iff (inv : Invocation) (w w' : Void IO.RealWorld) :
    run inv w = .ok 0 w' ↔
      ∃ conninfo schema policies line w₁ w₂ w₃ w₄,
        (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
        conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
        IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
        IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
        action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .ok line w₄ ∧
        IO.println s!"nyxis migrate: {inv.mode.name}: {line}" w₄ = .ok () w' := by
  refine ⟨run_zero inv w w', ?_⟩
  rintro ⟨conninfo, schema, policies, line, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, hl⟩
  unfold run
  rw [IOTrace.bind_of_ok hg]
  simp only [he, hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [IOTrace.bind_of_ok (readSource_of_read _ _ _ _ hs)]
  dsimp only
  rw [IOTrace.bind_of_ok (readSource_of_read _ _ _ _ hp)]
  dsimp only
  rw [IOTrace.bind_of_ok (toBaseIO_of_ok _ _ _ _ ha)]
  dsimp only
  rw [IOTrace.bind_of_ok hl]
  rfl

/-- The actual `run` ends with exit code 1 exactly when the steps of `run_one` happened, each from the state the one
    before left (`run_one` and `run_failed` as one statement). -/
theorem run_one_iff (inv : Invocation) (w w' : Void IO.RealWorld) :
    run inv w = .ok 1 w' ↔
      ∃ conninfo schema policies e w₁ w₂ w₃ w₄,
        (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
        conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
        IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
        IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
        action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .error e w₄ ∧
        IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' :=
  ⟨run_one inv w w', fun ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, hl⟩ =>
    run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schema policies e hg he hn hs hp ha hl⟩

/-- The actual `run` ends with exit code 2 exactly in the four ways of `run_two`, each step from the state the one
    before left. Unlike `run_two`, the two cases about the files also say that the variable was not blank and held no
    NUL (a blank variable is refused before any file is read), which is what makes the converse hold. -/
theorem run_two_iff (inv : Invocation) (w w' : Void IO.RealWorld) :
    run inv w = .ok 2 w' ↔
      ((∃ w₁, (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok none w₁ ∧
        IO.eprintln "nyxis migrate failed: NYXIS_DATABASE_URL is required" w₁ = .ok () w') ∨
      ∃ conninfo w₁, (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
        (((conninfo.trimAscii.isEmpty = true ∨ conninfo.contains '\x00' = true) ∧
            IO.eprintln "nyxis migrate failed: NYXIS_DATABASE_URL is invalid" w₁ = .ok () w') ∨
          (conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
            ((∃ e w₂, IO.FS.readFile inv.schemaPath w₁ = .error e w₂ ∧
                IO.eprintln "nyxis migrate failed: the schema file cannot be read" w₂ = .ok () w') ∨
              ∃ schema e w₂ w₃, IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
                IO.FS.readFile inv.policiesPath w₂ = .error e w₃ ∧
                IO.eprintln "nyxis migrate failed: the policies file cannot be read" w₃ = .ok () w')))) := by
  constructor
  · intro h
    unfold run at h
    obtain ⟨o, w₁, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases o with
    | none => exact .inl ⟨w₁, hg, (refuse_success _ _ _ _ h).2⟩
    | some conninfo =>
      refine .inr ⟨conninfo, w₁, hg, ?_⟩
      dsimp only at h
      split at h
      · rename_i hv
        exact .inl ⟨by simpa only [Bool.or_eq_true] using hv, (refuse_success _ _ _ _ h).2⟩
      · rename_i hv
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv
        refine .inr ⟨hv.1, hv.2, ?_⟩
        obtain ⟨os, w₂, hs, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
        cases os with
        | none =>
          obtain ⟨e, he⟩ := readSource_none _ _ _ hs
          exact .inl ⟨e, w₂, he, (refuse_success _ _ _ _ h).2⟩
        | some schema =>
          dsimp only at h
          obtain ⟨op, w₃, hp, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
          cases op with
          | none =>
            obtain ⟨e, he⟩ := readSource_none _ _ _ hp
            exact .inr ⟨schema, e, w₂, w₃, readSource_some _ _ _ _ hs, he, (refuse_success _ _ _ _ h).2⟩
          | some policies =>
            dsimp only at h
            obtain ⟨r, w₄, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            rcases toBaseIO_ok _ _ _ _ hr with ⟨line, rfl, _⟩ | ⟨e, rfl, _⟩
            · dsimp only at h
              obtain ⟨u, w₅, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
              cases h
            · dsimp only at h
              obtain ⟨u, w₅, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
              cases h
  · rintro (⟨w₁, hg, hl⟩ | ⟨conninfo, w₁, hg, ⟨hv, hl⟩ | ⟨he, hn, hrest⟩⟩)
    · unfold run
      rw [IOTrace.bind_of_ok hg]
      exact (refuse_ok_iff _ _ _ _).mpr ⟨rfl, hl⟩
    · unfold run
      rw [IOTrace.bind_of_ok hg]
      have hor : (conninfo.trimAscii.isEmpty || conninfo.contains '\x00') = true := by
        simpa only [Bool.or_eq_true] using hv
      simp only [hor, ↓reduceIte]
      exact (refuse_ok_iff _ _ _ _).mpr ⟨rfl, hl⟩
    · unfold run
      rw [IOTrace.bind_of_ok hg]
      simp only [he, hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rcases hrest with ⟨e, w₂, hs, hl⟩ | ⟨schema, e, w₂, w₃, hs, hp, hl⟩
      · rw [IOTrace.bind_of_ok ((readSource_none_iff _ _ _).mpr ⟨e, hs⟩)]
        exact (refuse_ok_iff _ _ _ _).mpr ⟨rfl, hl⟩
      · rw [IOTrace.bind_of_ok (readSource_of_read _ _ _ _ hs)]
        dsimp only
        rw [IOTrace.bind_of_ok ((readSource_none_iff _ _ _).mpr ⟨e, hp⟩)]
        exact (refuse_ok_iff _ _ _ _).mpr ⟨rfl, hl⟩

/-- The actual `main` returns an exit code exactly in the two ways of `main_code`: the arguments were rejected, the
    code is 2 and the print of the usage line on standard error returned; or they were accepted and the actual `run`
    of that invocation returned that code, from the same state to the same state. -/
theorem main_code_iff (args : List String) (w w' : Void IO.RealWorld) (code : UInt32) :
    main args w = .ok code w' ↔
      ((parse args = none ∧ code = 2 ∧ IO.eprintln usage w = .ok () w') ∨
        ∃ inv, parse args = some inv ∧ run inv w = .ok code w') := by
  refine ⟨main_code args w w' code, ?_⟩
  rintro (⟨hp, hc, hl⟩ | ⟨inv, hp, hr⟩)
  · unfold main
    simp only [hp]
    exact (refuse_ok_iff _ _ _ _).mpr ⟨hc, hl⟩
  · unfold main
    simp only [hp]
    exact hr

/-- The actual `run` ends with an exception exactly in the ways of `run_error`, each step from the state the one before
    left: the variable was read, and then the print of one of the four refusals on standard error, of the line of a
    returned `action` on standard output, or of the line of a failed `action` on standard error failed with that
    exception. Unlike `run_error`, the cases after the check of the variable also say that the variable was not blank
    and held no NUL (a blank variable is refused before any file is read), which is what makes the converse hold. So
    a failed print in any of these places, after those steps, ends the run with that exception. -/
theorem run_error_iff (inv : Invocation) (w w' : Void IO.RealWorld) (e : IO.Error) :
    run inv w = .error e w' ↔
      ((∃ w₁, (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok none w₁ ∧
        IO.eprintln "nyxis migrate failed: NYXIS_DATABASE_URL is required" w₁ = .error e w') ∨
      ∃ conninfo w₁, (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
        (((conninfo.trimAscii.isEmpty = true ∨ conninfo.contains '\x00' = true) ∧
            IO.eprintln "nyxis migrate failed: NYXIS_DATABASE_URL is invalid" w₁ = .error e w') ∨
          (conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
            ((∃ e₀ w₂, IO.FS.readFile inv.schemaPath w₁ = .error e₀ w₂ ∧
                IO.eprintln "nyxis migrate failed: the schema file cannot be read" w₂ = .error e w') ∨
              ∃ schema w₂, IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
                ((∃ e₀ w₃, IO.FS.readFile inv.policiesPath w₂ = .error e₀ w₃ ∧
                    IO.eprintln "nyxis migrate failed: the policies file cannot be read" w₃ = .error e w') ∨
                  ∃ policies w₃, IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
                    ((∃ line w₄, action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .ok line w₄ ∧
                        IO.println s!"nyxis migrate: {inv.mode.name}: {line}" w₄ = .error e w') ∨
                      ∃ e₀ w₄, action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .error e₀ w₄ ∧
                        IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e₀}" w₄ = .error e w')))))) := by
  constructor
  · intro h
    unfold run at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨o, w₁, hg, h⟩
    · exact absurd hx (IOTrace.baseIO_ne_error _ w w' e)
    cases o with
    | none => exact .inl ⟨w₁, hg, refuse_error _ _ _ _ h⟩
    | some conninfo =>
      refine .inr ⟨conninfo, w₁, hg, ?_⟩
      dsimp only at h
      split at h
      · rename_i hv
        exact .inl ⟨by simpa only [Bool.or_eq_true] using hv, refuse_error _ _ _ _ h⟩
      · rename_i hv
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv
        refine .inr ⟨hv.1, hv.2, ?_⟩
        rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨os, w₂, hs, h⟩
        · exact absurd hx (readSource_ne_error _ _ _ _)
        cases os with
        | none =>
          obtain ⟨e₀, he⟩ := readSource_none _ _ _ hs
          exact .inl ⟨e₀, w₂, he, refuse_error _ _ _ _ h⟩
        | some schema =>
          refine .inr ⟨schema, w₂, readSource_some _ _ _ _ hs, ?_⟩
          dsimp only at h
          rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨op, w₃, hp, h⟩
          · exact absurd hx (readSource_ne_error _ _ _ _)
          cases op with
          | none =>
            obtain ⟨e₀, he⟩ := readSource_none _ _ _ hp
            exact .inl ⟨e₀, w₃, he, refuse_error _ _ _ _ h⟩
          | some policies =>
            refine .inr ⟨policies, w₃, readSource_some _ _ _ _ hp, ?_⟩
            dsimp only at h
            rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨r, w₄, hr, h⟩
            · exact absurd hx (toBaseIO_ne_error _ _ _ _)
            rcases toBaseIO_ok _ _ _ _ hr with ⟨line, rfl, hx⟩ | ⟨e₀, rfl, hx⟩
            · dsimp only at h
              rcases (IOTrace.bind_error _ _ _ _ _).mp h with hl | ⟨_, _, _, h⟩
              · exact .inl ⟨line, w₄, hx, hl⟩
              · cases h
            · dsimp only at h
              rcases (IOTrace.bind_error _ _ _ _ _).mp h with hl | ⟨_, _, _, h⟩
              · exact .inr ⟨e₀, w₄, hx, hl⟩
              · cases h
  · rintro (⟨w₁, hg, hl⟩ | ⟨conninfo, w₁, hg, ⟨hv, hl⟩ | ⟨he, hn, hrest⟩⟩)
    · unfold run
      rw [IOTrace.bind_of_ok hg]
      exact (refuse_error_iff _ _ _ _).mpr hl
    · unfold run
      rw [IOTrace.bind_of_ok hg]
      have hor : (conninfo.trimAscii.isEmpty || conninfo.contains '\x00') = true := by
        simpa only [Bool.or_eq_true] using hv
      simp only [hor, ↓reduceIte]
      exact (refuse_error_iff _ _ _ _).mpr hl
    · unfold run
      rw [IOTrace.bind_of_ok hg]
      simp only [he, hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rcases hrest with ⟨e₀, w₂, hs, hl⟩ | ⟨schema, w₂, hs, hrest⟩
      · rw [IOTrace.bind_of_ok ((readSource_none_iff _ _ _).mpr ⟨e₀, hs⟩)]
        exact (refuse_error_iff _ _ _ _).mpr hl
      rw [IOTrace.bind_of_ok (readSource_of_read _ _ _ _ hs)]
      dsimp only
      rcases hrest with ⟨e₀, w₃, hp, hl⟩ | ⟨policies, w₃, hp, hrest⟩
      · rw [IOTrace.bind_of_ok ((readSource_none_iff _ _ _).mpr ⟨e₀, hp⟩)]
        exact (refuse_error_iff _ _ _ _).mpr hl
      rw [IOTrace.bind_of_ok (readSource_of_read _ _ _ _ hp)]
      dsimp only
      rcases hrest with ⟨line, w₄, ha, hl⟩ | ⟨e₀, w₄, ha, hl⟩
      · rw [IOTrace.bind_of_ok (toBaseIO_of_ok _ _ _ _ ha)]
        dsimp only
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hl)
      · rw [IOTrace.bind_of_ok (toBaseIO_of_error _ _ _ _ ha)]
        dsimp only
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hl)

/-- The actual `main` ends with an exception exactly in the two ways of `main_error`: the arguments were rejected and
    the print of the usage line on standard error failed with that exception; or they were accepted and the actual
    `run` of that invocation ended with that exception, from the same state to the same state. -/
theorem main_error_iff (args : List String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    main args w = .error e w' ↔
      ((parse args = none ∧ IO.eprintln usage w = .error e w') ∨
        ∃ inv, parse args = some inv ∧ run inv w = .error e w') := by
  refine ⟨main_error args w w' e, ?_⟩
  rintro (⟨hp, hl⟩ | ⟨inv, hp, hr⟩)
  · unfold main
    simp only [hp]
    exact (refuse_error_iff _ _ _ _).mpr hl
  · unfold main
    simp only [hp]
    exact hr

/-- The cases of `OperationFailed` are exactly the failed `action`s, for each of the four modes: the actual `action`
    of a mode fails with the error `e` from the state `w` to the state `w'` exactly when one of the cases
    `OperationFailed` lists for that mode holds (`action_stopped` with its converse, by
    `Migrate.initializeDatabase_error_iff`, `Migrate.review_error_iff`, `Migrate.adoptDatabase_error_iff` and
    `Migrate.migrate_error_iff`). -/
theorem action_stopped_iff (mode : Mode) (conninfo : String)
    (sources : Migrate.Sources) (destructive : Bool) (w w' : Void IO.RealWorld) (e : IO.Error) :
    action mode conninfo sources destructive w = .error e w' ↔
      OperationFailed mode conninfo sources destructive w e w' := by
  refine ⟨action_stopped mode conninfo sources destructive w w' e, ?_⟩
  intro h
  cases mode with
  | init =>
    exact (action_error_iff _ _ _ _ _ _ _).mpr
      (.inl ⟨rfl, (Migrate.initializeDatabase_error_iff conninfo sources w w' e).mpr h⟩)
  | review =>
    exact (action_error_iff _ _ _ _ _ _ _).mpr
      (.inr (.inl ⟨rfl, (Migrate.review_error_iff conninfo sources w w' e).mpr h⟩))
  | adopt =>
    exact (action_error_iff _ _ _ _ _ _ _).mpr
      (.inr (.inr (.inl ⟨rfl, (Migrate.adoptDatabase_error_iff conninfo sources w w' e).mpr h⟩)))
  | migrate =>
    exact (action_error_iff _ _ _ _ _ _ _).mpr
      (.inr (.inr (.inr ⟨rfl, (Migrate.migrate_error_iff conninfo sources destructive w w' e).mpr h⟩)))

/-- `run_one_stopped` with its converse, for an invocation of any of the four modes: the actual `run` ends with exit
    code 1 exactly when the variable and the two files were read as in `run_one`, the one operation of the mode then
    ended with an error in one of the ways `OperationFailed` lists, and the print of the line carrying that error's text on standard
    error returned — each step from the state the one before left. So every listed failure, after those reads and
    followed by the returned print of the line carrying its error's text, ends the run with exit code 1. Nothing is said about what PostgreSQL did with the
    statements or the ROLLBACK. -/
theorem run_one_stopped_iff (inv : Invocation) (w w' : Void IO.RealWorld) :
    run inv w = .ok 1 w' ↔
      ∃ conninfo schema policies e w₁ w₂ w₃ w₄,
        (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
        conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
        IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
        IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
        OperationFailed inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ e w₄ ∧
        IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' := by
  refine ⟨run_one_stopped inv w w', ?_⟩
  rintro ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, hstop, hl⟩
  exact run_failed inv w w₁ w₂ w₃ w₄ w' conninfo schema policies e hg he hn hs hp
    ((action_stopped_iff _ _ _ _ _ _ _).mpr hstop) hl

/-! ### What the error text holds

`run_one_stopped` says where a run with exit code 1 stopped. The theorems below read the error itself out of those
cases, for the actual `action` and the actual `run`: it is always an `IO.userError`, and its text is one of the fixed
texts of `fixedErrors` or one of four texts built by pure functions (`ErrorText`). -/

/-- The fixed texts among the errors of a failed operation. An error libpq raised, a result PostgreSQL answered with
    an unexpected status and a value that could not be read all arrive as one of these: what libpq or PostgreSQL said
    is in none of them. -/
def fixedErrors : List String :=
  ["the sources do not parse", "the schema cannot be laid out", "the declared defaults cannot be stored",
   "the applied sources do not parse", "the applied sources are malformed", "the database has no applied sources",
   "the database already has applied sources", "the database cannot be described", "database statement failed",
   "migration failed: a statement of the migration failed (the existing rows may not satisfy the new sources)",
   "migration stopped: the applied sources changed while the migration was being prepared (run it again)",
   "adoption stopped: the tables changed while the adoption was being prepared (run it again)",
   "PostgreSQL connection input contains NUL", "PostgreSQL connection failed", "PostgreSQL client failure",
   "PostgreSQL input contains NUL", "PostgreSQL unexpected result status",
   "PostgreSQL schema initialization failed", "Invalid PostgreSQL SELECT result",
   "PostgreSQL transaction requires idle connection", "PostgreSQL transaction command failed",
   "PostgreSQL transaction state mismatch", "PostgreSQL transaction is not healthy"]

/-- The three built texts of a migration that read applied sources parsing to `old`, for the new schema `schema` and
    its declared defaults `declared`. Either the actual pure `Migrate.plan` of the difference returned an error and
    the text is `migration rejected: ` followed by that error; or it returned changes, and the text is the fixed
    rejection followed by the descriptions (`Migrate.Change.describe`) of the destructive ones, or it is the text of
    the row check, which holds the id of one table of `Migrate.checkedTables` of those changes and nothing read from
    that table. -/
def MigrationText (schema : Authz.Schema) (declared : List (Db.Table × Db.Column × String)) (old : Authz.Schema)
    (m : String) : Prop :=
  (∃ reason, Migrate.plan old schema declared = .error reason ∧ m = "migration rejected: " ++ reason) ∨
  ∃ changes commands, Migrate.plan old schema declared = .ok (changes, commands) ∧
    (m = "migration rejected: destructive changes need the explicit designation: " ++
        "; ".intercalate ((changes.filter (·.destructive)).map Migrate.Change.describe) ∨
      ∃ table ∈ Migrate.checkedTables changes,
        m = "migration failed: an existing row of " ++ table.id ++ " does not satisfy the new sources")

/-- The texts the error of a failed operation on the sources `sources` can have. One of `fixedErrors`; or the sources
    parsed, their defaults were stored, some connection read the applied history as `current` (`Migrate.HistoryRead`,
    for some history `seen`, the one the early locks are computed from; nothing here ties it to a read), `current` parsed, and the text is a `MigrationText` of the two schemas; or the sources parsed, their schema was
    laid out as `commands`, some connection compared the two descriptions of an adoption (`Migrate.Compared`), and
    the text is the fixed rejection followed by `Migrate.difference` of the two descriptions. The connection string
    is an argument of none of these, and neither is a value of a row of a table of the application. -/
def ErrorText (sources : Migrate.Sources) (m : String) : Prop :=
  m ∈ fixedErrors ∨
  (∃ schema policies declared conn seen version current w wr old oldPolicies,
    Migrate.parse sources = .ok (schema, policies) ∧ Migrate.defaults sources = .ok declared ∧
    Migrate.HistoryRead conn sources schema declared seen version current w wr ∧
    Migrate.parse current = .ok (old, oldPolicies) ∧ MigrationText schema declared old m) ∨
  ∃ schema policies commands conn actual expected w w',
    Migrate.parse sources = .ok (schema, policies) ∧ PostgresInit.plan schema = .ok commands ∧
    Migrate.Compared conn commands actual expected w w' ∧
    m = "adoption rejected: the database does not match the sources: " ++ Migrate.difference expected actual

private def Fx (e : IO.Error) : Prop := ∃ m, m ∈ fixedErrors ∧ e = IO.userError m

private theorem fx (m : String) (h : m ∈ fixedErrors) : Fx (IO.userError m) := ⟨m, h, rfl⟩

private theorem fx_exec {conn} {sql : String} {ps : Array String} {st} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Postgres.exec conn sql ps st w = .error e w') : Fx e := by
  rcases Postgres.exec_error conn sql ps st w w' e h with ⟨_, he, _⟩ | ⟨_, wf, hf, _⟩
  · rw [he]; exact fx _ (by simp [fixedErrors])
  · cases hf <;> exact fx _ (by simp [fixedErrors])

private theorem fx_status {conn : LeanPq.Handle} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : (Postgres.driver conn).status w = .error e w') : Fx e := by
  rw [((Postgres.driver_status_error_iff conn w w' e).mp h).1]
  exact fx _ (by simp [fixedErrors])

private theorem fx_command {conn : LeanPq.Handle} {sql : String} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : (Postgres.driver conn).command sql w = .error e w') : Fx e := by
  rcases (Postgres.driver_command_error_iff conn sql w w' e).mp h with hx | ⟨_, _, _, _, he, _⟩
  · exact fx_exec hx
  · rw [he]; exact fx _ (by simp [fixedErrors])

private theorem fx_control {conn : LeanPq.Handle} {sql tag : String} {expected} {w w' : Void IO.RealWorld}
    {e : IO.Error} (h : Postgres.ControlFailed (Postgres.driver conn) sql tag expected w e w') : Fx e := by
  cases h with
  | command hc => exact fx_command hc
  | tag _ _ => exact fx _ (by simp [fixedErrors])
  | status _ hs => exact fx_status hs
  | state _ _ _ => exact fx _ (by simp [fixedErrors])

private theorem fx_connect {conninfo : String} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Postgres.connect conninfo w = .error e w') : Fx e := by
  obtain ⟨wf, hq, _⟩ := Postgres.connect_error conninfo w w' e h
  cases Postgres.connectQuietly_error conninfo w wf e hq <;> exact fx _ (by simp [fixedErrors])

private theorem fx_create {conn : LeanPq.Handle} {command : PostgresSql.Command} {w w' : Void IO.RealWorld}
    {e : IO.Error} (h : (PostgresInit.driver conn).create command w = .error e w') : Fx e := by
  rcases PostgresInit.driver_create_error conn command w w' e h with hx | ⟨_, _, _, hn⟩
  · exact fx_exec hx
  · rw [((Internal.native_error_iff _ _ _ _ _).mp hn).1]; exact fx _ (by simp [fixedErrors])

private theorem fx_issue {conn : LeanPq.Handle} {commands : List (PostgresSql.Command × String)}
    {w w' : Void IO.RealWorld} {e : IO.Error} (h : Migrate.IssueFailed conn commands w e w') : Fx e := by
  induction h with
  | error hc => exact fx_create hc
  | tag _ _ => exact fx _ (by simp [fixedErrors])
  | later _ _ ih => exact ih

private theorem fx_wraps {α : Type} {call : EIO LeanPq.Error α} {field : IO α}
    (hw : Internal.Wraps "Invalid PostgreSQL SELECT result" call field) {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : field w = .error e w') : Fx e := by
  rw [((hw.2 w w' e).mp h).1]
  exact fx _ (by simp [fixedErrors])

private theorem fx_value {message : String} (hm : message ∈ fixedErrors) {r : LeanPq.Extern.PGresult}
    {row column : Int} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.ValueRefused message (PostgresResult.reader r) row column w e w') : Fx e := by
  unfold Migrate.ValueRefused at h
  rcases h with hn | ⟨_, _, _, ⟨_, he, _⟩ | ⟨_, hv | ⟨_, _, _, hb | ⟨_, _, _, he⟩⟩⟩⟩
  · exact fx_wraps (PostgresResult.reader_isNull r row column) hn
  · rw [he]; exact fx _ hm
  · exact fx_wraps (PostgresResult.reader_value r row column) hv
  · exact fx_wraps (PostgresResult.reader_byteLength r row column) hb
  · rw [he]; exact fx _ hm

private theorem fx_latest {conn : LeanPq.Handle} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.LatestFailed conn w e w') : Fx e := by
  cases Migrate.latest_error conn w w' e h with
  | select hx => exact fx_exec hx
  | columns _ hc => exact fx_wraps (PostgresResult.reader_columnCount _) hc
  | rows _ _ hr => exact fx_wraps (PostgresResult.reader_rowCount _) hr
  | absent _ _ _ _ => exact fx _ (by simp [fixedErrors])
  | version _ _ _ hv => exact fx_value (by simp [fixedErrors]) hv
  | number _ _ _ _ _ => exact fx _ (by simp [fixedErrors])
  | schema _ _ _ _ _ hv => exact fx_value (by simp [fixedErrors]) hv
  | policies _ _ _ _ _ _ hv => exact fx_value (by simp [fixedErrors]) hv

private theorem fx_describe {conn : LeanPq.Handle} {ns : String} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.DescribeFailed conn ns w e w') : Fx e := by
  cases Migrate.describe_error conn ns w w' e h with
  | select hx => exact fx_exec hx
  | columns _ hc => exact fx_wraps (PostgresResult.reader_columnCount _) hc
  | shape _ _ _ => exact fx _ (by simp [fixedErrors])
  | rows _ _ hr => exact fx_wraps (PostgresResult.reader_rowCount _) hr
  | item _ _ _ _ _ hv => exact fx_value (by simp [fixedErrors]) hv

private theorem fx_unrecorded {conn : LeanPq.Handle} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.UnrecordedRefused conn w e w') : Fx e := by
  unfold Migrate.UnrecordedRefused at h
  rcases h with hx | ⟨_, _, _, hr | ⟨_, _, _, ⟨_, he, _⟩ | ⟨_, hv | ⟨_, _, _, he⟩⟩⟩⟩
  · exact fx_exec hx
  · exact fx_wraps (PostgresResult.reader_rowCount _) hr
  · rw [he]; exact fx _ (by simp [fixedErrors])
  · exact fx_value (by simp [fixedErrors]) hv
  · rw [he]; exact fx _ (by simp [fixedErrors])

private theorem fx_lock {conn : LeanPq.Handle} {seen : String} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.LockRefused conn seen w e w') : Fx e :=
  fx_exec h.2

private theorem fx_tablesRead {conn : LeanPq.Handle} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.TablesReadRefused conn w e w') : Fx e := by
  unfold Migrate.TablesReadRefused at h
  rcases h with hx | ⟨_, _, _, hr | ⟨_, _, _, ⟨_, he, _⟩ | ⟨_, hv⟩⟩⟩
  · exact fx_exec hx
  · exact fx_wraps (PostgresResult.reader_rowCount _) hr
  · rw [he]; exact fx _ (by simp [fixedErrors])
  · exact fx_value (by simp [fixedErrors]) hv

private theorem fx_compare {conn : LeanPq.Handle} {commands : List (PostgresSql.Command × String)}
    {w w' : Void IO.RealWorld} {e : IO.Error} (h : Migrate.CompareRefused conn commands w e w') : Fx e := by
  unfold Migrate.CompareRefused at h
  rcases h with hd | ⟨_, _, _, hs | ⟨_, _, _, hc | ⟨_, _, _, hi | ⟨_, _, hd | ⟨_, _, _, hr⟩⟩⟩⟩⟩
  · exact fx_describe hd
  · exact fx_exec hs
  · exact fx_exec hc
  · exact fx_issue hi
  · exact fx_describe hd
  · exact fx_exec hr

private theorem fx_tail {conn : LeanPq.Handle} {w₃ wf : Void IO.RealWorld} {e : IO.Error}
    (h : (Postgres.driver conn).status w₃ = .error e wf ∨
      (∃ actual, (Postgres.driver conn).status w₃ = .ok actual wf ∧ actual ≠ .inTransaction ∧
        e = IO.userError "PostgreSQL transaction is not healthy") ∨
      ∃ w₄, (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
        Postgres.ControlFailed (Postgres.driver conn) "COMMIT" "COMMIT" .idle w₄ e wf) : Fx e := by
  rcases h with hs | ⟨_, _, _, he⟩ | ⟨_, _, hc⟩
  · exact fx_status hs
  · rw [he]; exact fx _ (by simp [fixedErrors])
  · exact fx_control hc

private theorem fx_readLatest {conninfo : String} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.readLatest conninfo w = .error e w') : Fx e := by
  rcases (Migrate.readLatest_error_iff conninfo w w' e).mp h with hc | ⟨conn, _, _, hs | ⟨_, _, _, he⟩ | ⟨_, _, _, hr, _⟩⟩
  · exact fx_connect hc
  · exact fx_status hs
  · rw [he]; exact fx _ (by simp [fixedErrors])
  · unfold Migrate.ReviewStopped at hr
    rcases hr with hb | ⟨_, _, _, _, hr | ⟨_, _, _, _, ht⟩⟩
    · exact fx_control hb
    · unfold Migrate.ReviewRefused at hr
      rcases hr with hx | ⟨_, _, _, hl⟩
      · exact fx_exec hx
      · exact fx_latest hl
    · exact fx_tail ht

private theorem fx_readTables {conninfo : String} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.readTables conninfo w = .error e w') : Fx e := by
  rcases (Migrate.readTables_error_iff conninfo w w' e).mp h with
    hc | ⟨conn, _, _, hs | ⟨_, _, _, he⟩ | ⟨_, _, _, hr, _⟩⟩
  · exact fx_connect hc
  · exact fx_status hs
  · rw [he]; exact fx _ (by simp [fixedErrors])
  · unfold Migrate.PrepareStopped at hr
    rcases hr with hb | ⟨_, _, _, _, hr | ⟨_, _, _, ht⟩⟩
    · exact fx_control hb
    · unfold Migrate.PrepareRefused at hr
      rcases hr with hx | ⟨_, _, _, hu | ⟨_, _, hk⟩⟩
      · exact fx_exec hx
      · exact fx_unrecorded hu
      · exact fx_tablesRead hk
    · exact fx_tail ht

private theorem adopt_text {conn : LeanPq.Handle} {commands : List (PostgresSql.Command × String)}
    {sources : Migrate.Sources} {seen : String} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.AdoptRefused conn commands sources seen w e w') :
    Fx e ∨ ∃ actual expected wk, Migrate.Compared conn commands actual expected wk w' ∧
      e = IO.userError ("adoption rejected: the database does not match the sources: " ++
        Migrate.difference expected actual) := by
  cases h with
  | lock h => exact .inl (fx_lock h)
  | recorded _ h => exact .inl (fx_unrecorded h)
  | read _ _ h => exact .inl (fx_tablesRead h)
  | changed _ _ _ _ => exact .inl (fx _ (by simp [fixedErrors]))
  | compare _ _ _ h => exact .inl (fx_compare h)
  | differ _ _ _ hc _ => exact .inr ⟨_, _, _, hc, rfl⟩
  | record _ _ _ _ h => exact .inl (fx_issue h)

private theorem rows_text {conn : LeanPq.Handle} {schema : Authz.Schema} {shape : PostgresShape.Shape}
    {table : Db.Table} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.RowsRefused conn schema shape table w e w') :
    Fx e ∨ e = IO.userError
      ("migration failed: an existing row of " ++ table.id ++ " does not satisfy the new sources") := by
  unfold Migrate.RowsRefused at h
  rcases h with ⟨_, _, he, _⟩ | ⟨_, _, hx | ⟨_, _, _, he, _⟩⟩
  · rw [he]; exact .inl (fx _ (by simp [fixedErrors]))
  · exact .inl (fx_exec hx)
  · exact .inr he

private theorem check_text {conn : LeanPq.Handle} {schema : Authz.Schema} {shape : PostgresShape.Shape}
    {tables : List Db.Table} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.CheckFailed conn schema shape tables w e w') :
    Fx e ∨ ∃ table ∈ tables, e = IO.userError
      ("migration failed: an existing row of " ++ table.id ++ " does not satisfy the new sources") := by
  induction h with
  | layout _ => exact .inl (fx _ (by simp [fixedErrors]))
  | lock _ hx => exact .inl (fx_exec hx)
  | rows _ _ hr =>
    rcases rows_text hr with hf | he
    · exact .inl hf
    · exact .inr ⟨_, by simp, he⟩
  | later _ _ _ _ ih =>
    rcases ih with hf | ⟨t, ht, he⟩
    · exact .inl hf
    · exact .inr ⟨t, by simp [ht], he⟩

private theorem migrate_text {conn : LeanPq.Handle} {sources : Migrate.Sources} {destructive : Bool}
    {schema : Authz.Schema} {declared : List (Db.Table × Db.Column × String)} {shape : PostgresShape.Shape}
    {seen : Nat × Migrate.Sources} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Migrate.MigrateRefused conn sources destructive schema declared shape seen w e w') :
    Fx e ∨ ∃ m version current wr old oldPolicies, e = IO.userError m ∧
      Migrate.HistoryRead conn sources schema declared seen version current w wr ∧
      Migrate.parse current = .ok (old, oldPolicies) ∧ MigrationText schema declared old m := by
  unfold Migrate.MigrateRefused at h
  rcases h with hx | ⟨_, _, _, hf⟩ | ⟨_, _, _, _, _, hl⟩ | ⟨version, current, wr, hh, _, ⟨_, he, _⟩ |
    ⟨_, ⟨_, _, he, _⟩ | ⟨old, oldPolicies, hp, ⟨reason, hpl, he, _⟩ | ⟨changes, commands, hpl, hr⟩⟩⟩⟩
  · exact .inl (fx_exec hx)
  · exact .inl (fx_issue hf)
  · exact .inl (fx_latest hl)
  · rw [he]; exact .inl (fx _ (by simp [fixedErrors]))
  · rw [he]; exact .inl (fx _ (by simp [fixedErrors]))
  · exact .inr ⟨_, version, current, wr, old, oldPolicies, he, hh, hp, .inl ⟨reason, hpl, rfl⟩⟩
  · unfold Migrate.PlanRefused at hr
    rcases hr with ⟨_, _, he, _⟩ | ⟨_, ⟨_, _, he⟩ | ⟨_, _, hc | ⟨_, _, hi⟩⟩⟩
    · exact .inr ⟨_, version, current, wr, old, oldPolicies, he, hh, hp, .inr ⟨changes, commands, hpl, .inl rfl⟩⟩
    · rw [he]; exact .inl (fx _ (by simp [fixedErrors]))
    · rcases check_text hc with hf | ⟨table, ht, he⟩
      · exact .inl hf
      · exact .inr ⟨_, version, current, wr, old, oldPolicies, he, hh, hp,
          .inr ⟨changes, commands, hpl, .inr ⟨table, ht, rfl⟩⟩⟩
    · exact .inl (fx_issue hi)

private theorem operation_text {mode : Mode} {conninfo : String} {sources : Migrate.Sources} {destructive : Bool}
    {w w' : Void IO.RealWorld} {e : IO.Error} (h : OperationFailed mode conninfo sources destructive w e w') :
    ∃ m, e = IO.userError m ∧ ErrorText sources m := by
  have fixed : ∀ {e : IO.Error}, Fx e → ∃ m, e = IO.userError m ∧ ErrorText sources m :=
    fun ⟨m, hm, he⟩ => ⟨m, he, .inl hm⟩
  have text : ∀ {e : IO.Error} (m : String), e = IO.userError m → m ∈ fixedErrors →
      ∃ m, e = IO.userError m ∧ ErrorText sources m := fun m he hm => ⟨m, he, .inl hm⟩
  cases mode with
  | init =>
    unfold OperationFailed at h
    rcases h with ⟨_, _, he, _⟩ | ⟨_, _, _, _, _, he, _⟩ |
      ⟨_, _, _, _, _, hc | ⟨_, _, _, hs | ⟨_, _, _, he⟩ | ⟨_, _, _, hi, _⟩⟩⟩
    · exact text _ he (by simp [fixedErrors])
    · exact text _ he (by simp [fixedErrors])
    · exact fixed (fx_connect hc)
    · exact fixed (fx_status hs)
    · exact text _ he (by simp [fixedErrors])
    · unfold Migrate.InitializeStopped at hi
      rcases hi with hb | ⟨_, _, _, _, hi | ⟨_, _, ht⟩⟩
      · exact fixed (fx_control hb)
      · exact fixed (fx_issue hi)
      · exact fixed (fx_tail ht)
  | review =>
    unfold OperationFailed at h
    rcases h with ⟨_, _, he, _⟩ | ⟨_, _, _, _, _, he, _⟩ |
      ⟨_, _, _, _, _, hc | ⟨_, _, _, hs | ⟨_, _, _, he⟩ | ⟨_, _, _, hr, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he⟩⟩⟩
    · exact text _ he (by simp [fixedErrors])
    · exact text _ he (by simp [fixedErrors])
    · exact fixed (fx_connect hc)
    · exact fixed (fx_status hs)
    · exact text _ he (by simp [fixedErrors])
    · unfold Migrate.ReviewStopped at hr
      rcases hr with hb | ⟨_, _, _, _, hr | ⟨_, _, _, _, ht⟩⟩
      · exact fixed (fx_control hb)
      · unfold Migrate.ReviewRefused at hr
        rcases hr with hx | ⟨_, _, _, hl⟩
        · exact fixed (fx_exec hx)
        · exact fixed (fx_latest hl)
      · exact fixed (fx_tail ht)
    · exact text _ he (by simp [fixedErrors])
  | adopt =>
    unfold OperationFailed at h
    rcases h with ⟨_, _, he, _⟩ | ⟨_, _, _, _, _, he, _⟩ |
      ⟨schema, policies, commands, hp, hpl, hr | ⟨_, _, _, hc | ⟨conn, _, _, hs | ⟨_, _, _, he⟩ |
        ⟨_, wf, _, ha, _⟩⟩⟩⟩
    · exact text _ he (by simp [fixedErrors])
    · exact text _ he (by simp [fixedErrors])
    · exact fixed (fx_readTables hr)
    · exact fixed (fx_connect hc)
    · exact fixed (fx_status hs)
    · exact text _ he (by simp [fixedErrors])
    · unfold Migrate.AdoptStopped at ha
      rcases ha with hb | ⟨_, _, _, _, hr | ⟨_, _, ht⟩⟩
      · exact fixed (fx_control hb)
      · rcases adopt_text hr with hf | ⟨actual, expected, wk, hcmp, he⟩
        · exact fixed hf
        · exact ⟨_, he, .inr (.inr ⟨schema, policies, commands, conn, actual, expected, wk, wf, hp, hpl, hcmp, rfl⟩)⟩
      · exact fixed (fx_tail ht)
  | migrate =>
    unfold OperationFailed at h
    rcases h with ⟨_, _, he, _⟩ | ⟨_, _, _, _, _, he, _⟩ | ⟨_, _, _, _, _, _, _, he, _⟩ |
      ⟨schema, policies, declared, shape, hp, hd, _, hr | ⟨seen, _, _, hc | ⟨conn, _, _, hs | ⟨_, _, _, he⟩ |
        ⟨_, _, _, hm, _⟩⟩⟩⟩
    · exact text _ he (by simp [fixedErrors])
    · exact text _ he (by simp [fixedErrors])
    · exact text _ he (by simp [fixedErrors])
    · exact fixed (fx_readLatest hr)
    · exact fixed (fx_connect hc)
    · exact fixed (fx_status hs)
    · exact text _ he (by simp [fixedErrors])
    · unfold Migrate.MigrateStopped at hm
      rcases hm with hb | ⟨_, w₂, _, _, hr | ⟨_, _, _, ht⟩⟩
      · exact fixed (fx_control hb)
      · rcases migrate_text hr with hf | ⟨m, version, current, wr, old, oldPolicies, he, hh, hpc, hmt⟩
        · exact fixed hf
        · exact ⟨m, he, .inr (.inl ⟨schema, policies, declared, conn, seen, version, current, w₂, wr, old,
            oldPolicies, hp, hd, hh, hpc, hmt⟩)⟩
      · exact fixed (fx_tail ht)

/-- For the actual `action`: the error of a failed `action` is an `IO.userError` whose text is an `ErrorText` of the
    sources it was given (composition of `action_stopped` with the error theorems of `Postgres`, `PostgresInit`,
    `PostgresResult` and `Migrate`). So the text is one of the fixed texts of `fixedErrors`, or one of the four built
    ones: the rejection of a difference that cannot be planned, the rejection naming the destructive changes, the
    text of the row check with one table's id, or the rejection of an adoption with the difference of the two
    descriptions. This says what the text is computed from, not which characters it holds: the built texts hold
    table ids and column names from the new or the applied sources and the error of `Migrate.plan`, and, for an adoption,
    catalog text of the database. -/
theorem action_error_text (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool)
    (w w' : Void IO.RealWorld) (e : IO.Error) (h : action mode conninfo sources destructive w = .error e w') :
    ∃ m, e = IO.userError m ∧ ErrorText sources m :=
  operation_text (action_stopped mode conninfo sources destructive w w' e h)

/-- For the actual `run` (composition of `run_one` with `action_error_text`): every run that ended with exit code 1
    made the reads of `run_one`; then the `action` of the invocation's mode failed with an `IO.userError` whose text
    `m` is an `ErrorText` of the two texts read; and the last step printed `nyxis migrate failed: `, the mode's word,
    `: ` and exactly `m` on standard error. -/
theorem run_one_text (inv : Invocation) (w w' : Void IO.RealWorld) (h : run inv w = .ok 1 w') :
    ∃ conninfo schema policies m w₁ w₂ w₃ w₄,
      (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
      IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
      IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
      action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .error (IO.userError m) w₄ ∧
      ErrorText ⟨schema, policies⟩ m ∧
      IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {m}" w₄ = .ok () w' := by
  obtain ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, hl⟩ := run_one inv w w' h
  obtain ⟨m, rfl, ht⟩ := action_error_text _ _ _ _ _ _ _ ha
  exact ⟨conninfo, schema, policies, m, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, ht, hl⟩

/-! ### One line: when the error text holds no line break

The text a run with exit code 1 prints (`run_one_text`) copies texts that their types do not restrict: names and
reasons from the two sources and, for a rejected adoption, catalog text of the database. So it is not stated to be one
line for every input. The theorems below say exactly when the printed text holds no line break (`Log.Unbroken`: no
line feed and no carriage return): when the error's text holds none (`errorLine_unbroken_iff`, and `run_one_line` for
the actual `run`). Each fixed text holds none (`fixedErrors_unbroken`), and each of the four built texts of
`ErrorText` holds none exactly when the texts it copies hold none (`rejected_unbroken_iff`,
`designation_unbroken_iff`, `rowCheck_unbroken_iff`, `adoption_unbroken_iff`). -/

private theorem unbroken_append (a b : String) : Log.Unbroken (a ++ b) ↔ Log.Unbroken a ∧ Log.Unbroken b := by
  simp only [Log.Unbroken, String.toList_append, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

private theorem unbroken_intercalate (sep : String) (hs : Log.Unbroken sep) :
    ∀ l : List String, Log.Unbroken (sep.intercalate l) ↔ ∀ t ∈ l, Log.Unbroken t
  | [] => by
    simp only [String.intercalate_nil, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    decide
  | [a] => by simp only [String.intercalate_singleton, List.mem_singleton, forall_eq]
  | a :: b :: rest => by
    rw [String.intercalate_cons_cons, unbroken_append, unbroken_append, unbroken_intercalate sep hs (b :: rest)]
    simp only [hs, and_true, List.mem_cons, forall_eq_or_imp]

/-- The word of a mode holds no line break. -/
theorem Mode.name_unbroken (mode : Mode) : Log.Unbroken mode.name := by
  cases mode <;> decide

/-- None of the fixed texts of `fixedErrors` holds a line break. -/
theorem fixedErrors_unbroken (m : String) (h : m ∈ fixedErrors) : Log.Unbroken m := by
  revert m
  decide

/-- The texts the description of a change copies (`Migrate.Change.describe`): the id of its table, the name of its
    column or the columns of its uniqueness declaration, and the stored default of a required new column. Everything
    else in a description is a fixed word. -/
def changeTexts : Migrate.Change → List String
  | .addTable t => [t.id]
  | .addColumn t c => [t.id, c]
  | .addColumnWithDefault t c stored => [t.id, c, stored]
  | .addReceived => []
  | .relaxColumn t c => [t.id, c]
  | .dropTable t => [t.id]
  | .dropColumn t c => [t.id, c]
  | .retypeColumn t c => [t.id, c]
  | .requireColumn t c => [t.id, c]
  | .addUnique u => u.table.id :: u.columns

/-- For the actual `Migrate.Change.describe`: the description of a change holds no line break exactly when none of
    the texts it copies (`changeTexts`) does. No premise. -/
theorem describe_unbroken_iff (c : Migrate.Change) :
    Log.Unbroken c.describe ↔ ∀ t ∈ changeTexts c, Log.Unbroken t := by
  have h1 : Log.Unbroken "add table " := by decide
  have h2 : Log.Unbroken "add column " := by decide
  have h3 : Log.Unbroken "." := by decide
  have h4 : Log.Unbroken " (existing rows: " := by decide
  have h5 : Log.Unbroken ")" := by decide
  have h6 : Log.Unbroken ("add reserved table " ++ PostgresSql.receivedTable) := by decide
  have h7 : Log.Unbroken "make column " := by decide
  have h8 : Log.Unbroken " optional" := by decide
  have h9 : Log.Unbroken "drop table " := by decide
  have h10 : Log.Unbroken "drop column " := by decide
  have h11 : Log.Unbroken "change the type of column " := by decide
  have h12 : Log.Unbroken " required" := by decide
  have h13 : Log.Unbroken "add uniqueness " := by decide
  have h14 : Log.Unbroken "(" := by decide
  have h15 : Log.Unbroken ", " := by decide
  cases c <;>
    simp only [Migrate.Change.describe, changeTexts, unbroken_append, unbroken_intercalate ", " h15, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, true_and, and_true, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, or_false, and_assoc]

/-- The text printed for an error, as `run` builds it, holds no line break exactly when the error's text holds none:
    the fixed words and the mode's word hold none. No premise. -/
theorem errorLine_unbroken_iff (mode : Mode) (m : String) :
    Log.Unbroken s!"nyxis migrate failed: {mode.name}: {m}" ↔ Log.Unbroken m := by
  have e : (s!"nyxis migrate failed: {mode.name}: {m}" : String) =
      "nyxis migrate failed: " ++ mode.name ++ ": " ++ m := rfl
  have h1 : Log.Unbroken "nyxis migrate failed: " := by decide
  have h2 : Log.Unbroken ": " := by decide
  rw [e]
  simp only [unbroken_append, h1, h2, Mode.name_unbroken, true_and]

/-- The first built text of `MigrationText`: it holds no line break exactly when the error of `Migrate.plan` it
    copies holds none. No premise. -/
theorem rejected_unbroken_iff (reason : String) :
    Log.Unbroken ("migration rejected: " ++ reason) ↔ Log.Unbroken reason := by
  have h1 : Log.Unbroken "migration rejected: " := by decide
  simp only [unbroken_append, h1, true_and]

/-- The second built text of `MigrationText`: it holds no line break exactly when no text copied by the description
    of a destructive change among `changes` does (`changeTexts`: for a destructive change, the id of a table and
    names of columns). No premise. -/
theorem designation_unbroken_iff (changes : List Migrate.Change) :
    Log.Unbroken ("migration rejected: destructive changes need the explicit designation: " ++
        "; ".intercalate ((changes.filter (·.destructive)).map Migrate.Change.describe)) ↔
      ∀ c ∈ changes, c.destructive = true → ∀ t ∈ changeTexts c, Log.Unbroken t := by
  have h1 : Log.Unbroken "migration rejected: destructive changes need the explicit designation: " := by decide
  have h2 : Log.Unbroken "; " := by decide
  rw [unbroken_append, unbroken_intercalate "; " h2]
  simp only [h1, true_and, List.mem_map, List.mem_filter, forall_exists_index, and_imp]
  constructor
  · intro h c hc hd
    exact (describe_unbroken_iff c).mp (h _ c hc hd rfl)
  · rintro h _ c hc hd rfl
    exact (describe_unbroken_iff c).mpr (h c hc hd)

/-- The third built text of `MigrationText` (the row check): it holds no line break exactly when the id of the table
    it names holds none. No premise. -/
theorem rowCheck_unbroken_iff (table : Db.Table) :
    Log.Unbroken ("migration failed: an existing row of " ++ table.id ++ " does not satisfy the new sources") ↔
      Log.Unbroken table.id := by
  have h1 : Log.Unbroken "migration failed: an existing row of " := by decide
  have h2 : Log.Unbroken " does not satisfy the new sources" := by decide
  simp only [unbroken_append, h1, h2, true_and, and_true]

/-- The built text of a rejected adoption, for the actual `Migrate.difference`: it holds no line break exactly when
    no item of one description that the other lacks holds one (the items both descriptions hold are not copied). No
    premise. -/
theorem adoption_unbroken_iff (expected actual : List String) :
    Log.Unbroken ("adoption rejected: the database does not match the sources: " ++
        Migrate.difference expected actual) ↔
      (∀ item ∈ actual, item ∉ expected → Log.Unbroken item) ∧
        (∀ item ∈ expected, item ∉ actual → Log.Unbroken item) := by
  have h1 : Log.Unbroken "adoption rejected: the database does not match the sources: " := by decide
  have h2 : Log.Unbroken "; " := by decide
  have h3 : Log.Unbroken "the same items occur a different number of times" := by decide
  have h4 : Log.Unbroken "unexpected " := by decide
  have h5 : Log.Unbroken "missing " := by decide
  have hi : (∀ t ∈ Migrate.differenceItems expected actual, Log.Unbroken t) ↔
      (∀ item ∈ actual, item ∉ expected → Log.Unbroken item) ∧
        (∀ item ∈ expected, item ∉ actual → Log.Unbroken item) := by
    simp only [Migrate.differenceItems, List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not]
    constructor
    · intro h
      exact ⟨fun item ha he => ((unbroken_append _ _).mp (h _ (.inl ⟨item, ⟨ha, he⟩, rfl⟩))).2,
        fun item he ha => ((unbroken_append _ _).mp (h _ (.inr ⟨item, ⟨he, ha⟩, rfl⟩))).2⟩
    · rintro ⟨ha, he⟩ t (⟨item, ⟨hm, hn⟩, rfl⟩ | ⟨item, ⟨hm, hn⟩, rfl⟩)
      · exact (unbroken_append _ _).mpr ⟨h4, ha item hm hn⟩
      · exact (unbroken_append _ _).mpr ⟨h5, he item hm hn⟩
  rw [unbroken_append, Migrate.difference_eq, ← hi]
  simp only [h1, true_and]
  split
  · rename_i hn
    simp only [hn, List.not_mem_nil, false_imp_iff, implies_true, h3]
  · exact unbroken_intercalate "; " h2 _

/-- For the actual `run` (`run_one_text` with `errorLine_unbroken_iff`): every run that ended with exit code 1 made
    the reads of `run_one`, its `action` failed with an `IO.userError` whose text `m` is an `ErrorText` of the two
    texts read, its last step printed `nyxis migrate failed: `, the mode's word, `: ` and exactly `m` on standard
    error, and that printed text holds no line break exactly when `m` holds none. One premise: the run ended with
    exit code 1. -/
theorem run_one_line (inv : Invocation) (w w' : Void IO.RealWorld) (h : run inv w = .ok 1 w') :
    ∃ conninfo schema policies m w₁ w₂ w₃ w₄,
      (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
      IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
      IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
      action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .error (IO.userError m) w₄ ∧
      ErrorText ⟨schema, policies⟩ m ∧
      IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {m}" w₄ = .ok () w' ∧
      (Log.Unbroken s!"nyxis migrate failed: {inv.mode.name}: {m}" ↔ Log.Unbroken m) := by
  obtain ⟨conninfo, schema, policies, m, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, ht, hl⟩ := run_one_text inv w w' h
  exact ⟨conninfo, schema, policies, m, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, ht, hl,
    errorLine_unbroken_iff inv.mode m⟩

/-! ### The text of a run with exit code 0 and the fixed texts of exit code 2

A run with exit code 0 prints `nyxis migrate: `, the mode's word, `: ` and the text `action` returned. The theorems
below say exactly when that printed text holds no line break (`Log.Unbroken`): when the returned text holds none
(`outputLine_unbroken_iff`, and `run_zero_line` for the actual `run`). The two fixed texts of `init` and `adopt` hold
none, and the text of `review` or `migrate` holds none exactly when the texts it copies hold none (`action_line`,
`describeReview_unbroken_iff`, `describeOutcome_unbroken_iff`; the version is a decimal numeral). The usage text and
the four fixed texts of exit code 2 hold none (`fixedRefusals_unbroken`, `main_two_line`). -/

private theorem unbroken_nat (n : Nat) : Log.Unbroken (toString n) := by
  intro c hc
  have e : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  rw [e] at hc
  have hd : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  constructor <;> (rintro rfl; revert hd; decide)

private theorem unbroken_described (xs : List Migrate.Change) :
    Log.Unbroken ("; ".intercalate (xs.map Migrate.Change.describe)) ↔
      ∀ c ∈ xs, ∀ t ∈ changeTexts c, Log.Unbroken t := by
  have h2 : Log.Unbroken "; " := by decide
  rw [unbroken_intercalate "; " h2]
  constructor
  · intro h c hc
    exact (describe_unbroken_iff c).mp (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro h t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact (describe_unbroken_iff c).mpr (h c hc)

private theorem unbroken_shown (xs : List Migrate.Change) :
    Log.Unbroken (if xs.isEmpty then "none" else "; ".intercalate (xs.map Migrate.Change.describe)) ↔
      ∀ c ∈ xs, ∀ t ∈ changeTexts c, Log.Unbroken t := by
  cases xs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    decide
  | cons a rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact unbroken_described (a :: rest)

/-- The texts the report of a review copies (`describeReview`): the texts of each change (`changeTexts`), or the
    reason of a rejection. Everything else in the report is a fixed word or the decimal numeral of the version. -/
def reviewTexts : Migrate.Review → List String
  | .upToDate _ => []
  | .changes _ cs => cs.flatMap changeTexts
  | .rejected _ reason => [reason]

/-- The texts the report of a migration copies (`describeOutcome`): the texts of each change (`changeTexts`).
    Everything else in the report is a fixed word or the decimal numeral of the version. -/
def outcomeTexts : Migrate.Outcome → List String
  | .upToDate _ => []
  | .applied _ cs => cs.flatMap changeTexts

/-- For the actual `describeReview`: the report of a review holds no line break exactly when none of the texts it
    copies (`reviewTexts`) does. No premise. -/
theorem describeReview_unbroken_iff (r : Migrate.Review) :
    Log.Unbroken (describeReview r) ↔ ∀ t ∈ reviewTexts r, Log.Unbroken t := by
  have h1 : Log.Unbroken "up to date at version " := by decide
  have h2 : Log.Unbroken "from version " := by decide
  have h3 : Log.Unbroken ": " := by decide
  have h4 : Log.Unbroken ": rejected: " := by decide
  have h5 : Log.Unbroken "additive: " := by decide
  have h6 : Log.Unbroken " | destructive: " := by decide
  cases r with
  | upToDate v =>
    have e : describeReview (.upToDate v) = "up to date at version " ++ toString v := rfl
    rw [e]
    simp only [unbroken_append, h1, unbroken_nat, and_self, reviewTexts, List.not_mem_nil, false_imp_iff,
      implies_true]
  | changes v cs =>
    have e : describeReview (.changes v cs) = "from version " ++ toString v ++ ": " ++ Migrate.summary cs := rfl
    have es : Migrate.summary cs =
        "additive: " ++
          (if (cs.filter (!·.destructive)).isEmpty then "none"
            else "; ".intercalate ((cs.filter (!·.destructive)).map Migrate.Change.describe)) ++
          " | destructive: " ++
          (if (cs.filter (·.destructive)).isEmpty then "none"
            else "; ".intercalate ((cs.filter (·.destructive)).map Migrate.Change.describe)) := rfl
    rw [e, es]
    simp only [unbroken_append, unbroken_shown, h2, h3, h5, h6, unbroken_nat, true_and, and_true, reviewTexts,
      List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨ha, hd⟩ t ⟨c, hc, ht⟩
      cases hx : c.destructive with
      | false => exact ha c ⟨hc, by simp only [hx, Bool.not_false]⟩ t ht
      | true => exact hd c ⟨hc, hx⟩ t ht
    · intro h
      exact ⟨fun c hc t ht => h t ⟨c, hc.1, ht⟩, fun c hc t ht => h t ⟨c, hc.1, ht⟩⟩
  | rejected v reason =>
    have e : describeReview (.rejected v reason) =
        "from version " ++ toString v ++ ": rejected: " ++ reason := rfl
    rw [e]
    simp only [unbroken_append, h2, h4, unbroken_nat, true_and, reviewTexts, List.mem_singleton,
      forall_eq]

/-- For the actual `describeOutcome`: the report of a migration holds no line break exactly when none of the texts
    it copies (`outcomeTexts`) does. No premise. -/
theorem describeOutcome_unbroken_iff (o : Migrate.Outcome) :
    Log.Unbroken (describeOutcome o) ↔ ∀ t ∈ outcomeTexts o, Log.Unbroken t := by
  have h1 : Log.Unbroken "up to date at version " := by decide
  have h2 : Log.Unbroken "applied version " := by decide
  have h3 : Log.Unbroken ": " := by decide
  have h4 : Log.Unbroken " (no table changes)" := by decide
  cases o with
  | upToDate v =>
    have e : describeOutcome (.upToDate v) = "up to date at version " ++ toString v := rfl
    rw [e]
    simp only [unbroken_append, h1, unbroken_nat, and_self, outcomeTexts, List.not_mem_nil, false_imp_iff,
      implies_true]
  | applied v cs =>
    cases cs with
    | nil =>
      have e : describeOutcome (.applied v []) = "applied version " ++ toString v ++ " (no table changes)" := rfl
      rw [e]
      simp only [unbroken_append, h2, h4, unbroken_nat, and_self, outcomeTexts, List.flatMap_nil,
        List.not_mem_nil, false_imp_iff, implies_true]
    | cons a rest =>
      have e : describeOutcome (.applied v (a :: rest)) =
          "applied version " ++ toString v ++ ": " ++
            "; ".intercalate ((a :: rest).map Migrate.Change.describe) := rfl
      rw [e]
      simp only [unbroken_append, unbroken_described, h2, h3, unbroken_nat, true_and, outcomeTexts,
        List.mem_flatMap]
      exact ⟨fun h t ⟨c, hc, ht⟩ => h c hc t ht, fun h c hc t ht => h t ⟨c, hc, ht⟩⟩

/-- The text printed for a run that succeeded, as `run` builds it, holds no line break exactly when the text `action`
    returned holds none: the fixed words and the mode's word hold none. No premise. -/
theorem outputLine_unbroken_iff (mode : Mode) (line : String) :
    Log.Unbroken s!"nyxis migrate: {mode.name}: {line}" ↔ Log.Unbroken line := by
  have e : (s!"nyxis migrate: {mode.name}: {line}" : String) =
      "nyxis migrate: " ++ mode.name ++ ": " ++ line := rfl
  have h1 : Log.Unbroken "nyxis migrate: " := by decide
  have h2 : Log.Unbroken ": " := by decide
  rw [e]
  simp only [unbroken_append, h1, h2, Mode.name_unbroken, true_and]

/-- For the actual `action` (`action_success` with the two equivalences above): if it returns a text, exactly the
    one operation of the mode returned normally from the same state to the same state, and the text holds no line
    break for `init` and `adopt` (by `action_success` a fixed text; this statement keeps only that it holds no line
    break), and for `review` and `migrate` exactly when none of the texts the
    report of what that operation returned copies does (`reviewTexts`, `outcomeTexts`). One premise: the actual
    `action` returned. -/
theorem action_line (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool)
    (w w' : Void IO.RealWorld) (line : String) (h : action mode conninfo sources destructive w = .ok line w') :
    (mode = .init ∧ Migrate.initializeDatabase conninfo sources w = .ok () w' ∧ Log.Unbroken line) ∨
    (mode = .review ∧ ∃ r, Migrate.review conninfo sources w = .ok r w' ∧
      (Log.Unbroken line ↔ ∀ t ∈ reviewTexts r, Log.Unbroken t)) ∨
    (mode = .adopt ∧ Migrate.adoptDatabase conninfo sources w = .ok () w' ∧ Log.Unbroken line) ∨
    (mode = .migrate ∧ ∃ o, Migrate.migrate conninfo sources (destructive := destructive) w = .ok o w' ∧
      (Log.Unbroken line ↔ ∀ t ∈ outcomeTexts o, Log.Unbroken t)) := by
  rcases action_success mode conninfo sources destructive w w' line h with
    ⟨hm, hx, rfl⟩ | ⟨hm, r, hx, rfl⟩ | ⟨hm, hx, rfl⟩ | ⟨hm, o, hx, rfl⟩
  · exact .inl ⟨hm, hx, by decide⟩
  · exact .inr (.inl ⟨hm, r, hx, describeReview_unbroken_iff r⟩)
  · exact .inr (.inr (.inl ⟨hm, hx, by decide⟩))
  · exact .inr (.inr (.inr ⟨hm, o, hx, describeOutcome_unbroken_iff o⟩))

/-- For the actual `run` (`run_zero` with `outputLine_unbroken_iff`): every run that ended with exit code 0 made the
    reads of `run_zero`, its `action` returned the text `line`, its last step printed `nyxis migrate: `, the mode's
    word, `: ` and exactly `line` on standard output, and that printed text holds no line break exactly when `line`
    holds none (when `line` holds none is `action_line`, applied to the `action` named here). One premise: the run
    ended with exit code 0. -/
theorem run_zero_line (inv : Invocation) (w w' : Void IO.RealWorld) (h : run inv w = .ok 0 w') :
    ∃ conninfo schema policies line w₁ w₂ w₃ w₄,
      (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
      IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
      IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
      action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .ok line w₄ ∧
      IO.println s!"nyxis migrate: {inv.mode.name}: {line}" w₄ = .ok () w' ∧
      (Log.Unbroken s!"nyxis migrate: {inv.mode.name}: {line}" ↔ Log.Unbroken line) := by
  obtain ⟨conninfo, schema, policies, line, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, hl⟩ := run_zero inv w w' h
  exact ⟨conninfo, schema, policies, line, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, hl,
    outputLine_unbroken_iff inv.mode line⟩

/-- The fixed texts a run with exit code 2 prints: the usage text of `main` and the four texts of `run`. -/
def fixedRefusals : List String :=
  [usage, "nyxis migrate failed: NYXIS_DATABASE_URL is required",
    "nyxis migrate failed: NYXIS_DATABASE_URL is invalid", "nyxis migrate failed: the schema file cannot be read",
    "nyxis migrate failed: the policies file cannot be read"]

set_option maxRecDepth 8192 in
/-- None of the fixed texts of `fixedRefusals` holds a line break. -/
theorem fixedRefusals_unbroken (m : String) (h : m ∈ fixedRefusals) : Log.Unbroken m := by
  revert m
  decide

/-- For the actual `main` (`main_code` with `run_two`): every run that ended with exit code 2 ended with a
    returned `IO.eprintln` of one of the fixed texts of `fixedRefusals`, and that text holds no line break (the state
    that print started from is not tied to the earlier steps here; `main_code` and `run_two` tie it).
    One premise: the actual `main` ended with exit code 2. -/
theorem main_two_line (args : List String) (w w' : Void IO.RealWorld) (h : main args w = .ok 2 w') :
    ∃ m w₁, m ∈ fixedRefusals ∧ IO.eprintln m w₁ = .ok () w' ∧ Log.Unbroken m := by
  have hf : ∀ m w₁, m ∈ fixedRefusals → IO.eprintln m w₁ = .ok () w' →
      ∃ m w₁, m ∈ fixedRefusals ∧ IO.eprintln m w₁ = .ok () w' ∧ Log.Unbroken m :=
    fun m w₁ hm hp => ⟨m, w₁, hm, hp, fixedRefusals_unbroken m hm⟩
  rcases main_code args w w' 2 h with ⟨_, _, hp⟩ | ⟨inv, _, hr⟩
  · exact hf usage w (by simp [fixedRefusals]) hp
  · rcases run_two inv w w' hr with ⟨w₁, _, hp⟩ | ⟨conninfo, w₁, _, ⟨_, hp⟩ | ⟨e, w₂, _, hp⟩ |
      ⟨schema, e, w₂, w₃, _, _, hp⟩⟩
    · exact hf _ w₁ (by simp [fixedRefusals]) hp
    · exact hf _ w₁ (by simp [fixedRefusals]) hp
    · exact hf _ w₂ (by simp [fixedRefusals]) hp
    · exact hf _ w₃ (by simp [fixedRefusals]) hp

/-! ### The operations, over the relation `Postgres.issued` of the connection restricted to a set of statements

`OperationFailed` restates, for each mode, the right-hand side of the `_error_iff` theorem of that mode's operation:
equations of the production transaction driver (`Postgres.driver conn`, directly and inside
`Postgres.RollbackAttempt`), and the predicates of `Migrate` that hold equations of `Postgres.exec`, of the private
`latest` and `describe` (which call `Postgres.exec`) and of the production driver's `create`
(`Migrate.InitializeStopped`, `Migrate.ReviewStopped`, `Migrate.ReviewRead`, `Migrate.AdoptStopped`,
`Migrate.MigrateStopped`). `ErrorText` holds
`Migrate.HistoryRead` and `Migrate.Compared` on some connection, and the conclusion of `run_additive` is a
`Migrate.AdditiveRun`. Below, these three are written a second time with the forms of `Migrate.lean` over relations
(`IOTrace.Answers`): `OperationFailedListed`, `ErrorTextListed` and `AdditiveRunOver`. They are other definitions than
the three above. `OperationFailedListed` is, for each mode, the right-hand side of the second equivalence of that
mode's operation (`Migrate.initializeDatabase_error_iff_planned`, `Migrate.review_error_iff_listed`,
`Migrate.adoptDatabase_error_iff_listed`, `Migrate.migrate_error_iff_listed`), verbatim up to the `Migrate.` prefix
of the names.

The theorems state that each of the three holds exactly when its second form does (`OperationFailed.listed`,
`ErrorText.listed`, `additiveRun_listed`), and, for the actual functions, that `action` fails and `run` ends with exit
code 1 exactly when the second form holds after the same reads (`action_error_iff_listed`, `run_one_iff_listed`),
and that `Migrate.migrate` without the designation returns `applied` exactly when the second form of a
`Migrate.AdditiveRun` holds (`migrate_additive_iff_listed`);
`run_one_text_listed` and `run_additive_listed` are `run_one_text` and `run_additive` with the second forms. In the
second forms every command equation of the production transaction driver is restricted to the three texts of
`Postgres.controlTexts`, and every equation of `Postgres.exec` outside the calls of that driver — directly, in the
right-hand sides of `Migrate.latest_ok_iff` and `Migrate.describe_ok_iff` and in `Migrate.LatestRefused` and
`Migrate.DescribeRefused` where the first form holds an equation of the private `latest` or `describe`, or inside
`PostgresInit.createOver` for a call of the production driver's `create` — is restricted to a set of statements: for
`init`, `PostgresInit.Planned` of the body's list; for `review`, `Migrate.ReviewStatement`; for `adopt` and the
adoption text of `ErrorTextListed`, `Migrate.AdoptStatement`; for `migrate`, the migration texts of `ErrorTextListed`
and `AdditiveRunOver`, `Migrate.MigrateStatement`. These sets are those of `Migrate.lean` and are as wide as said
there (`Migrate.MigrateStatement` does not name the sources a run read from the history, and
`Migrate.AdoptStatement` admits any text between `LOCK TABLE ` and ` IN SHARE ROW EXCLUSIVE MODE`); which statement an equation is
on, and in which order, is in the forms. What a run did is the content of `run_one_stopped_iff`, `run_one_text` and
`run_additive`; these add only on which texts and statements the equations of those descriptions are. The commands
of the transaction control stay equations of `(Postgres.driver conn).command`; that this `command` calls
`Postgres.exec` too, with the command text, is its definition and is not opened here.

Not stated here: a second form of the one-way statements of this file whose premises hold such equations and
predicates (`run_refused`, `run_rejected`, `run_statement_failed`, `run_check_failed`, `run_record_failed`,
`run_init_failed`, `run_prepare_failed`, `run_lock_failed`, `run_early_failed`, `run_read_failed`, `run_changed`,
`run_review_read_failed`, `run_adopt_failed`, `run_adopt_prepare_failed`, `run_adopt_changed`: each is
`run_failed` after a one-way statement of `Migrate` that has no second form either); a second form of the statements
that hold `OperationFailed` or `ErrorText` by name (`action_stopped`, `action_stopped_iff`, `run_one_stopped`,
`run_one_stopped_iff`, `action_error_text`, `run_one_text`, `run_one_line` and the private `operation_text`: a form
of each is a rewriting with `OperationFailed.listed` or `ErrorText.listed`, and three of them are written below); a
second form of the private one-way lemmas behind `operation_text`, whose premises hold such equations and
predicates (`fx` aside, whose premise is membership in `fixedErrors`; `fx_exec`, `fx_command`, `fx_control`,
`fx_create`, `fx_issue`, `fx_latest`, `fx_describe`,
`fx_unrecorded`, `fx_tablesRead`, `fx_lock`, `fx_compare`, `fx_tail`, `adopt_text`, `rows_text`, `check_text`, `migrate_text`: they
are the steps of `action_error_text`; `fx_status`, `fx_connect`, `fx_readLatest`, `fx_readTables`, `fx_wraps` and `fx_value` are not among them,
since their premises are a status read, the opening, the read before the transaction or a read of a result, which
the second forms keep as they are); a second form of the
statements that hold an equation of an operation of `Migrate` itself and nothing of its description (among them
`action_success`, `action_ok_iff`, `action_error`, `action_error_iff`: a form of each is a rewriting under that
equation with the second equivalences of `Migrate.lean`); that a statement of one of the sets was issued in a run
that failed; that the connection of `ErrorTextListed` is the connection of the run (as for `ErrorText`); anything
about `Postgres.connect`, the status reads, the reads of a result and the prints than their equations, which are
kept as they are; and what PostgreSQL does with a statement or a command. The second forms themselves change no function. -/

/-- `OperationFailed` with the second forms of `Migrate.lean`: for each mode, the right-hand side of the second
    equivalence of that mode's operation, verbatim up to the `Migrate.` prefix of the names
    (`Migrate.initializeDatabase_error_iff_planned`,
    `Migrate.review_error_iff_listed`, `Migrate.adoptDatabase_error_iff_listed`,
    `Migrate.migrate_error_iff_listed`). After the opening of the connection, each case is a form over the production
    transaction driver's status reader, its own command equations restricted to the three texts of
    `Postgres.controlTexts`, and `Postgres.exec`'s own equations on that connection restricted to a set of
    statements: `PostgresInit.Planned` of the body's list (inside `PostgresInit.createOver`) for `init`,
    `Migrate.ReviewStatement` for `review`, `Migrate.AdoptStatement` for `adopt`, `Migrate.MigrateStatement` for
    `migrate`. Only `migrate` reads `destructive`. -/
def OperationFailedListed :
    Mode → String → Migrate.Sources → Bool → Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop
  | .init, conninfo, sources, _, w, e, w' =>
    (∃ reason, Migrate.parse sources = .error reason ∧ e = IO.userError "the sources do not parse" ∧ w' = w) ∨
    (∃ schema policies reason, Migrate.parse sources = .ok (schema, policies) ∧
      PostgresInit.plan schema = .error reason ∧ e = IO.userError "the schema cannot be laid out" ∧ w' = w) ∨
    ∃ schema policies commands, Migrate.parse sources = .ok (schema, policies) ∧
      PostgresInit.plan schema = .ok commands ∧
      (Postgres.connect conninfo w = .error e w' ∨
        ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
          Migrate.InitializeErrorOver (Postgres.driver conn).status
            ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
            (PostgresInit.createOver ((Postgres.issued conn).on (PostgresInit.Planned
              (commands ++ PostgresSql.applied ++
                [(PostgresSql.recordApplied 1 sources.schema sources.policies, "INSERT 0 1")]))))
            (commands ++ PostgresSql.applied ++
              [(PostgresSql.recordApplied 1 sources.schema sources.policies, "INSERT 0 1")]) wc e w')
  | .review, conninfo, sources, _, w, e, w' =>
    (∃ reason, Migrate.parse sources = .error reason ∧ e = IO.userError "the sources do not parse" ∧ w' = w) ∨
    (∃ schema policies reason, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .error reason ∧ e = IO.userError "the declared defaults cannot be stored" ∧
      w' = w) ∨
    ∃ schema policies declared, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .ok declared ∧
      (Postgres.connect conninfo w = .error e w' ∨
        ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
          (Migrate.ReviewErrorOver (Postgres.driver conn).status
              ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
              ((Postgres.issued conn).on Migrate.ReviewStatement) wc e w' ∨
            ∃ version current reason,
              Migrate.ReviewedOver (Postgres.driver conn).status
                ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
                ((Postgres.issued conn).on Migrate.ReviewStatement) version current wc w' ∧
              ¬(current.schema = sources.schema ∧ current.policies = sources.policies) ∧
              Migrate.parse current = .error reason ∧ e = IO.userError "the applied sources do not parse"))
  | .adopt, conninfo, sources, _, w, e, w' =>
    (∃ reason, Migrate.parse sources = .error reason ∧ e = IO.userError "the sources do not parse" ∧ w' = w) ∨
    (∃ schema policies reason, Migrate.parse sources = .ok (schema, policies) ∧
      PostgresInit.plan schema = .error reason ∧ e = IO.userError "the schema cannot be laid out" ∧ w' = w) ∨
    ∃ schema policies commands, Migrate.parse sources = .ok (schema, policies) ∧
      PostgresInit.plan schema = .ok commands ∧
      (Migrate.readTables conninfo w = .error e w' ∨
        ∃ seen wr, Migrate.readTables conninfo w = .ok seen wr ∧
          (Postgres.connect conninfo wr = .error e w' ∨
            ∃ conn wc, Postgres.connect conninfo wr = .ok conn wc ∧
              Migrate.AdoptErrorOver (Postgres.driver conn).status
                ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
                ((Postgres.issued conn).on (Migrate.AdoptStatement sources commands)) commands sources seen wc e w'))
  | .migrate, conninfo, sources, destructive, w, e, w' =>
    (∃ reason, Migrate.parse sources = .error reason ∧ e = IO.userError "the sources do not parse" ∧ w' = w) ∨
    (∃ schema policies reason, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .error reason ∧ e = IO.userError "the declared defaults cannot be stored" ∧
      w' = w) ∨
    (∃ schema policies declared reason, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .ok declared ∧ PostgresShape.compile sources.schema = .error reason ∧
      e = IO.userError "the schema cannot be laid out" ∧ w' = w) ∨
    ∃ schema policies declared shape, Migrate.parse sources = .ok (schema, policies) ∧
      Migrate.defaults sources = .ok declared ∧ PostgresShape.compile sources.schema = .ok shape ∧
      (Migrate.readLatest conninfo w = .error e w' ∨
        ∃ seen ws, Migrate.readLatest conninfo w = .ok seen ws ∧
          (Postgres.connect conninfo ws = .error e w' ∨
            ∃ conn wc, Postgres.connect conninfo ws = .ok conn wc ∧
              Migrate.MigrateErrorOver (Postgres.driver conn).status
                ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
                ((Postgres.issued conn).on (Migrate.MigrateStatement sources schema declared))
                sources destructive schema declared shape seen wc e w'))

/-- The cases of `OperationFailed` hold exactly when those of `OperationFailedListed` do, for each of the four modes
    and the same connection string, sources, designation, error and states (for each mode, the `_error_iff` theorem
    of its operation read right to left, then the second equivalence of that operation). No premise. So every command
    equation of the production transaction driver that a case of `OperationFailed` holds — directly, or inside
    `Migrate.InitializeStopped`, `Migrate.ReviewStopped`, `Migrate.AdoptStopped`, `Migrate.MigrateStopped` and
    `Postgres.RollbackAttempt` — is on one of the three texts of `Postgres.controlTexts`, and the equations of
    `Postgres.exec` outside the calls of that driver are, in the second form, on statements of the set of its mode:
    those inside those predicates, and, where a predicate holds an equation of the private `latest` or `describe`
    instead (`Migrate.LatestRead`, `Migrate.LatestFailed`, `Migrate.Compared`, `Migrate.CompareRefused`,
    `Migrate.DescribeFailed`), those of the right-hand sides of `Migrate.latest_ok_iff` and
    `Migrate.describe_ok_iff` and of `Migrate.LatestRefused` and `Migrate.DescribeRefused`, by which the second form
    replaces that equation. The equivalence goes through the actual operation of `Migrate`: both sides hold exactly
    when that operation ended with that error. -/
theorem OperationFailed.listed (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    OperationFailed mode conninfo sources destructive w e w' ↔
      OperationFailedListed mode conninfo sources destructive w e w' := by
  cases mode with
  | init =>
    exact (Migrate.initializeDatabase_error_iff conninfo sources w w' e).symm.trans
      (Migrate.initializeDatabase_error_iff_planned conninfo sources w w' e)
  | review =>
    exact (Migrate.review_error_iff conninfo sources w w' e).symm.trans
      (Migrate.review_error_iff_listed conninfo sources w w' e)
  | adopt =>
    exact (Migrate.adoptDatabase_error_iff conninfo sources w w' e).symm.trans
      (Migrate.adoptDatabase_error_iff_listed conninfo sources w w' e)
  | migrate =>
    exact (Migrate.migrate_error_iff conninfo sources destructive w w' e).symm.trans
      (Migrate.migrate_error_iff_listed conninfo sources destructive w w' e)

/-- The actual `action` of a mode fails with the error `e` from the state `w` to the state `w'` exactly when one of
    the cases `OperationFailedListed` lists for that mode holds (`action_stopped_iff`, then
    `OperationFailed.listed`). No premise. -/
theorem action_error_iff_listed (mode : Mode) (conninfo : String) (sources : Migrate.Sources) (destructive : Bool)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    action mode conninfo sources destructive w = .error e w' ↔
      OperationFailedListed mode conninfo sources destructive w e w' :=
  (action_stopped_iff mode conninfo sources destructive w w' e).trans
    (OperationFailed.listed mode conninfo sources destructive w w' e)

/-- `run_one_stopped_iff` with `OperationFailedListed` in the place of `OperationFailed`: the actual `run` ends with
    exit code 1 exactly when the variable and the two files were read as in `run_one`, one of the cases
    `OperationFailedListed` lists for the invocation's mode then held for exactly that connection string, those two
    texts and the invocation's `destructive`, and the print of the line carrying that error's text on standard error
    returned — each step from the state the one before left. No premise. Nothing is said about what PostgreSQL did
    with the statements or the ROLLBACK. -/
theorem run_one_iff_listed (inv : Invocation) (w w' : Void IO.RealWorld) :
    run inv w = .ok 1 w' ↔
      ∃ conninfo schema policies e w₁ w₂ w₃ w₄,
        (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
        conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
        IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
        IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
        OperationFailedListed inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ e w₄ ∧
        IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {e}" w₄ = .ok () w' := by
  rw [run_one_stopped_iff]
  constructor
  · rintro ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, hstop, hl⟩
    exact ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp,
      (OperationFailed.listed _ _ _ _ _ _ _).mp hstop, hl⟩
  · rintro ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, hstop, hl⟩
    exact ⟨conninfo, schema, policies, e, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp,
      (OperationFailed.listed _ _ _ _ _ _ _).mpr hstop, hl⟩

/-- `ErrorText` with the second forms of `Migrate.lean`: the same three cases, with `Migrate.HistoryReadOver` over
    `Postgres.exec`'s own equations on the connection restricted to `Migrate.MigrateStatement` of the sources, their
    parsed schema and their stored defaults where `ErrorText` holds `Migrate.HistoryRead`, and `Migrate.ComparedOver`
    over those equations restricted to `Migrate.AdoptStatement` of the sources and the laid out statements where it
    holds `Migrate.Compared`. As in `ErrorText`, the connection is some connection, not tied to a run. -/
def ErrorTextListed (sources : Migrate.Sources) (m : String) : Prop :=
  m ∈ fixedErrors ∨
  (∃ schema policies declared conn seen version current w wr old oldPolicies,
    Migrate.parse sources = .ok (schema, policies) ∧ Migrate.defaults sources = .ok declared ∧
    Migrate.HistoryReadOver ((Postgres.issued conn).on (Migrate.MigrateStatement sources schema declared))
      sources schema declared seen version current w wr ∧
    Migrate.parse current = .ok (old, oldPolicies) ∧
    MigrationText schema declared old m) ∨
  ∃ schema policies commands conn actual expected w w',
    Migrate.parse sources = .ok (schema, policies) ∧ PostgresInit.plan schema = .ok commands ∧
    Migrate.ComparedOver ((Postgres.issued conn).on (Migrate.AdoptStatement sources commands))
      commands actual expected w w' ∧
    m = "adoption rejected: the database does not match the sources: " ++ Migrate.difference expected actual

/-- A text is an `ErrorText` of the sources exactly when it is an `ErrorTextListed` of them (`Migrate.HistoryRead.on`
    for the lock on the applied history, the early locks and the read of the latest applied sources, which are
    statements of `Migrate.MigrateStatement`; `Migrate.Compared.on` for the statements of `Migrate.CompareStatement`, which are
    statements of `Migrate.AdoptStatement`). No premise. `Migrate.HistoryRead` holds one equation of
    `Postgres.exec` (the lock), a `Migrate.Issued` of the early locks and one equation of the private `latest`, and `Migrate.Compared` holds equations of
    `Postgres.exec`, two of the private `describe` and a `Migrate.Issued`; in the second form the lock, the
    equations inside `PostgresInit.createOver` for the early locks (`Migrate.earlyLocks_statement`) and the
    equation of `Postgres.exec` in the right-hand side of `Migrate.latest_ok_iff`, which replaces the equation of
    `latest`, are on statements of `Migrate.MigrateStatement`, and the equations of `Postgres.exec` of
    `Migrate.ComparedOver` — direct, in the right-hand side of `Migrate.describe_ok_iff` for the two descriptions,
    and inside `PostgresInit.createOver` — on statements of `Migrate.AdoptStatement`. -/
theorem ErrorText.listed (sources : Migrate.Sources) (m : String) :
    ErrorText sources m ↔ ErrorTextListed sources m := by
  unfold ErrorText ErrorTextListed
  constructor
  · rintro (h | ⟨schema, policies, declared, conn, seen, version, current, w, wr, old, oldPolicies, hp, hd, hh, hpc,
        hm⟩ | ⟨schema, policies, commands, conn, actual, expected, w, w', hp, hc, hcmp, hm⟩)
    · exact .inl h
    · exact .inr (.inl ⟨schema, policies, declared, conn, seen, version, current, w, wr, old, oldPolicies, hp, hd,
        (Migrate.HistoryRead.on (.inl rfl)
          (fun statement hs => Migrate.earlyLocks_statement _ _ _ _ statement hs) (.inr (.inl rfl))).mp hh, hpc, hm⟩)
    · exact .inr (.inr ⟨schema, policies, commands, conn, actual, expected, w, w', hp, hc,
        (Migrate.Compared.on (fun _ h => .inr (.inr (.inr (.inl h))))).mp hcmp, hm⟩)
  · rintro (h | ⟨schema, policies, declared, conn, seen, version, current, w, wr, old, oldPolicies, hp, hd, hh, hpc,
        hm⟩ | ⟨schema, policies, commands, conn, actual, expected, w, w', hp, hc, hcmp, hm⟩)
    · exact .inl h
    · exact .inr (.inl ⟨schema, policies, declared, conn, seen, version, current, w, wr, old, oldPolicies, hp, hd,
        (Migrate.HistoryRead.on (.inl rfl)
          (fun statement hs => Migrate.earlyLocks_statement _ _ _ _ statement hs) (.inr (.inl rfl))).mpr hh, hpc, hm⟩)
    · exact .inr (.inr ⟨schema, policies, commands, conn, actual, expected, w, w', hp, hc,
        (Migrate.Compared.on (fun _ h => .inr (.inr (.inr (.inl h))))).mpr hcmp, hm⟩)

/-- `run_one_text` with `ErrorTextListed` in the place of `ErrorText`, for the actual `run` (`run_one_text`, then
    `ErrorText.listed`). One premise: the run ended with exit code 1. -/
theorem run_one_text_listed (inv : Invocation) (w w' : Void IO.RealWorld) (h : run inv w = .ok 1 w') :
    ∃ conninfo schema policies m w₁ w₂ w₃ w₄,
      (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      conninfo.trimAscii.isEmpty = false ∧ conninfo.contains '\x00' = false ∧
      IO.FS.readFile inv.schemaPath w₁ = .ok schema w₂ ∧
      IO.FS.readFile inv.policiesPath w₂ = .ok policies w₃ ∧
      action inv.mode conninfo ⟨schema, policies⟩ inv.destructive w₃ = .error (IO.userError m) w₄ ∧
      ErrorTextListed ⟨schema, policies⟩ m ∧
      IO.eprintln s!"nyxis migrate failed: {inv.mode.name}: {m}" w₄ = .ok () w' := by
  obtain ⟨conninfo, schema, policies, m, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, ht, hl⟩ := run_one_text inv w w' h
  exact ⟨conninfo, schema, policies, m, w₁, w₂, w₃, w₄, hg, he, hn, hs, hp, ha, (ErrorText.listed _ _).mp ht, hl⟩

/-- The steps of a `Migrate.AdditiveRun` after the opening of the connection, over a status reader `st` in the place
    of `(Postgres.driver conn).status`, a relation `C` in the place of `(Postgres.driver conn).command` and a relation
    `X` in the place of `Postgres.exec conn`: the same conditions in the same order (there `w` is the state the
    opening left), with `Migrate.LatestReadOver X` and `Migrate.CheckedOver X` where `Migrate.AdditiveRun` holds
    `Migrate.LatestRead conn` and `Migrate.Checked conn`, and `PostgresInit.IssuedOver` over
    `PostgresInit.createOver X` where it holds `Migrate.Issued conn` (for the early locks, the plan's statements and
    the one record). The conditions that hold no equation of an IO action — the version, the difference, the
    comparison of what was read with `seen`, the parse, the plan, that no change is destructive and that every
    statement of the plan is a `Migrate.AdditiveStatement` — are kept as they are. -/
def AdditiveRunOver (st : IO LeanPq.Extern.PGTransactionStatus) (C : IOTrace.Answers String String)
    (X : IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult) (sources : Migrate.Sources)
    (schema : Authz.Schema) (declared : List (Db.Table × Db.Column × String)) (shape : PostgresShape.Shape)
    (seen : Nat × Migrate.Sources) (version : Nat) (changes : List Migrate.Change) (w w' : Void IO.RealWorld) :
    Prop :=
  ∃ previous current old oldPolicies commands r w₀ w₁ w₂ wl wm wr we wk w₃ w₄ w₅,
    st w = .ok .idle w₀ ∧
    C "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ (.ok "BEGIN" w₁) ∧
    st w₁ = .ok .inTransaction w₂ ∧
    X (PostgresSql.lockApplied.sql, #[], .commandOk) w₂ (.ok r wl) ∧
    PostgresInit.IssuedOver (PostgresInit.createOver X) (Migrate.earlyLocks sources schema declared seen.2) wl wm ∧
    Migrate.LatestReadOver X previous current wm wr ∧ version = previous + 1 ∧
    ¬(current.schema = sources.schema ∧ current.policies = sources.policies) ∧
    (previous = seen.1 ∧ current.schema = seen.2.schema ∧ current.policies = seen.2.policies) ∧
    Migrate.parse current = .ok (old, oldPolicies) ∧
    Migrate.plan old schema declared = .ok (changes, commands) ∧
    (∀ c ∈ changes, c.destructive = false) ∧
    PostgresInit.IssuedOver (PostgresInit.createOver X) commands wr we ∧
    (∀ x ∈ commands, Migrate.AdditiveStatement schema changes x) ∧
    Migrate.CheckedOver X schema shape (Migrate.checkedTables changes) we wk ∧
    PostgresInit.IssuedOver (PostgresInit.createOver X)
      [(PostgresSql.recordApplied version sources.schema sources.policies, "INSERT 0 1")] wk w₃ ∧
    st w₃ = .ok .inTransaction w₄ ∧
    C "COMMIT" w₄ (.ok "COMMIT" w₅) ∧
    st w₅ = .ok .idle w'

/-- A call is a `Migrate.AdditiveRun` exactly when the new sources parsed, their declared defaults were stored, the
    shape of their schema text compiled, the read before the transaction (`Migrate.readLatest`, kept as its own
    equation: it runs on its own connection) returned `seen`, the new connection opened from the state that left, and
    `AdditiveRunOver` holds from the state the opening left — over the production transaction driver's status reader, its own command equations restricted to
    the three texts of `Postgres.controlTexts`, and `Postgres.exec`'s own equations on that connection restricted to
    `Migrate.MigrateStatement` of the new sources, their parsed schema and their stored defaults
    (`Migrate.LatestRead.on`, `Migrate.Issued.plannedOn`, `Migrate.Checked.on`). No premise. So the two command
    equations of a `Migrate.AdditiveRun` are on `Postgres.controlTexts`, and in the second form the equations of
    `Postgres.exec` outside the calls of the production transaction driver — the lock, the one in the right-hand
    side of `Migrate.latest_ok_iff` (which replaces the equation of the private `latest` that `Migrate.LatestRead`
    is), those of `Migrate.CheckedOver`, and those inside `PostgresInit.createOver` for the calls of the production
    driver's `create` of its three `Migrate.Issued` (the early locks, the plan's statements, the record) — are on
    statements of `Migrate.MigrateStatement` (`Migrate.earlyLocks_statement` for the early locks). The composition
    with
    `Migrate.migrate_additive_iff` is `migrate_additive_iff_listed`. -/
theorem additiveRun_listed (conninfo : String) (sources : Migrate.Sources) (w w' : Void IO.RealWorld)
    (version : Nat) (changes : List Migrate.Change) :
    Migrate.AdditiveRun conninfo sources w w' version changes ↔
      ∃ schema policies declared shape seen ws conn wc,
        Migrate.parse sources = .ok (schema, policies) ∧ Migrate.defaults sources = .ok declared ∧
        PostgresShape.compile sources.schema = .ok shape ∧
        Migrate.readLatest conninfo w = .ok seen ws ∧
        Postgres.connect conninfo ws = .ok conn wc ∧
        AdditiveRunOver (Postgres.driver conn).status
          ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
          ((Postgres.issued conn).on (Migrate.MigrateStatement sources schema declared))
          sources schema declared shape seen version changes wc w' := by
  have hb : "BEGIN ISOLATION LEVEL SERIALIZABLE" ∈ Postgres.controlTexts := by simp [Postgres.controlTexts]
  have hc : "COMMIT" ∈ Postgres.controlTexts := by simp [Postgres.controlTexts]
  constructor
  · rintro ⟨schema, policies, declared, shape, seen, ws, conn, previous, current, old, oldPolicies, commands, r, wc,
      w₀, w₁, w₂, wl, wm, wr, we, wk, w₃, w₄, w₅, hp, hd, hs, hseen, hconn, hidle, hbegin, hin, hlock, hearly,
      hlatest, rfl, hdiff, hsn, hpc, hplan, hadd, hissued, hstmts, hchecked, hrec, hhealthy, hcommit, hend⟩
    exact ⟨schema, policies, declared, shape, seen, ws, conn, wc, hp, hd, hs, hseen, hconn, previous, current, old,
      oldPolicies, commands, r, w₀, w₁, w₂, wl, wm, wr, we, wk, w₃, w₄, w₅, hidle, ⟨hb, hbegin⟩, hin,
      ⟨.inl rfl, hlock⟩,
      (Migrate.Issued.plannedOn (fun statement hs => Migrate.earlyLocks_statement _ _ _ _ statement hs)).mp hearly,
      (Migrate.LatestRead.on (.inr (.inl rfl))).mp hlatest, rfl, hdiff, hsn, hpc, hplan, hadd,
      (Migrate.Issued.plannedOn
        (fun _ hx => .inr (.inr (.inl ⟨old, changes, commands, hplan, .inl hx⟩)))).mp hissued,
      hstmts,
      (Migrate.Checked.on
        (fun table ht lock hk => .inr (.inr (.inl
          ⟨old, changes, commands, hplan, .inr ⟨table, ht, .inl ⟨lock, hk, rfl⟩⟩⟩)))
        (fun table ht command hk => .inr (.inr (.inl
          ⟨old, changes, commands, hplan, .inr ⟨table, ht, .inr ⟨command, hk, rfl⟩⟩⟩)))).mp hchecked,
      (Migrate.Issued.plannedOn (fun _ hx => .inr (.inr (.inr ⟨previous, hx⟩)))).mp hrec,
      hhealthy, ⟨hc, hcommit⟩, hend⟩
  · rintro ⟨schema, policies, declared, shape, seen, ws, conn, wc, hp, hd, hs, hseen, hconn, previous, current, old,
      oldPolicies, commands, r, w₀, w₁, w₂, wl, wm, wr, we, wk, w₃, w₄, w₅, hidle, hbegin, hin, hlock, hearly,
      hlatest, rfl, hdiff, hsn, hpc, hplan, hadd, hissued, hstmts, hchecked, hrec, hhealthy, hcommit, hend⟩
    exact ⟨schema, policies, declared, shape, seen, ws, conn, previous, current, old, oldPolicies, commands, r, wc,
      w₀, w₁, w₂, wl, wm, wr, we, wk, w₃, w₄, w₅, hp, hd, hs, hseen, hconn, hidle, hbegin.2, hin, hlock.2,
      (Migrate.Issued.plannedOn (Q := Migrate.MigrateStatement sources schema declared)
        (fun statement hs => Migrate.earlyLocks_statement _ _ _ _ statement hs)).mpr hearly,
      (Migrate.LatestRead.on (Q := Migrate.MigrateStatement sources schema declared)
        (.inr (.inl rfl))).mpr hlatest, rfl, hdiff, hsn, hpc, hplan, hadd,
      (Migrate.Issued.plannedOn (Q := Migrate.MigrateStatement sources schema declared)
        (fun _ hx => .inr (.inr (.inl ⟨old, changes, commands, hplan, .inl hx⟩)))).mpr hissued,
      hstmts,
      (Migrate.Checked.on (Q := Migrate.MigrateStatement sources schema declared)
        (fun table ht lock hk => .inr (.inr (.inl
          ⟨old, changes, commands, hplan, .inr ⟨table, ht, .inl ⟨lock, hk, rfl⟩⟩⟩)))
        (fun table ht command hk => .inr (.inr (.inl
          ⟨old, changes, commands, hplan, .inr ⟨table, ht, .inr ⟨command, hk, rfl⟩⟩⟩)))).mpr hchecked,
      (Migrate.Issued.plannedOn (Q := Migrate.MigrateStatement sources schema declared)
        (fun _ hx => .inr (.inr (.inr ⟨previous, hx⟩)))).mpr hrec,
      hhealthy, hcommit.2, hend⟩

/-- For the actual `Migrate.migrate` called without the designation: it returns `applied` with a version and
    changes, from the state `w` to the state `w'`, exactly when the right-hand side of `additiveRun_listed` holds
    between those states (`Migrate.migrate_additive_iff`, then `additiveRun_listed`). No premise. -/
theorem migrate_additive_iff_listed (conninfo : String) (sources : Migrate.Sources) (w w' : Void IO.RealWorld)
    (version : Nat) (changes : List Migrate.Change) :
    Migrate.migrate conninfo sources false w = .ok (.applied version changes) w' ↔
      ∃ schema policies declared shape seen ws conn wc,
        Migrate.parse sources = .ok (schema, policies) ∧ Migrate.defaults sources = .ok declared ∧
        PostgresShape.compile sources.schema = .ok shape ∧
        Migrate.readLatest conninfo w = .ok seen ws ∧
        Postgres.connect conninfo ws = .ok conn wc ∧
        AdditiveRunOver (Postgres.driver conn).status
          ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
          ((Postgres.issued conn).on (Migrate.MigrateStatement sources schema declared))
          sources schema declared shape seen version changes wc w' :=
  (Migrate.migrate_additive_iff conninfo sources w w' version changes).trans
    (additiveRun_listed conninfo sources w w' version changes)

/-- `run_additive` with the second form of a `Migrate.AdditiveRun`, for the actual `run` of a `migrate` invocation
    that does not allow destructive changes and ended with exit code 0 (`run_additive`, then `additiveRun_listed`):
    the variable and the two files were read; from the state that left, the actual `Migrate.migrate` returned for
    that connection string and those two texts without the designation; and when it returned `applied`, the two
    texts parsed, their defaults were stored, the shape compiled, the read before the transaction returned `seen`,
    the connection opened from the state that left, and `AdditiveRunOver` holds from the state the opening left over the restricted relations of `additiveRun_listed`. Two premises on the
    invocation and one on the run. -/
theorem run_additive_listed (inv : Invocation) (hm : inv.mode = .migrate) (hd : inv.destructive = false)
    (w w' : Void IO.RealWorld) (h : run inv w = .ok 0 w') :
    ∃ conninfo schemaText policiesText outcome w₁ w₂ w₃ w₄,
      (IO.getEnv "NYXIS_DATABASE_URL" : IO (Option String)) w = .ok (some conninfo) w₁ ∧
      IO.FS.readFile inv.schemaPath w₁ = .ok schemaText w₂ ∧
      IO.FS.readFile inv.policiesPath w₂ = .ok policiesText w₃ ∧
      Migrate.migrate conninfo ⟨schemaText, policiesText⟩ false w₃ = .ok outcome w₄ ∧
      ∀ version changes, outcome = .applied version changes →
        ∃ schema policies declared shape seen ws conn wc,
          Migrate.parse ⟨schemaText, policiesText⟩ = .ok (schema, policies) ∧
          Migrate.defaults ⟨schemaText, policiesText⟩ = .ok declared ∧
          PostgresShape.compile schemaText = .ok shape ∧
          Migrate.readLatest conninfo w₃ = .ok seen ws ∧
          Postgres.connect conninfo ws = .ok conn wc ∧
          AdditiveRunOver (Postgres.driver conn).status
            ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
            ((Postgres.issued conn).on (Migrate.MigrateStatement ⟨schemaText, policiesText⟩ schema declared))
            ⟨schemaText, policiesText⟩ schema declared shape seen version changes wc w₄ := by
  obtain ⟨conninfo, schemaText, policiesText, outcome, w₁, w₂, w₃, w₄, hg, hs, hp, ho, hrun⟩ :=
    run_additive inv hm hd w w' h
  exact ⟨conninfo, schemaText, policiesText, outcome, w₁, w₂, w₃, w₄, hg, hs, hp, ho, fun version changes heq =>
    (additiveRun_listed _ _ _ _ _ _).mp (hrun version changes heq)⟩

end Nyxis.Internal.MigrateCli

def main (args : List String) : IO UInt32 := Nyxis.Internal.MigrateCli.main args
