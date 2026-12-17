import Nyxis.Internal.CurlStdin
import Nyxis.Internal.IOTrace
import Nyxis.Authz

/-! Sending mail over SMTP(S) through the approved curl (Assumptions 2 and 3; core only). The checks a successful
`send` passed, the sequence of its IO steps and where a failed `send` stopped are proved right after `send`, with
their converses; what the file system, curl and the relay do is not.

The connection layer (`PostgresRun.runStaged`) calls this only for external-effect records that the authorization layer
(`Nyxis.Authz.externalStep`) permitted (`Authz.Payload.mail`: recipient, subject, and body, all values of declared
columns of the target row). The relay is fixed by the core configuration `Config.url`
(`smtps://[user:pass@]host[:port]`, or `smtp://host:port` for a local Mailpit or similar; it is secret because it
contains credentials), and the sender is the core configuration `Config.sender`. Request values appear only in the
recipient, subject, and body, and are never used for the destination host, the sender, or header names.

- The configuration (URL, sender, recipient, body file) is passed in a curl configuration on standard input
  (`--config -`) and does not appear in the process arguments (by the definition of `arguments`, a constant array;
  not a theorem).
- The message (RFC 5322; the subject is an encoded-word where needed, and the body is the base64 of UTF-8
  text/plain; 7-bit for a checked sender and recipient — `message_bytes`, on the bytes of `String.toUTF8`; that
  `putStr` writes exactly those bytes is not stated) is written to a temporary file (`IO.FS.createTempFile`; created
  by the runtime as readable and writable only by the owner; trusted, not proved), passed
  with `upload-file`, and its removal is attempted after sending, a failed removal being ignored (curl's SMTP cannot
  take both the configuration and the body from
  standard input, so `data` cannot be used). curl performs the escaping of a leading `.` on a line (dot-stuffing).
- `--proto =smtp,smtps`, no redirect following, 5 seconds to connect and 20 seconds for the whole transfer. A send
  failure (curl exit code other than 0) is an exception: the whole request becomes 503 and the connection layer
  attempts to roll back the transaction (one ROLLBACK attempt, whose failure is discarded; a send failure is never
  treated as success: `send_ok_iff` requires exit code 0). Whether delivery succeeds is the responsibility of the
  relay and
  beyond (Assumption 2).
-/
namespace Nyxis.Internal.MailSend

/-- Mail configuration. -/
structure Config where
  /-- The relay URL (`smtp://` / `smtps://`). -/
  url : String
  /-- The sender's email address. -/
  sender : String

/-- An email address: printable ASCII, containing no whitespace, `<`, `>`, `"`, `\`, `,`, `;`, or parentheses, and
    exactly one `@` (not first or last) (1 to 254 characters) (`validAddress_printable`, `validAddress_excluded`,
    `validAddress_true`). -/
def validAddress (s : String) : Bool :=
  s.length > 0 && s.length ≤ 254 && (s.toList.filter (· == '@')).length == 1 &&
    !s.startsWith "@" && !s.endsWith "@" &&
    s.toList.all fun c => 33 ≤ c.toNat && c.toNat ≤ 126 && !['<', '>', '"', '\\', ',', ';', '(', ')'].contains c

/-- A relay URL: starts with `smtp://` or `smtps://`, printable ASCII, containing no `"` or `\` (up to 1024 characters).
    -/
def validUrl (url : String) : Bool :=
  (url.startsWith "smtp://" || url.startsWith "smtps://") && url.length ≤ 1024 &&
    url.toList.all fun c => 33 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\'

/-- Check the two settings and assemble them. `none` if either is invalid. -/
def Config.parse (url sender : String) : Option Config :=
  if validUrl url && validAddress sender then some ⟨url, sender⟩ else none

/-- Base64 (RFC 4648). Used for the subject's encoded-words and for the body. If `wrap` is positive (a multiple of 4),
    the output is folded with CRLF so that no line is longer than `wrap` characters (`base64_lines`; the body; RFC 2045
    §6.8: each line ≤ 76). -/
def base64 (bytes : ByteArray) (wrap : Nat := 0) : String := Id.run do
  let table := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let at_ := fun (i : Nat) => table.getD i 'A'
  -- `bytes.data` makes a copy of the array on every call (quadratic time for a body), so read byte by byte with `get!`.
  let byte := fun (j : Nat) => if j < bytes.size then bytes.get! j else 0
  let mut out := ""
  let mut i := 0
  let mut column := 0
  while i < bytes.size do
    if wrap > 0 && column ≥ wrap then
      out := out ++ "\r\n"
      column := 0
    let n := (byte i).toNat * 65536 + (byte (i + 1)).toNat * 256 + (byte (i + 2)).toNat
    out := out.push (at_ (n / 262144 % 64))
    out := out.push (at_ (n / 4096 % 64))
    out := out.push (if i + 1 < bytes.size then at_ (n / 64 % 64) else '=')
    out := out.push (if i + 2 < bytes.size then at_ (n % 64) else '=')
    column := column + 4
    i := i + 3
  return out

/-- Split a string, as UTF-8, on character boundaries into chunks of at most `first` bytes for the first chunk and at
    most `rest` bytes for each later one (both at least 4). -/
def chunkByBytes (s : String) (first rest : Nat) : List String := Id.run do
  let mut done : Array String := #[]
  let mut cur := ""
  let mut size := 0
  for c in s.toList do
    if size + c.utf8Size > (if done.isEmpty then first else rest) && !cur.isEmpty then
      done := done.push cur
      cur := ""
      size := 0
    cur := cur.push c
    size := size + c.utf8Size
  if !cur.isEmpty then
    done := done.push cur
  return done.toList

/-- The subject header (the subject's characters below U+0020 and U+007F are removed first: `cleanSubject`).
    If it is printable ASCII, the `Subject: ` line fits
    in 78 characters, and it contains no `=?` that could be read as an encoded-word, it is used as is (RFC 2047 §7).
    Otherwise it becomes a sequence of UTF-8 encoded-words (`=?UTF-8?B?…?=`) split on character boundaries: the first
    word on the `Subject: ` line and each later word on its own continuation line (CRLF + SP; whitespace between
    encoded-words is ignored when decoding, §6.2). Each line of that form is ≤ 76 characters (§2): the first line is
    at most 9 + 12 + 52 (the base64 of 39 bytes) = 73, and a continuation line at most 1 + 12 + 60 (45 bytes) = 73
    (`subjectField_encoded_lines`). -/
def subjectField (subject : String) : String :=
  let cleaned := String.ofList (subject.toList.filter fun c => c.toNat ≥ 32 && c.toNat != 127)
  if cleaned.toList.all (·.toNat < 128) && cleaned.length + 9 ≤ 78 && (cleaned.splitOn "=?").length == 1 then
    "Subject: " ++ cleaned
  else
    "Subject: " ++ "\r\n ".intercalate ((chunkByBytes cleaned 39 45).map fun chunk =>
      "=?UTF-8?B?" ++ base64 chunk.toUTF8 ++ "?=")

/-- Make the body's line endings CRLF (CRLF and LF are line separators; lone CRs and NULs are removed — the output
    holds no bare CR, `crlf_carriage_return`). Written over the list of characters: every CR and every NUL is dropped, and every LF
    that remains becomes CRLF (`crlf_carriage_return`, `crlf_line_feed`, `crlf_content` and `crlf_no_nul` below). -/
def crlf (s : String) : String :=
  String.ofList ((s.toList.filter fun c => c != '\r' && c != '\x00').flatMap fun c =>
    if c == '\n' then ['\r', '\n'] else [c])

/-- The message (RFC 5322; 7-bit when the sender and the recipient pass `validAddress`: `message_ascii`,
    `message_bytes`). The sender and recipient are checked addresses, the subject is `subjectField`, and
    the body is UTF-8 text/plain sent as base64 folded at 76 characters (every line stays within the 998-byte limit of
    RFC 5322 §2.1.1 and the relay's 8BITMIME support is not relied on; sent as 8bit, a long line would exceed the limit
    and could be rejected or split by the relay). -/
def message (config : Config) (recipient subject body : String) : String :=
  "From: " ++ config.sender ++ "\r\n" ++
  "To: " ++ recipient ++ "\r\n" ++
  subjectField subject ++ "\r\n" ++
  "MIME-Version: 1.0\r\n" ++
  "Content-Type: text/plain; charset=utf-8\r\n" ++
  "Content-Transfer-Encoding: base64\r\n" ++
  "\r\n" ++
  base64 (crlf body ++ "\r\n").toUTF8 (wrap := 76) ++ "\r\n"

/-- The configuration passed to curl on standard input (`--config -`). The credentials (inside the URL) and the
    recipient do not appear in the arguments. -/
def configText (config : Config) (recipient file : String) : String :=
  String.intercalate "\n" [
    "url = " ++ CurlStdin.quote config.url,
    "mail-from = " ++ CurlStdin.quote config.sender,
    "mail-rcpt = " ++ CurlStdin.quote recipient,
    "upload-file = " ++ CurlStdin.quote file] ++ "\n"

/-- The fixed transport policy. SMTP / SMTPS only, no redirect following, 5 seconds to connect and 20 seconds for the
    whole transfer. -/
def arguments : Array String := #[
  "--disable", "--silent", "--globoff", "--noproxy", "*",
  "--proto", "=smtp,smtps", "--proto-redir", "=smtp,smtps", "--max-redirs", "0",
  "--connect-timeout", "5", "--max-time", "20",
  "--config", "-"]

/-- Send mail. Failure is an exception. -/
def send (config : Config) (recipient subject body : String) : IO Unit := do
  -- Re-check the configuration and recipient (do not send with values that bypassed the check via the constructor, or
  -- with an invalid value in the recipient column).
  unless validUrl config.url && validAddress config.sender do throw (IO.userError "mail configuration invalid")
  unless validAddress recipient do throw (IO.userError "mail recipient invalid")
  let (handle, path) ← IO.FS.createTempFile
  try
    let file := path.toString
    unless file.length > 0 && file.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127 && c != '"' && c != '\\') do
      throw (IO.userError "mail temporary file path invalid")
    handle.putStr (message config recipient subject body)
    handle.flush
    let (code, _) ← CurlStdin.run arguments (configText config recipient file)
    unless code == 0 do throw (IO.userError "mail delivery failed")
  finally
    try IO.FS.removeFile path catch _ => pure ()

/-! ## What a successful send checked

Theorems about the actual `validAddress` and `send`. Nothing is assumed about curl or the relay. -/

/-- A checked address consists of printable ASCII characters other than the space. -/
theorem validAddress_printable (s : String) (h : validAddress s = true) :
    ∀ c ∈ s.toList, 33 ≤ c.toNat ∧ c.toNat ≤ 126 := by
  unfold validAddress at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro c hc
  exact (h.2 c hc).1

/-- A checked address contains no carriage return and no line feed, so it cannot start a new line in the envelope
    (`mail-from` / `mail-rcpt`) or in the `From:` / `To:` headers of `message`. -/
theorem validAddress_no_line_break (s : String) (h : validAddress s = true) :
    '\r' ∉ s.toList ∧ '\n' ∉ s.toList := by
  have hp := validAddress_printable s h
  constructor
  · intro hc; have := (hp _ hc).1; revert this; decide
  · intro hc; have := (hp _ hc).1; revert this; decide

/-- An accepted relay URL starts with `smtp://` or `smtps://`, has at most 1024 characters, each printable ASCII other
    than the space (code 33 to 126) and none a `"` or a `\`. Nothing is said about the rest of the URL (host, port,
    credentials). -/
theorem validUrl_true (url : String) (h : validUrl url = true) :
    (url.startsWith "smtp://" = true ∨ url.startsWith "smtps://" = true) ∧ url.length ≤ 1024 ∧
      ∀ c ∈ url.toList, 33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '"' ∧ c ≠ '\\' := by
  simp only [validUrl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    and_assoc] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- An accepted address has 1 to 254 characters, exactly one `@`, and neither starts nor ends with `@` (its characters:
    `validAddress_printable`). -/
theorem validAddress_true (s : String) (h : validAddress s = true) :
    0 < s.length ∧ s.length ≤ 254 ∧ (s.toList.filter (· == '@')).length = 1 ∧
      s.startsWith "@" = false ∧ s.endsWith "@" = false := by
  simp only [validAddress, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, gt_iff_lt] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- An accepted address holds none of the eight characters the definition lists: angle brackets, the double quote,
    the backslash, the comma, the semicolon and parentheses. With `validAddress_printable` (codes 33 to 126) and
    `validAddress_true` these are all the conditions of the definition. Nothing is said about how a mail program reads
    the `From` and `To` lines. -/
theorem validAddress_excluded (s : String) (h : validAddress s = true) :
    ∀ c ∈ s.toList, c ∉ ['<', '>', '"', '\\', ',', ';', '(', ')'] := by
  unfold validAddress at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro c hc
  have hx := (h.2 c hc).2
  simpa using hx

/-- A configuration `Config.parse` returns holds exactly the two given values, and each passed its check. -/
theorem Config.parse_some (url sender : String) (config : Config) (h : Config.parse url sender = some config) :
    config = ⟨url, sender⟩ ∧ validUrl url = true ∧ validAddress sender = true := by
  unfold Config.parse at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases h
    exact ⟨rfl, hc.1, hc.2⟩
  · cases h

/-- If the actual `send` completes successfully, the relay URL passed `validUrl` and both the configured sender and
    the recipient passed `validAddress`. The premise is only the successful completion of `send` itself. The part of
    `send` inside `try … finally` is `send_trace`. Not stated: what curl sends, and what the relay does. -/
theorem send_success (config : Config) (recipient subject body : String) (w w' : Void IO.RealWorld) (u : Unit)
    (h : send config recipient subject body w = .ok u w') :
    validUrl config.url = true ∧ validAddress config.sender = true ∧ validAddress recipient = true := by
  unfold send at h
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc1 =>
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc2 =>
  simp only [Bool.and_eq_true] at hc1
  exact ⟨hc1.1, hc1.2, hc2⟩

/-- The check `send` applies to the temporary file's path before putting it in curl's configuration: non-empty,
    printable ASCII (the space allowed), with no `"` and no `\`. (`send` writes the check inline; the theorem below
    uses this name for the same expression.) -/
def validFile (file : String) : Bool :=
  file.length > 0 && file.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127 && c != '"' && c != '\\')

/-- A path that passed `validFile` is non-empty, and each character is printable ASCII (code 32 to 126) and neither a
    `"` nor a `\`. So it contains no line break. -/
theorem validFile_chars (file : String) (h : validFile file = true) :
    0 < file.length ∧ ∀ c ∈ file.toList, 32 ≤ c.toNat ∧ c.toNat < 127 ∧ c ≠ '"' ∧ c ≠ '\\' := by
  simp only [validFile, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    gt_iff_lt, and_assoc] at h
  exact h

/-- The lines of `configText`, by name: `url`, `mail-from`, `mail-rcpt` and `upload-file`, in this order, each a fixed
    key followed by `CurlStdin.quote` of its value. (`configText` writes the same list inline; `configText_lines`.) -/
def configLines (config : Config) (recipient file : String) : List String :=
  ["url = " ++ CurlStdin.quote config.url,
   "mail-from = " ++ CurlStdin.quote config.sender,
   "mail-rcpt = " ++ CurlStdin.quote recipient,
   "upload-file = " ++ CurlStdin.quote file]

/-- The actual `configText` is the four lines of `configLines` joined by line feeds, followed by one more line feed. -/
theorem configText_lines (config : Config) (recipient file : String) :
    configText config recipient file = String.intercalate "\n" (configLines config recipient file) ++ "\n" ∧
      (configLines config recipient file).length = 4 :=
  ⟨rfl, rfl⟩

/-- No line of the configuration contains a line feed or a carriage return, whatever the relay URL, the sender, the
    recipient and the file path are (`CurlStdin.quote_no_line_break`): every value stays on the line it was written
    on, and `CurlStdin.quote_read` reads each value back. -/
theorem configLines_no_line_break (config : Config) (recipient file : String) (line : String)
    (hl : line ∈ configLines config recipient file) (x : Char) (hx : x ∈ line.toList) : x ≠ '\n' ∧ x ≠ '\r' := by
  have entry : ∀ (key value : String), (∀ c ∈ key.toList, c ≠ '\n' ∧ c ≠ '\r') →
      x ∈ (key ++ CurlStdin.quote value).toList → x ≠ '\n' ∧ x ≠ '\r' := by
    intro key value hk h
    simp only [String.toList_append, List.mem_append] at h
    rcases h with h | h
    · exact hk x h
    · exact CurlStdin.quote_no_line_break value x h
  simp only [configLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with hl | hl | hl | hl <;> (subst hl; exact entry _ _ (by decide) hx)

/-- The configuration text holds exactly four line feeds, whatever the values are: the three that join the four lines
    and the final one. So the text has the four lines of `configLines` and no other. Not stated: that curl reads one
    option per line. -/
theorem configText_line_feeds (config : Config) (recipient file : String) :
    (configText config recipient file).toList.count '\n' = 4 := by
  have h := configLines_no_line_break config recipient file
  have z : ∀ line ∈ configLines config recipient file, line.toList.count '\n' = 0 := fun line hl =>
    List.count_eq_zero.mpr (fun hx => (h line hl _ hx).1 rfl)
  rw [(configText_lines config recipient file).1]
  simp only [configLines, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at z
  obtain ⟨z1, z2, z3, z4⟩ := z
  simp only [String.toList_append, List.count_append] at z1 z2 z3 z4
  simp [configLines, List.count_append]
  omega

/-- If the actual `send` completes successfully, then, over consecutive IO states: `IO.FS.createTempFile` returned a
    handle and a path; the path passed `validFile`; exactly `message config recipient subject body` was written to
    that handle and flushed; `CurlStdin.run` completed once with the fixed `arguments` and
    `configText config recipient path` as its input and returned exit code 0; and the finalizer (removal of that file,
    with its failure ignored) completed from the state curl left. The premise is only the successful completion of
    `send` itself. Not stated: what the file operations and curl do in the outside world (that the file holds the
    message when curl reads it, what curl sends for the configuration text), what the relay does, and that the file
    is actually gone afterwards (the finalizer ignores a failed removal). -/
theorem send_trace (config : Config) (recipient subject body : String) (w w' : Void IO.RealWorld) (u : Unit)
    (h : send config recipient subject body w = .ok u w') :
    ∃ handle path output w1 w2 w3 w4,
      IO.FS.createTempFile w = .ok (handle, path) w1 ∧
      validFile path.toString = true ∧
      handle.putStr (message config recipient subject body) w1 = .ok () w2 ∧
      handle.flush w2 = .ok () w3 ∧
      CurlStdin.run arguments (configText config recipient path.toString) w3 = .ok (0, output) w4 ∧
      (try IO.FS.removeFile path catch _ => pure ()) w4 = .ok () w' := by
  unfold send at h
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc1 =>
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc2 =>
  try dsimp only at h
  obtain ⟨⟨handle, path⟩, w1, hcreate, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  dsimp only at h
  obtain ⟨wm, b, h, hfin⟩ := (IOTrace.tryFinally_ok _ _ _ _ _).mp h
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc3 =>
  obtain ⟨_, w2, hput, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨_, w3, hflush, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨⟨code, output⟩, w4, hrun, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  dsimp only at h
  split at h
  case isFalse => cases h
  case isTrue hc4 =>
  cases h
  have : code = 0 := by simpa using hc4
  subst this
  exact ⟨handle, path, output, w1, w2, w3, wm, hcreate, hc3, hput, hflush, hrun, hfin⟩

/-! ## What a failed send did

The other direction of `send_trace`, for the actual `send`. Nothing is assumed about curl or the relay. -/

/-- Where the part of a failed `send` inside `try … finally` stopped, from the IO state `w1` after the temporary file
    was created to the state `wm` it left: the file's path did not pass `validFile` (the fixed error; nothing was
    written and curl was not started), or writing the message failed, or the write succeeded and flushing failed, or
    both succeeded and the one run of curl (the fixed `arguments`, `configText config recipient path`) itself ended
    with the error, or that run returned a non-zero exit code (the fixed error; nothing ran after curl). -/
def SendStopped (config : Config) (recipient subject body : String) (handle : IO.FS.Handle) (path : System.FilePath)
    (e : IO.Error) (w1 wm : Void IO.RealWorld) : Prop :=
  (validFile path.toString = false ∧ e = IO.userError "mail temporary file path invalid" ∧ wm = w1) ∨
  (validFile path.toString = true ∧
    (handle.putStr (message config recipient subject body) w1 = .error e wm ∨
     ∃ w2, handle.putStr (message config recipient subject body) w1 = .ok () w2 ∧
       (handle.flush w2 = .error e wm ∨
        ∃ w3, handle.flush w2 = .ok () w3 ∧
          (CurlStdin.run arguments (configText config recipient path.toString) w3 = .error e wm ∨
           ∃ code output, CurlStdin.run arguments (configText config recipient path.toString) w3
               = .ok (code, output) wm ∧ code ≠ 0 ∧ e = IO.userError "mail delivery failed"))))

/-- If the actual `send` ends with an error, it stopped at one of these places (that the places exclude one another is
    not stated). (1) The relay URL or the
    configured sender did not pass its check: the fixed error, the IO state unchanged — no file was created and curl
    was not started. (2) The recipient did not pass `validAddress`: the fixed error, the IO state unchanged — likewise.
    (3) Creating the temporary file failed with that error. (4) The file was created, the part inside `try … finally`
    stopped as `SendStopped` says, and the finalizer (removal of that file, with its failure ignored) then completed
    from the state that part left; the error is the one of that part. So a failed `send` started curl at most once,
    with the same arguments and configuration text as a successful one, only after the recipient passed its check (that the configuration
    passed its check too is `send_error_iff`) and the message was written and flushed, and the temporary file's removal was attempted whenever the file had been
    created. The premise is only that `send` ended with an error. Not stated: what curl sent to the relay before it
    failed (the mail may have been accepted by the relay even though `send` failed), what the file operations do in
    the outside world, and that the file is actually gone afterwards. -/
theorem send_error (config : Config) (recipient subject body : String) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : send config recipient subject body w = .error e w') :
    (w' = w ∧ (validUrl config.url && validAddress config.sender) = false ∧
      e = IO.userError "mail configuration invalid") ∨
    (w' = w ∧ validAddress recipient = false ∧ e = IO.userError "mail recipient invalid") ∨
    (validAddress recipient = true ∧ IO.FS.createTempFile w = .error e w') ∨
    (validAddress recipient = true ∧ ∃ handle path w1 wm,
      IO.FS.createTempFile w = .ok (handle, path) w1 ∧
      SendStopped config recipient subject body handle path e w1 wm ∧
      (try IO.FS.removeFile path catch _ => pure ()) wm = .ok () w') := by
  unfold send at h
  split at h
  case isFalse hc1 =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact .inl ⟨rfl, Bool.eq_false_iff.mpr hc1, rfl⟩
  case isTrue hc1 =>
  split at h
  case isFalse hc2 =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact .inr (.inl ⟨rfl, Bool.eq_false_iff.mpr hc2, rfl⟩)
  case isTrue hc2 =>
  try dsimp only at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hcreate | ⟨⟨handle, path⟩, w1, hcreate, h⟩
  · exact .inr (.inr (.inl ⟨hc2, hcreate⟩))
  dsimp only at h
  rcases IOTrace.tryFinally_error _ _ _ _ _ h with ⟨wm, b, h, hfin⟩ | ⟨wm, _, hfin⟩
  rotate_left
  · exact absurd hfin (IOTrace.tryCatch_pure_ne_error _ _ _ _ _)
  cases b
  refine .inr (.inr (.inr ⟨hc2, handle, path, w1, wm, hcreate, ?_, hfin⟩))
  unfold SendStopped
  split at h
  case isFalse hc3 =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact .inl ⟨Bool.eq_false_iff.mpr hc3, rfl, rfl⟩
  case isTrue hc3 =>
  refine .inr ⟨hc3, ?_⟩
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hput | ⟨_, w2, hput, h⟩
  · exact .inl hput
  refine .inr ⟨w2, hput, ?_⟩
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hflush | ⟨_, w3, hflush, h⟩
  · exact .inl hflush
  refine .inr ⟨w3, hflush, ?_⟩
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hrun | ⟨⟨code, output⟩, w4, hrun, h⟩
  · exact .inl hrun
  dsimp only at h
  split at h
  case isFalse hc4 =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact .inr ⟨code, output, hrun, by simpa using hc4, rfl⟩
  case isTrue hc4 =>
    change EST.Out.ok _ _ = EST.Out.error _ _ at h
    cases h

/-! ### The converses: when the actual `send` returns and when it fails -/

/-- `send_success` and `send_trace` as one statement, with the converse: the actual `send` completes at the state `w'`
    exactly when the relay URL passed `validUrl`, the configured sender and the recipient passed `validAddress`, and,
    over consecutive IO states, `IO.FS.createTempFile` returned a handle and a path, the path passed `validFile`,
    `message config recipient subject body` was written to the handle and flushed, `CurlStdin.run` completed once
    with the fixed `arguments` and `configText config recipient path` and exit code 0, and the finalizer (removal of
    the file, with its failure ignored) completed from the state curl left. The four file operations and the run of
    curl stay as equations: nothing is said about the file system, curl or the relay. -/
theorem send_ok_iff (config : Config) (recipient subject body : String) (w w' : Void IO.RealWorld) (u : Unit) :
    send config recipient subject body w = .ok u w' ↔
      validUrl config.url = true ∧ validAddress config.sender = true ∧ validAddress recipient = true ∧
      ∃ handle path output w1 w2 w3 w4,
        IO.FS.createTempFile w = .ok (handle, path) w1 ∧
        validFile path.toString = true ∧
        handle.putStr (message config recipient subject body) w1 = .ok () w2 ∧
        handle.flush w2 = .ok () w3 ∧
        CurlStdin.run arguments (configText config recipient path.toString) w3 = .ok (0, output) w4 ∧
        (try IO.FS.removeFile path catch _ => pure ()) w4 = .ok () w' := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := send_success config recipient subject body w w' u h
    exact ⟨h1, h2, h3, send_trace config recipient subject body w w' u h⟩
  · rintro ⟨h1, h2, h3, handle, path, output, w1, w2, w3, w4, hcreate, hfile, hput, hflush, hrun, hfin⟩
    have hc1 : (validUrl config.url && validAddress config.sender) = true := by rw [h1, h2]; rfl
    unfold validFile at hfile
    unfold send
    simp only [hc1, h3, ↓reduceIte]
    refine (IOTrace.bind_of_ok hcreate).trans ?_
    dsimp only
    refine (IOTrace.tryFinally_ok _ _ _ _ _).mpr ⟨w4, (), ?_, hfin⟩
    simp only [hfile, ↓reduceIte]
    refine (IOTrace.bind_of_ok hput).trans ?_
    refine (IOTrace.bind_of_ok hflush).trans ?_
    refine (IOTrace.bind_of_ok hrun).trans ?_
    rfl

/-- `send_error` with the checks that had passed, and its converse: the actual `send` ends with the error `e` at the
    state `w'` exactly when one of four holds. (1) The relay URL or the configured sender did not pass its check.
    (2) They passed and the recipient did not pass `validAddress`. In these two the error is fixed and the IO state
    is unchanged. (3) All passed and creating the temporary file failed with `e`. (4) All passed, the file was
    created, the part inside `try … finally` stopped with `e` as `SendStopped` says, and the finalizer then completed
    from the state that part left. The last three cases say that the configuration passed its check, which
    `send_error` leaves out. The converse of the fourth case is proved with `IOTrace.tryFinally_error_iff`. -/
theorem send_error_iff (config : Config) (recipient subject body : String) (w w' : Void IO.RealWorld)
    (e : IO.Error) :
    send config recipient subject body w = .error e w' ↔
      (w' = w ∧ (validUrl config.url && validAddress config.sender) = false ∧
        e = IO.userError "mail configuration invalid") ∨
      (w' = w ∧ (validUrl config.url && validAddress config.sender) = true ∧ validAddress recipient = false ∧
        e = IO.userError "mail recipient invalid") ∨
      ((validUrl config.url && validAddress config.sender) = true ∧ validAddress recipient = true ∧
        IO.FS.createTempFile w = .error e w') ∨
      ((validUrl config.url && validAddress config.sender) = true ∧ validAddress recipient = true ∧
        ∃ handle path w1 wm,
          IO.FS.createTempFile w = .ok (handle, path) w1 ∧
          SendStopped config recipient subject body handle path e w1 wm ∧
          (try IO.FS.removeFile path catch _ => pure ()) wm = .ok () w') := by
  constructor
  · intro h
    have h0 := h
    unfold send at h
    split at h
    case isFalse hc1 =>
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
      exact .inl ⟨rfl, Bool.eq_false_iff.mpr hc1, rfl⟩
    case isTrue hc1 =>
    rcases send_error config recipient subject body w w' e h0 with ⟨_, hf, _⟩ | ⟨hw, h2, he⟩ | ⟨h2, hcreate⟩ |
      ⟨h2, rest⟩
    · rw [hc1] at hf; cases hf
    · exact .inr (.inl ⟨hw, hc1, h2, he⟩)
    · exact .inr (.inr (.inl ⟨hc1, h2, hcreate⟩))
    · exact .inr (.inr (.inr ⟨hc1, h2, rest⟩))
  · rintro (⟨rfl, hc1, rfl⟩ | ⟨rfl, hc1, h2, rfl⟩ | ⟨hc1, h2, hcreate⟩ |
      ⟨hc1, h2, handle, path, w1, wm, hcreate, hs, hfin⟩)
    · unfold send
      simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold send
      simp only [hc1, h2, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold send
      simp only [hc1, h2, ↓reduceIte]
      exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hcreate)
    · unfold send
      simp only [hc1, h2, ↓reduceIte]
      refine (IOTrace.bind_of_ok hcreate).trans ?_
      dsimp only
      refine (IOTrace.tryFinally_error_iff _ _ _ _ _).mpr (.inl ⟨wm, (), ?_, hfin⟩)
      unfold SendStopped validFile at hs
      rcases hs with ⟨hv, rfl, rfl⟩ | ⟨hv, hput | ⟨w2, hput, hflush | ⟨w3, hflush, hrun |
        ⟨code, output, hrun, hne, rfl⟩⟩⟩⟩
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp only [hv, ↓reduceIte]
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hput)
      · simp only [hv, ↓reduceIte]
        refine (IOTrace.bind_of_ok hput).trans ?_
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hflush)
      · simp only [hv, ↓reduceIte]
        refine (IOTrace.bind_of_ok hput).trans ?_
        refine (IOTrace.bind_of_ok hflush).trans ?_
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hrun)
      · have hb : (code == 0) = false := by simpa using hne
        simp only [hv, ↓reduceIte]
        refine (IOTrace.bind_of_ok hput).trans ?_
        refine (IOTrace.bind_of_ok hflush).trans ?_
        refine (IOTrace.bind_of_ok hrun).trans ?_
        dsimp only
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rfl

/-! ## What the assembled message holds

Theorems about the actual `base64`, `chunkByBytes` and `subjectField`. The loop of `base64` is a `while`, unfolded one
iteration at a time by `Lean.Loop.forIn_eq_of_monadTail`; the loop of `chunkByBytes` is a `for` over a list, unfolded
by `List.forIn_cons`. -/

/-- The 64 characters of the base64 alphabet (RFC 4648 §4), in the order of their values. -/
def base64Alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

/-- A character `base64` may emit inside a line: one of the 64 characters of the alphabet, or the padding `=`. -/
def Base64Char (c : Char) : Prop := c ∈ base64Alphabet ∨ c = '='

/-- A `while` loop in `Id` preserves an invariant that each iteration preserves, when a measure decreases on every
    iteration that continues. -/
private theorem loop_invariant {β : Type} (P : β → Prop) (measure : β → Nat) (f : Unit → β → Id (ForInStep β))
    (step : ∀ b, P b → (∃ b', f () b = pure (.done b') ∧ P b') ∨
      (∃ b', f () b = pure (.yield b') ∧ P b' ∧ measure b' < measure b))
    (b : β) (h : P b) : P (forIn (m := Id) Lean.Loop.mk b f) := by
  induction hn : measure b using Nat.strongRecOn generalizing b with
  | _ n ih =>
    show P (Lean.Loop.forIn _ b f)
    rw [Lean.Loop.forIn_eq_of_monadTail]
    rcases step b h with ⟨b', hf, hp⟩ | ⟨b', hf, hp, hm⟩
    · rw [hf]; exact hp
    · rw [hf]; exact ih _ (hn ▸ hm) b' hp rfl

private theorem intercalate_snoc_append (s : String) (l : List String) (a t : String) :
    s.intercalate (l ++ [a]) ++ t = s.intercalate (l ++ [a ++ t]) := by
  by_cases hl : l = []
  · simp [hl]
  · rw [String.intercalate_append_of_ne_nil hl (by simp), String.intercalate_append_of_ne_nil hl (by simp)]
    simp [String.append_assoc]

private theorem intercalate_snoc_separator (s : String) (l : List String) (a : String) :
    s.intercalate (l ++ [a]) ++ s = s.intercalate ((l ++ [a]) ++ [""]) := by
  rw [String.intercalate_append_of_ne_nil (l := l ++ [a]) (by simp) (by simp)]
  simp

/-- The invariant of the loop of `base64`: the output so far is finished lines and a current line joined by CRLF. -/
private def Folded (wrap : Nat) (s : String × Nat × Nat) : Prop :=
  ∃ (lines : List String) (cur : String), s.1 = "\r\n".intercalate (lines ++ [cur]) ∧
    (∀ l ∈ lines, ∀ c ∈ l.toList, Base64Char c) ∧ (∀ c ∈ cur.toList, Base64Char c) ∧
    (wrap = 0 → lines = []) ∧
    (0 < wrap → wrap % 4 = 0 →
      cur.length = s.2.2 ∧ s.2.2 ≤ wrap ∧ s.2.2 % 4 = 0 ∧ ∀ l ∈ lines, l.length ≤ wrap)

private theorem folded_break (wrap : Nat) (out : String) (i j column : Nat) (h : Folded wrap (out, i, column))
    (hw : 0 < wrap) : Folded wrap (out ++ "\r\n", j, 0) := by
  obtain ⟨lines, cur, ho, hl, hc, _, hk⟩ := h
  refine ⟨lines ++ [cur], "", ?_, ?_, by simp, by omega, ?_⟩
  · show out ++ "\r\n" = _
    rw [show out = _ from ho, intercalate_snoc_separator]
  · intro l hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hl l hm
    · rw [List.mem_singleton.mp hm]; exact hc
  · intro _ h4
    obtain ⟨hlen, hle, _, hls⟩ := hk hw h4
    refine ⟨rfl, Nat.zero_le _, rfl, ?_⟩
    intro l hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hls l hm
    · rw [List.mem_singleton.mp hm, hlen]; exact hle

private theorem folded_push (wrap : Nat) (out : String) (i j column : Nat) (a b c d : Char)
    (h : Folded wrap (out, i, column)) (hlt : 0 < wrap → column < wrap)
    (ha : Base64Char a) (hb : Base64Char b) (hc : Base64Char c) (hd : Base64Char d) :
    Folded wrap ((((out.push a).push b).push c).push d, j, column + 4) := by
  obtain ⟨lines, cur, ho, hl, hcur, h0, hk⟩ := h
  refine ⟨lines, (((cur.push a).push b).push c).push d, ?_, hl, ?_, h0, ?_⟩
  · show (((out.push a).push b).push c).push d = _
    rw [show out = _ from ho]
    simp only [String.push_eq_append, String.append_assoc, intercalate_snoc_append]
  · intro x hx
    simp only [String.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact hcur x hx
    · exact hx ▸ ha
    · exact hx ▸ hb
    · exact hx ▸ hc
    · exact hx ▸ hd
  · intro hw h4
    obtain ⟨hlen, _, hm, hls⟩ := hk hw h4
    have := hlt hw
    refine ⟨?_, ?_, ?_, hls⟩
    · simp only [String.length_push]; show _ = column + 4; rw [hlen]
    · show column + 4 ≤ wrap
      have : column % 4 = 0 := hm
      omega
    · show (column + 4) % 4 = 0
      have : column % 4 = 0 := hm
      omega

private theorem base64Char_at (i : Nat) :
    Base64Char ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray.getD i 'A') := by
  left
  unfold Array.getD
  split
  · exact Array.getElem_mem_toList _
  · decide

private theorem base64Char_pad (p : Prop) [Decidable p] (i : Nat) :
    Base64Char (if p then
      "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray.getD i 'A' else '=') := by
  split
  · exact base64Char_at i
  · exact .inr rfl

/-- The output of the actual `base64` is lines joined by CRLF. Every character of every line is in the alphabet or is
    `=`. With `wrap = 0` there is one line (no CRLF is emitted), and with a positive `wrap` that is a multiple of 4 no
    line is longer than `wrap`. Nothing is said about which characters are emitted for which bytes. -/
theorem base64_lines (bytes : ByteArray) (wrap : Nat) :
    ∃ lines : List String, base64 bytes wrap = "\r\n".intercalate lines ∧
      (∀ line ∈ lines, ∀ c ∈ line.toList, Base64Char c) ∧
      (wrap = 0 → lines.length = 1) ∧
      (0 < wrap → wrap % 4 = 0 → ∀ line ∈ lines, line.length ≤ wrap) := by
  unfold base64
  simp only [Id.run]
  have start : Folded wrap ("", 0, 0) := ⟨[], "", rfl, by simp, by simp, fun _ => rfl, fun _ _ => by simp⟩
  have fin : ∀ r : String × Nat × Nat, Folded wrap r → ∃ lines : List String, r.1 = "\r\n".intercalate lines ∧
      (∀ line ∈ lines, ∀ c ∈ line.toList, Base64Char c) ∧
      (wrap = 0 → lines.length = 1) ∧
      (0 < wrap → wrap % 4 = 0 → ∀ line ∈ lines, line.length ≤ wrap) := by
    rintro r ⟨lines, cur, ho, hl, hc, h0, hk⟩
    refine ⟨lines ++ [cur], ho, ?_, ?_, ?_⟩
    · intro l hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hl l hm
      · rw [List.mem_singleton.mp hm]; exact hc
    · intro hw; simp [h0 hw]
    · intro hw h4 l hm
      obtain ⟨hlen, hle, _, hls⟩ := hk hw h4
      rcases List.mem_append.mp hm with hm | hm
      · exact hls l hm
      · rw [List.mem_singleton.mp hm, hlen]; exact hle
  show ∃ lines : List String, (forIn (m := Id) Lean.Loop.mk ("", 0, 0) _).1 = _ ∧ _
  refine fin _ (loop_invariant (Folded wrap) (fun s => bytes.size - s.2.1) _ ?_ ("", 0, 0) start)
  · rintro ⟨out, i, column⟩ h
    by_cases hi : i < bytes.size
    · right
      by_cases hb : (decide (wrap > 0) && decide (column ≥ wrap)) = true
      · simp only [hi, hb, ↓reduceIte]
        refine ⟨_, rfl, ?_, by show bytes.size - (i + 3) < bytes.size - i; omega⟩
        have hw : 0 < wrap := by simp at hb; exact hb.1
        exact folded_push wrap _ i _ 0 _ _ _ _ (folded_break wrap out i i column h hw) (fun h => h)
          (base64Char_at _) (base64Char_at _) (base64Char_pad _ _) (base64Char_pad _ _)
      · simp only [hi, hb, ↓reduceIte]
        refine ⟨_, rfl, ?_, by show bytes.size - (i + 3) < bytes.size - i; omega⟩
        refine folded_push wrap out i _ column _ _ _ _ h ?_
          (base64Char_at _) (base64Char_at _) (base64Char_pad _ _) (base64Char_pad _ _)
        intro hw
        simp at hb
        exact hb hw
    · left
      simp only [hi, ↓reduceIte]
      exact ⟨_, rfl, h⟩

/-- The alphabet holds no CR and no LF. -/
theorem base64Alphabet_no_line_break : '\r' ∉ base64Alphabet ∧ '\n' ∉ base64Alphabet := by decide

/-- Unfolded (`wrap = 0`), every character of the output of `base64` is in the alphabet or is `=`. -/
theorem base64_chars (bytes : ByteArray) : ∀ c ∈ (base64 bytes).toList, Base64Char c := by
  obtain ⟨lines, he, hc, h1, _⟩ := base64_lines bytes 0
  match lines, h1 rfl with
  | [line], _ =>
    rw [he, String.intercalate_singleton]
    exact hc line (by simp)

/-- A character of the alphabet, or `=`, is neither CR nor LF. -/
theorem Base64Char.no_line_break {c : Char} (h : Base64Char c) : c ≠ '\r' ∧ c ≠ '\n' := by
  rcases h with h | h
  · exact ⟨fun e => base64Alphabet_no_line_break.1 (e ▸ h), fun e => base64Alphabet_no_line_break.2 (e ▸ h)⟩
  · subst h; decide

/-- The output of the actual `subjectField` is `Subject: ` followed by words joined by the folding separator (CRLF and
    one space), and no word holds a CR or an LF: the only line breaks of the header are those of the separator, each
    followed by a space, whatever the subject is. Nothing is said about the length of a line or about what the words
    decode to. -/
theorem subjectField_words (subject : String) :
    ∃ words : List String, subjectField subject = "Subject: " ++ "\r\n ".intercalate words ∧
      ∀ word ∈ words, ∀ c ∈ word.toList, c ≠ '\r' ∧ c ≠ '\n' := by
  unfold subjectField
  simp only []
  split
  · refine ⟨[String.ofList (subject.toList.filter fun c => c.toNat ≥ 32 && c.toNat != 127)], by simp, ?_⟩
    intro word hw c hc
    rw [List.mem_singleton.mp hw] at hc
    simp only [String.toList_ofList, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hc
    have h32 := hc.2.1
    constructor <;> rintro rfl <;> revert h32 <;> decide
  · refine ⟨_, rfl, ?_⟩
    intro word hw c hc
    obtain ⟨chunk, _, rfl⟩ := List.mem_map.mp hw
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · revert c; decide
    · exact (base64_chars _ c hc).no_line_break
    · revert c; decide

/-- A `while` loop in `Id` ends in a state satisfying `Q` when each iteration either stops in such a state or keeps an
    invariant `P` and decreases a measure. -/
private theorem loop_result {β : Type} (P Q : β → Prop) (measure : β → Nat) (f : Unit → β → Id (ForInStep β))
    (step : ∀ b, P b → (∃ b', f () b = pure (.done b') ∧ Q b') ∨
      (∃ b', f () b = pure (.yield b') ∧ P b' ∧ measure b' < measure b))
    (b : β) (h : P b) : Q (forIn (m := Id) Lean.Loop.mk b f) := by
  induction hn : measure b using Nat.strongRecOn generalizing b with
  | _ n ih =>
    show Q (Lean.Loop.forIn _ b f)
    rw [Lean.Loop.forIn_eq_of_monadTail]
    rcases step b h with ⟨b', hf, hq⟩ | ⟨b', hf, hp, hm⟩
    · rw [hf]; exact hq
    · rw [hf]; exact ih _ (hn ▸ hm) b' hp rfl

/-- Unfolded (`wrap = 0`), the actual `base64` emits four characters for every three bytes, the last group padded: the
    output has `4 * ⌈size / 3⌉` characters. Nothing is said about which characters they are (`base64_chars`). -/
theorem base64_length (bytes : ByteArray) : (base64 bytes).length = 4 * ((bytes.size + 2) / 3) := by
  unfold base64
  simp only [Id.run]
  show (forIn (m := Id) Lean.Loop.mk ("", 0, 0) _).1.length = _
  refine loop_result (fun s : String × Nat × Nat => s.1.length = 4 * (s.2.1 / 3) ∧ s.2.1 % 3 = 0 ∧
      s.2.1 ≤ bytes.size + 2)
    (fun s => s.1.length = 4 * ((bytes.size + 2) / 3)) (fun s => bytes.size - s.2.1) _ ?_ ("", 0, 0) (by simp)
  rintro ⟨out, i, column⟩ ⟨hl, hm, hle⟩
  have hl : out.length = 4 * (i / 3) := hl
  have hm : i % 3 = 0 := hm
  have hle : i ≤ bytes.size + 2 := hle
  by_cases hi : i < bytes.size
  · right
    simp only [hi, ↓reduceIte, show (decide (0 > 0) && decide (column ≥ 0)) = false from by simp, Bool.false_eq_true]
    refine ⟨_, rfl, ⟨?_, ?_, ?_⟩, by show bytes.size - (i + 3) < bytes.size - i; omega⟩
    · show ((((out.push _).push _).push _).push _).length = 4 * ((i + 3) / 3)
      simp only [String.length_push]; omega
    · show (i + 3) % 3 = 0
      omega
    · show i + 3 ≤ bytes.size + 2
      omega
  · left
    simp only [hi, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    show out.length = _
    omega

/-- A `for` loop over a list in `Id` whose body never stops early preserves an invariant that each iteration
    preserves. -/
private theorem for_invariant {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β))
    (step : ∀ a b, P b → ∃ b', f a b = pure (.yield b') ∧ P b') (l : List α) (b : β) (h : P b) :
    P (forIn (m := Id) l b f) := by
  induction l generalizing b with
  | nil => exact h
  | cons a rest ih =>
    rw [List.forIn_cons]
    obtain ⟨b', hf, hp⟩ := step a b h
    rw [hf]
    exact ih b' hp

/-- The first chunk is at most `first` bytes and every later chunk at most `rest` bytes. -/
private def Sized (first rest : Nat) (chunks : List String) : Prop :=
  (∀ chunk ∈ chunks.head?, chunk.utf8ByteSize ≤ first) ∧ (∀ chunk ∈ chunks.tail, chunk.utf8ByteSize ≤ rest)

private theorem sized_push (first rest : Nat) (done : Array String) (cur : String) (h : Sized first rest done.toList)
    (hc : cur.utf8ByteSize ≤ if done.isEmpty = true then first else rest) :
    Sized first rest (done.push cur).toList := by
  obtain ⟨l⟩ := done
  cases l with
  | nil => simpa [Sized] using hc
  | cons a l =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨by simpa using h1, ?_⟩
    intro chunk hm
    simp at hm hc
    rcases hm with hm | hm
    · exact h2 chunk (by simpa using hm)
    · exact hm ▸ hc

/-- The chunks of the actual `chunkByBytes` keep the two limits when both are at least 4 (the largest UTF-8 encoding
    of one character): the first chunk is at most `first` bytes and every later chunk at most `rest` bytes. Nothing is
    said about the chunks joining back to the string or being non-empty. -/
theorem chunkByBytes_sizes (s : String) (first rest : Nat) (hf : 4 ≤ first) (hr : 4 ≤ rest) :
    (∀ chunk ∈ (chunkByBytes s first rest).head?, chunk.utf8ByteSize ≤ first) ∧
      (∀ chunk ∈ (chunkByBytes s first rest).tail, chunk.utf8ByteSize ≤ rest) := by
  show Sized first rest (chunkByBytes s first rest)
  unfold chunkByBytes
  simp only [Id.run]
  have fin : ∀ r : Array String × String × Nat, (Sized first rest r.1.toList ∧ r.2.1.utf8ByteSize = r.2.2 ∧
      r.2.2 ≤ if r.1.isEmpty = true then first else rest) → Sized first rest
        (if (!r.2.1.isEmpty) = true then pure (r.1.push r.2.1).toList else pure r.1.toList : Id (List String)) := by
    rintro ⟨done, cur, size⟩ ⟨hd, hs, hb⟩
    have hs : cur.utf8ByteSize = size := hs
    have hb : size ≤ if done.isEmpty = true then first else rest := hb
    show Sized first rest (if (!cur.isEmpty) = true then pure (done.push cur).toList else pure done.toList : Id _)
    split
    · exact sized_push first rest done cur hd (hs ▸ hb)
    · exact hd
  refine fin _ (for_invariant (fun st : Array String × String × Nat => Sized first rest st.1.toList ∧
    st.2.1.utf8ByteSize = st.2.2 ∧ st.2.2 ≤ if st.1.isEmpty = true then first else rest) _ ?_ s.toList (#[], "", 0)
    ⟨by simp [Sized], rfl, Nat.zero_le _⟩)
  · rintro c ⟨done, cur, size⟩ ⟨hd, hs, hb⟩
    have hs : cur.utf8ByteSize = size := hs
    have hb : size ≤ if done.isEmpty = true then first else rest := hb
    have h4 := Char.utf8Size_le_four c
    by_cases hc : (decide (size + c.utf8Size > if done.isEmpty = true then first else rest) && !cur.isEmpty) = true
    · simp only [hc, ↓reduceIte]
      refine ⟨_, rfl, sized_push first rest done cur hd (hs ▸ hb), ?_, ?_⟩
      · show ("".push c).utf8ByteSize = 0 + c.utf8Size
        simp
      · show 0 + c.utf8Size ≤ if (done.push cur).isEmpty = true then first else rest
        simp; omega
    · simp only [hc]
      refine ⟨_, rfl, hd, ?_, ?_⟩
      · show (cur.push c).utf8ByteSize = size + c.utf8Size
        rw [String.utf8ByteSize_push, hs]
      · show size + c.utf8Size ≤ if done.isEmpty = true then first else rest
        by_cases hg : size + c.utf8Size > if done.isEmpty = true then first else rest
        · have he : cur = "" := by
            have hg' := hg
            simp at hc hg'
            exact hc hg'
          subst he
          have : size = 0 := by simpa using hs.symm
          split <;> omega
        · omega

/-- Words joined by the folding separator after a prefix are lines joined by CRLF: the prefix and the first word, then
    each later word after one space. -/
private theorem folded_lines (p w : String) (ws : List String) :
    p ++ "\r\n ".intercalate (w :: ws) = "\r\n".intercalate ((p ++ w) :: ws.map (" " ++ ·)) := by
  induction ws generalizing p w with
  | nil => simp
  | cons u us ih =>
    rw [String.intercalate_cons_cons, List.map_cons, String.intercalate_cons_cons, ← ih " " u]
    simp only [show "\r\n " = "\r\n" ++ " " from rfl, String.append_assoc]

/-- The encoded-word form of the subject field, for any cleaned subject: lines joined by CRLF, each at most 73
    characters, none holding a CR or an LF, at least one line and none empty. -/
private theorem encoded_lines (cleaned : String) :
    ∃ lines : List String, "Subject: " ++ "\r\n ".intercalate ((chunkByBytes cleaned 39 45).map fun chunk =>
        "=?UTF-8?B?" ++ base64 chunk.toUTF8 ++ "?=") = "\r\n".intercalate lines ∧
      (∀ line ∈ lines, line.length ≤ 73) ∧
      (∀ line ∈ lines, ∀ c ∈ line.toList, c ≠ '\r' ∧ c ≠ '\n') ∧
      lines ≠ [] ∧ ∀ line ∈ lines, 0 < line.length := by
  have hsz := chunkByBytes_sizes
    cleaned 39 45 (by omega) (by omega)
  generalize chunkByBytes cleaned 39 45 = chunks at hsz ⊢
  have word : ∀ (chunk : String) (n : Nat), chunk.utf8ByteSize ≤ n →
      ("=?UTF-8?B?" ++ base64 chunk.toUTF8 ++ "?=").length ≤ 12 + 4 * ((n + 2) / 3) := by
    intro chunk n h
    simp only [String.length_append, base64_length]
    have h1 : chunk.toUTF8.size = chunk.utf8ByteSize := rfl
    have h2 : "=?UTF-8?B?".length = 10 := by decide
    have h3 : "?=".length = 2 := by decide
    omega
  have chars : ∀ (chunk : String), ∀ c ∈ ("=?UTF-8?B?" ++ base64 chunk.toUTF8 ++ "?=").toList,
      c ≠ '\r' ∧ c ≠ '\n' := by
    intro chunk c hc
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · revert c; decide
    · exact (base64_chars _ c hc).no_line_break
    · revert c; decide
  have h9 : "Subject: ".length = 9 := by decide
  have h1 : " ".length = 1 := by decide
  cases chunks with
  | nil =>
    refine ⟨["Subject: "], by simp, ?_, ?_, by simp, ?_⟩
    · intro line hm; rw [List.mem_singleton.mp hm, h9]; omega
    · intro line hm; rw [List.mem_singleton.mp hm]; decide
    · intro line hm; rw [List.mem_singleton.mp hm, h9]; omega
  | cons c0 cs =>
    simp only [List.map_cons, folded_lines]
    have all : ∀ line ∈ ("Subject: " ++ ("=?UTF-8?B?" ++ base64 c0.toUTF8 ++ "?=")) ::
        (cs.map fun chunk => "=?UTF-8?B?" ++ base64 chunk.toUTF8 ++ "?=").map (" " ++ ·),
        line.length ≤ 73 ∧ (∀ c ∈ line.toList, c ≠ '\r' ∧ c ≠ '\n') ∧ 0 < line.length := by
      intro line hm
      simp only [List.mem_cons, List.mem_map] at hm
      rcases hm with rfl | ⟨w, ⟨chunk, hc, rfl⟩, rfl⟩
      · have := word c0 39 (hsz.1 c0 (by simp))
        refine ⟨by rw [String.length_append, h9]; omega, ?_, by rw [String.length_append, h9]; omega⟩
        intro c hc
        rw [String.toList_append, List.mem_append] at hc
        rcases hc with hc | hc
        · revert c; decide
        · exact chars c0 c hc
      · have := word chunk 45 (hsz.2 chunk (by simpa using hc))
        refine ⟨by rw [String.length_append, h1]; omega, ?_, by rw [String.length_append, h1]; omega⟩
        intro c hc'
        rw [String.toList_append, List.mem_append] at hc'
        rcases hc' with hc' | hc'
        · revert c; decide
        · exact chars chunk c hc'
    exact ⟨_, rfl, fun line hm => (all line hm).1, fun line hm => (all line hm).2.1, by simp,
      fun line hm => (all line hm).2.2⟩

/-- The output of the actual `subjectField` is lines joined by CRLF, whatever the subject is. No line holds a CR or an
    LF and no line is longer than 78 characters (RFC 5322 §2.1.1); either there is exactly one line or every line
    is at most 73 characters (for the encoded-word form the second is `subjectField_encoded_lines`; RFC 2047 §2 asks
    for at most 76 there); there is at least one line and no line is empty. The definition lets a subject used as is make a line of up to 78 characters, so 76 is not stated for
    every output. Nothing is said about which of the two forms is taken or about what the words decode to. -/
theorem subjectField_lines (subject : String) :
    ∃ lines : List String, subjectField subject = "\r\n".intercalate lines ∧
      (∀ line ∈ lines, line.length ≤ 78) ∧
      (lines.length = 1 ∨ ∀ line ∈ lines, line.length ≤ 73) ∧
      (∀ line ∈ lines, ∀ c ∈ line.toList, c ≠ '\r' ∧ c ≠ '\n') ∧
      lines ≠ [] ∧ ∀ line ∈ lines, 0 < line.length := by
  unfold subjectField
  simp only []
  split
  · rename_i h
    refine ⟨["Subject: " ++ String.ofList (subject.toList.filter fun c => c.toNat ≥ 32 && c.toNat != 127)],
      by simp, ?_, .inl rfl, ?_, by simp, ?_⟩
    · intro line hm
      rw [List.mem_singleton.mp hm]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := h.1.2
      simp only [String.length_append]
      have : "Subject: ".length = 9 := by decide
      omega
    · intro line hm c hc
      rw [List.mem_singleton.mp hm] at hc
      simp only [String.toList_append, List.mem_append, String.toList_ofList, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq] at hc
      rcases hc with hc | hc
      · revert c; decide
      · have h32 := hc.2.1
        constructor <;> rintro rfl <;> revert h32 <;> decide
    · intro line hm
      rw [List.mem_singleton.mp hm, String.length_append]
      have : "Subject: ".length = 9 := by decide
      omega
  · obtain ⟨lines, he, h73, hc, hne, hpos⟩ :=
      encoded_lines (String.ofList (subject.toList.filter fun c => c.toNat ≥ 32 && c.toNat != 127))
    exact ⟨lines, he, fun line hm => Nat.le_trans (h73 line hm) (by omega), .inr h73, hc, hne, hpos⟩


/-! ### The line endings of the body

`crlf` is a function over the list of characters, so the statements below are about the actual function, with no
premise. They say nothing about what `base64` then makes of the text, or about what the relay does with it. -/

/-- One character of the output of `crlf`: an LF becomes CRLF, any other character stays. -/
private def expand (c : Char) : List Char := if c == '\n' then ['\r', '\n'] else [c]

private theorem expand_cr (l : List Char) (hl : ∀ c ∈ l, c ≠ '\r') (pre post : List Char)
    (h : l.flatMap expand = pre ++ '\r' :: post) : ∃ rest, post = '\n' :: rest := by
  induction l generalizing pre with
  | nil => cases pre <;> simp at h
  | cons a l ih =>
    have hl' : ∀ c ∈ l, c ≠ '\r' := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    rw [List.flatMap_cons] at h
    by_cases ha : a = '\n'
    · subst ha
      have he : expand '\n' = ['\r', '\n'] := rfl
      rw [he] at h
      match pre, h with
      | [], h => exact ⟨_, (List.cons.inj h).2.symm⟩
      | [_], h => exact absurd (List.cons.inj (List.cons.inj h).2).1 (by decide)
      | _ :: _ :: pre, h => exact ih hl' pre (List.cons.inj (List.cons.inj h).2).2
    · have he : expand a = [a] := by simp [expand, ha]
      rw [he] at h
      match pre, h with
      | [], h => exact absurd (List.cons.inj h).1 (hl a List.mem_cons_self)
      | _ :: pre, h => exact ih hl' pre (List.cons.inj h).2

private theorem expand_lf (l : List Char) (pre post : List Char)
    (h : l.flatMap expand = pre ++ '\n' :: post) : ∃ front, pre = front ++ ['\r'] := by
  induction l generalizing pre with
  | nil => cases pre <;> simp at h
  | cons a l ih =>
    rw [List.flatMap_cons] at h
    by_cases ha : a = '\n'
    · subst ha
      have he : expand '\n' = ['\r', '\n'] := rfl
      rw [he] at h
      match pre, h with
      | [], h => exact absurd (List.cons.inj h).1 (by decide)
      | [p], h => exact ⟨[], by rw [← (List.cons.inj h).1]; rfl⟩
      | p :: q :: pre, h =>
        obtain ⟨front, hf⟩ := ih pre (List.cons.inj (List.cons.inj h).2).2
        exact ⟨p :: q :: front, by rw [hf]; rfl⟩
    · have he : expand a = [a] := by simp [expand, ha]
      rw [he] at h
      match pre, h with
      | [], h => exact absurd (List.cons.inj h).1 ha
      | p :: pre, h =>
        obtain ⟨front, hf⟩ := ih pre (List.cons.inj h).2
        exact ⟨p :: front, by rw [hf]; rfl⟩

private theorem expand_filter (l : List Char) (hl : ∀ c ∈ l, c ≠ '\r') :
    (l.flatMap expand).filter (fun c => c != '\r') = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hl' : ∀ c ∈ l, c ≠ '\r' := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    have ha := hl a List.mem_cons_self
    rw [List.flatMap_cons, List.filter_append, ih hl']
    by_cases hn : a = '\n'
    · subst hn; rfl
    · simp [expand, hn, ha]

private theorem crlf_toList (s : String) :
    (crlf s).toList = (s.toList.filter fun c => c != '\r' && c != '\x00').flatMap expand := by
  simp only [crlf, String.toList_ofList]
  rfl

private theorem kept_ne_cr (s : String) :
    ∀ c ∈ s.toList.filter (fun c => c != '\r' && c != '\x00'), c ≠ '\r' := by
  intro c hc
  have := (List.mem_filter.mp hc).2
  simp at this
  exact this.1

/-- No bare CR in the output of the actual `crlf`, whatever the text is: wherever a CR stands, the next character is
    an LF. -/
theorem crlf_carriage_return (s : String) (pre post : List Char) (h : (crlf s).toList = pre ++ '\r' :: post) :
    ∃ rest, post = '\n' :: rest := by
  rw [crlf_toList] at h
  exact expand_cr _ (kept_ne_cr s) pre post h

/-- No bare LF in the output of the actual `crlf`, whatever the text is: wherever an LF stands, the character before
    it is a CR. -/
theorem crlf_line_feed (s : String) (pre post : List Char) (h : (crlf s).toList = pre ++ '\n' :: post) :
    ∃ front, pre = front ++ ['\r'] := by
  rw [crlf_toList] at h
  exact expand_lf _ pre post h

/-- What `crlf` keeps: taking every CR out of the output gives the text with every CR and every NUL taken out, in
    the same order. So the characters other than CR and NUL, the line feeds among them, are neither dropped, added
    nor reordered. -/
theorem crlf_content (s : String) :
    (crlf s).toList.filter (fun c => c != '\r') = s.toList.filter fun c => c != '\r' && c != '\x00' := by
  rw [crlf_toList]
  exact expand_filter _ (kept_ne_cr s)

/-- The output of the actual `crlf` holds no NUL. -/
theorem crlf_no_nul (s : String) : ∀ c ∈ (crlf s).toList, c ≠ '\x00' := by
  intro c hc h0
  have hm : c ∈ (crlf s).toList.filter (fun c => c != '\r') := List.mem_filter.mpr ⟨hc, by subst h0; decide⟩
  rw [crlf_content] at hm
  have := (List.mem_filter.mp hm).2
  subst h0
  simp at this


/-! ### The chunks of the subject, the base64 encoding read back, and the message as a whole

Statements about the actual `chunkByBytes`, `base64` and `message` that need no specification of the mail formats.
`base64Decode` is a definition used only in theorems (nyxis never decodes base64). -/

/-- A `for` loop over a list in `Id` whose body never stops early: a relation between the elements consumed so far and
    the state, kept by each iteration, holds of the whole list and the final state. -/
private theorem for_relation {α β : Type} (R : List α → β → Prop) (f : α → β → Id (ForInStep β))
    (step : ∀ a b pre, R pre b → ∃ b', f a b = pure (.yield b') ∧ R (pre ++ [a]) b') (l pre : List α) (b : β)
    (h : R pre b) : R (pre ++ l) (forIn (m := Id) l b f) := by
  induction l generalizing b pre with
  | nil => rw [List.append_nil]; exact h
  | cons a rest ih =>
    rw [List.forIn_cons]
    obtain ⟨b', hf, hp⟩ := step a b pre h
    rw [hf]
    have := ih (pre ++ [a]) b' hp
    rw [List.append_assoc] at this
    exact this

private theorem for_relation_nil {α β : Type} (R : List α → β → Prop) (f : α → β → Id (ForInStep β))
    (step : ∀ a b pre, R pre b → ∃ b', f a b = pure (.yield b') ∧ R (pre ++ [a]) b') (l : List α) (b : β)
    (h : R [] b) : R l (forIn (m := Id) l b f) := by
  have := for_relation R f step l [] b h
  rw [List.nil_append] at this
  exact this

/-- The chunks hold exactly the characters `s`, in order, and none is empty. -/
private def Joined (s : List Char) (chunks : List String) : Prop :=
  chunks.flatMap String.toList = s ∧ ∀ chunk ∈ chunks, chunk ≠ ""

/-- The chunks of the actual `chunkByBytes` join back to the string: their characters, in order, are the characters of
    `s` (nothing is dropped, added or reordered, whatever the two limits are), and no chunk is empty. The sizes of the
    chunks are `chunkByBytes_sizes`. -/
theorem chunkByBytes_join (s : String) (first rest : Nat) :
    (chunkByBytes s first rest).flatMap String.toList = s.toList ∧
      ∀ chunk ∈ chunkByBytes s first rest, chunk ≠ "" := by
  show Joined s.toList (chunkByBytes s first rest)
  unfold chunkByBytes
  simp only [Id.run]
  have fin : ∀ r : Array String × String × Nat,
      (r.1.toList.flatMap String.toList ++ r.2.1.toList = s.toList ∧ ∀ chunk ∈ r.1.toList, chunk ≠ "") →
      Joined s.toList
        (if (!r.2.1.isEmpty) = true then pure (r.1.push r.2.1).toList else pure r.1.toList : Id (List String)) := by
    rintro ⟨done, cur, size⟩ ⟨hj, hne⟩
    have hj : done.toList.flatMap String.toList ++ cur.toList = s.toList := hj
    have hne : ∀ chunk ∈ done.toList, chunk ≠ "" := hne
    show Joined s.toList (if (!cur.isEmpty) = true then pure (done.push cur).toList else pure done.toList : Id _)
    split
    · rename_i hc
      refine ⟨?_, ?_⟩
      · show (done.push cur).toList.flatMap String.toList = s.toList
        simpa [List.flatMap_append] using hj
      · intro chunk hm
        have hm : chunk ∈ (done.push cur).toList := hm
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact hne chunk hm
        · subst hm
          intro he
          subst he
          simp at hc
    · rename_i hc
      have he : cur = "" := by simpa using hc
      subst he
      refine ⟨?_, hne⟩
      show done.toList.flatMap String.toList = s.toList
      simpa using hj
  refine fin _ (for_relation_nil (fun (pre : List Char) (st : Array String × String × Nat) =>
    st.1.toList.flatMap String.toList ++ st.2.1.toList = pre ∧ ∀ chunk ∈ st.1.toList, chunk ≠ "") _ ?_ s.toList
    (#[], "", 0) ⟨by simp, by simp⟩)
  · rintro c ⟨done, cur, size⟩ pre ⟨hj, hne⟩
    have hj : done.toList.flatMap String.toList ++ cur.toList = pre := hj
    have hne : ∀ chunk ∈ done.toList, chunk ≠ "" := hne
    by_cases hc : (decide (size + c.utf8Size > if done.isEmpty = true then first else rest) && !cur.isEmpty) = true
    · simp only [hc, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_⟩
      · show (done.push cur).toList.flatMap String.toList ++ ("".push c).toList = pre ++ [c]
        rw [← hj]
        simp [List.flatMap_append]
      · intro chunk hm
        have hm : chunk ∈ (done.push cur).toList := hm
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact hne chunk hm
        · subst hm
          intro he
          subst he
          simp at hc
    · simp only [hc]
      refine ⟨_, rfl, ?_, hne⟩
      show done.toList.flatMap String.toList ++ (cur.push c).toList = pre ++ [c]
      rw [← hj]
      simp

/-- The value of a base64 character: its position in the alphabet; `=` (and any character outside the alphabet)
    counts as 0. -/
def base64Value (c : Char) : Nat := base64Alphabet.idxOf c % 64

/-- A base64 decoder over groups of four characters (RFC 4648 §4): a group gives three bytes, two when its last
    character is `=`, and one when its third character is `=`. Characters after the last whole group are ignored. Used
    only to state `base64_decode`. -/
def base64Decode : List Char → List UInt8
  | a :: b :: c :: d :: rest =>
    let n := base64Value a * 262144 + base64Value b * 4096 + base64Value c * 64 + base64Value d
    (if c = '=' then [UInt8.ofNat (n / 65536)]
      else if d = '=' then [UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256 % 256)]
      else [UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]) ++ base64Decode rest
  | _ => []

private theorem base64Decode_append : ∀ (l m : List Char), l.length % 4 = 0 →
    base64Decode (l ++ m) = base64Decode l ++ base64Decode m
  | [], m, _ => by simp [base64Decode]
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
  | [_, _, _], _, h => by simp at h
  | a :: b :: c :: d :: rest, m, h => by
    have := base64Decode_append rest m (by simp at h; omega)
    simp [base64Decode, this]

private theorem base64Value_at : ∀ k : Fin 64,
    base64Value ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray.getD k.val 'A')
      = k.val ∧
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray.getD k.val 'A' ≠ '=' := by
  set_option maxRecDepth 100000 in decide


private theorem base64Value_pad : base64Value '=' = 0 := by
  set_option maxRecDepth 100000 in decide

/-- The four characters `base64` emits for a group of three, two or one bytes decode to those bytes. `at_` is the
    table lookup of `base64`. -/
private theorem base64Decode_group (at_ : Nat → Char)
    (hat : ∀ k, k < 64 → base64Value (at_ k) = k ∧ at_ k ≠ '=') (a b c : UInt8) (n : Nat) :
    (n = a.toNat * 65536 + b.toNat * 256 + c.toNat →
      base64Decode [at_ (n / 262144 % 64), at_ (n / 4096 % 64), at_ (n / 64 % 64), at_ (n % 64)] = [a, b, c]) ∧
    (n = a.toNat * 65536 + b.toNat * 256 →
      base64Decode [at_ (n / 262144 % 64), at_ (n / 4096 % 64), at_ (n / 64 % 64), '='] = [a, b]) ∧
    (n = a.toNat * 65536 →
      base64Decode [at_ (n / 262144 % 64), at_ (n / 4096 % 64), '=', '='] = [a]) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  obtain ⟨v1, _⟩ := hat (n / 262144 % 64) (Nat.mod_lt _ (by omega))
  obtain ⟨v2, _⟩ := hat (n / 4096 % 64) (Nat.mod_lt _ (by omega))
  obtain ⟨v3, e3⟩ := hat (n / 64 % 64) (Nat.mod_lt _ (by omega))
  obtain ⟨v4, e4⟩ := hat (n % 64) (Nat.mod_lt _ (by omega))
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · simp only [base64Decode, v1, v2, v3, v4, e3, e4, ↓reduceIte, List.append_nil]
    have e1 : (n / 262144 % 64 * 262144 + n / 4096 % 64 * 4096 + n / 64 % 64 * 64 + n % 64) = n := by omega
    rw [e1]
    have h1 : n / 65536 = a.toNat := by omega
    have h2 : n / 256 % 256 = b.toNat := by omega
    have h3 : n % 256 = c.toNat := by omega
    rw [h1, h2, h3]
    simp
  · simp only [base64Decode, v1, v2, v3, base64Value_pad, e3, ↓reduceIte, List.append_nil]
    have h1 : (n / 262144 % 64 * 262144 + n / 4096 % 64 * 4096 + n / 64 % 64 * 64 + 0) / 65536 = a.toNat := by omega
    have h2 : (n / 262144 % 64 * 262144 + n / 4096 % 64 * 4096 + n / 64 % 64 * 64 + 0) / 256 % 256 = b.toNat := by
      omega
    rw [h1, h2]
    simp
  · simp only [base64Decode, v1, v2, base64Value_pad, ↓reduceIte, List.append_nil]
    have h1 : (n / 262144 % 64 * 262144 + n / 4096 % 64 * 4096 + 0 * 64 + 0) / 65536 = a.toNat := by omega
    rw [h1]
    simp

private theorem byteArray_get! (bytes : ByteArray) (j : Nat) (h : j < bytes.data.toList.length) :
    bytes.get! j = bytes.data.toList[j] := by
  obtain ⟨data⟩ := bytes
  show data[j]! = data.toList[j]
  have h' : j < data.size := by simpa using h
  rw [getElem!_pos data j h']
  simp

/-- One iteration of the loop of `base64`, read back: after the four characters for the bytes at `i`, `i + 1` and
    `i + 2` are pushed, the output without its CRs and LFs decodes to the first `i + 3` bytes. -/
private theorem base64Decode_push (bytes : ByteArray) (pre : String) (i : Nat) (at_ : Nat → Char)
    (hat : ∀ k, k < 64 → base64Value (at_ k) = k ∧ at_ k ≠ '=') (hchar : ∀ k, Base64Char (at_ k))
    (hi : i < bytes.size)
    (hd : base64Decode (pre.toList.filter fun c => c != '\r' && c != '\n') = bytes.data.toList.take i)
    (hl : (pre.toList.filter fun c => c != '\r' && c != '\n').length % 4 = 0)
    (n : Nat) (hn : n = (bytes.get! i).toNat * 65536 +
      (if i + 1 < bytes.size then bytes.get! (i + 1) else 0).toNat * 256 +
      (if i + 2 < bytes.size then bytes.get! (i + 2) else 0).toNat)
    (out : String)
    (ho : out = (((pre.push (at_ (n / 262144 % 64))).push (at_ (n / 4096 % 64))).push
      (if i + 1 < bytes.size then at_ (n / 64 % 64) else '=')).push (if i + 2 < bytes.size then at_ (n % 64) else '=')) :
    base64Decode (out.toList.filter fun c => c != '\r' && c != '\n') = bytes.data.toList.take (i + 3) ∧
      (out.toList.filter fun c => c != '\r' && c != '\n').length % 4 = 0 := by
  have keep : ∀ c, Base64Char c → (c != '\r' && c != '\n') = true := by
    intro c h
    have := h.no_line_break
    simp [this.1, this.2]
  have hpad : ∀ (p : Prop) [Decidable p] (k : Nat), Base64Char (if p then at_ k else '=') := by
    intro p _ k
    split
    · exact hchar k
    · exact .inr rfl
  have hsize : bytes.data.toList.length = bytes.size := Array.length_toList
  have hf : (out.toList.filter fun c => c != '\r' && c != '\n') =
      (pre.toList.filter fun c => c != '\r' && c != '\n') ++ [at_ (n / 262144 % 64), at_ (n / 4096 % 64),
        if i + 1 < bytes.size then at_ (n / 64 % 64) else '=', if i + 2 < bytes.size then at_ (n % 64) else '='] := by
    rw [ho]
    simp only [String.toList_push, List.filter_append, List.filter_cons, List.filter_nil, keep _ (hchar _),
      keep _ (hpad _ _), ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  rw [hf]
  refine ⟨?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
  rw [base64Decode_append _ _ hl, hd, List.take_add]
  congr 1
  have hi' : i < bytes.data.toList.length := by omega
  have z : (0 : UInt8).toNat = 0 := rfl
  rw [byteArray_get! _ _ hi'] at hn
  by_cases h1 : i + 1 < bytes.size
  · have h1' : i + 1 < bytes.data.toList.length := by omega
    by_cases h2 : i + 2 < bytes.size
    · have h2' : i + 2 < bytes.data.toList.length := by omega
      simp only [h1, h2, ↓reduceIte] at hn ⊢
      rw [byteArray_get! _ _ h1', byteArray_get! _ _ h2'] at hn
      rw [(base64Decode_group at_ hat _ _ _ n).1 hn, List.drop_eq_getElem_cons hi',
        List.drop_eq_getElem_cons h1', List.drop_eq_getElem_cons h2']
      simp
    · simp only [h1, h2, ↓reduceIte] at hn ⊢
      rw [byteArray_get! _ _ h1', z] at hn
      rw [(base64Decode_group at_ hat bytes.data.toList[i] bytes.data.toList[i + 1] 0 n).2.1 (by rw [hn, Nat.add_zero]), List.drop_eq_getElem_cons hi',
        List.drop_eq_getElem_cons h1', List.drop_eq_nil_of_le (by omega)]
      simp
  · have h2 : ¬ i + 2 < bytes.size := by omega
    simp only [h1, h2, ↓reduceIte] at hn ⊢
    rw [z] at hn
    rw [(base64Decode_group at_ hat bytes.data.toList[i] 0 0 n).2.2
      (by rw [hn, Nat.zero_mul, Nat.add_zero]), List.drop_eq_getElem_cons hi',
      List.drop_eq_nil_of_le (by omega)]
    simp

/-- The actual `base64` is undone by `base64Decode`: for every byte array and every `wrap`, the output with its CRs and
    LFs removed (the folding of a positive `wrap`) decodes to exactly the bytes encoded. So the encoding loses nothing:
    two different byte arrays never get the same output. This is a round trip inside Lean, against the decoder defined
    above; that the decoder is the one of RFC 4648, and what a mail program makes of the text, are not stated. -/
theorem base64_decode (bytes : ByteArray) (wrap : Nat) :
    base64Decode ((base64 bytes wrap).toList.filter fun c => c != '\r' && c != '\n') = bytes.data.toList := by
  unfold base64
  simp only [Id.run]
  show base64Decode ((forIn (m := Id) Lean.Loop.mk ("", 0, 0) _).1.toList.filter _) = _
  refine loop_result (fun s : String × Nat × Nat =>
      base64Decode (s.1.toList.filter fun c => c != '\r' && c != '\n') = bytes.data.toList.take s.2.1 ∧
      (s.1.toList.filter fun c => c != '\r' && c != '\n').length % 4 = 0)
    (fun s => base64Decode (s.1.toList.filter fun c => c != '\r' && c != '\n') = bytes.data.toList)
    (fun s => bytes.size - s.2.1) _ ?_ ("", 0, 0) ⟨by simp [base64Decode], by simp⟩
  rintro ⟨out, i, column⟩ ⟨hd, hl⟩
  have hd : base64Decode (out.toList.filter fun c => c != '\r' && c != '\n') = bytes.data.toList.take i := hd
  have hl : (out.toList.filter fun c => c != '\r' && c != '\n').length % 4 = 0 := hl
  have hat : ∀ k, k < 64 → base64Value
      ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray.getD k 'A') = k ∧
      "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray.getD k 'A' ≠ '=' :=
    fun k hk => base64Value_at ⟨k, hk⟩
  by_cases hi : i < bytes.size
  · right
    by_cases hb : (decide (wrap > 0) && decide (column ≥ wrap)) = true
    · simp only [hi, hb, ↓reduceIte]
      refine ⟨_, rfl, ?_, by show bytes.size - (i + 3) < bytes.size - i; omega⟩
      exact base64Decode_push bytes (out ++ "\r\n") i _ hat base64Char_at hi (by simpa using hd) (by simpa using hl)
        _ rfl _ rfl
    · simp only [hi, hb, ↓reduceIte]
      refine ⟨_, rfl, ?_, by show bytes.size - (i + 3) < bytes.size - i; omega⟩
      exact base64Decode_push bytes out i _ hat base64Char_at hi hd hl _ rfl _ rfl
  · left
    simp only [hi, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    show base64Decode (out.toList.filter fun c => c != '\r' && c != '\n') = bytes.data.toList
    rw [hd, List.take_of_length_le]
    have : bytes.data.toList.length = bytes.size := Array.length_toList
    omega

/-- The actual `message` as a whole, when the sender and the recipient are checked addresses (`send` checks both
    before it builds the message): a header block of lines joined by CRLF, then one empty line, then the base64 body
    and a final CRLF. No header line holds a CR or an LF and none is empty, so the first empty line of the message is
    the one that ends the header block, whatever the subject and the body are. The header lines are `From:`, `To:`,
    the lines of `subjectField` (`subjectField_lines`) and the three fixed MIME lines, in that order. The lines of the
    body are `base64_lines`, and the body decodes to the UTF-8 bytes of the text `crlf` made with a CRLF appended (`base64_decode`). Nothing is said about
    how a relay or a mail program reads these lines. -/
theorem message_lines (config : Config) (recipient subject body : String)
    (hs : validAddress config.sender = true) (hr : validAddress recipient = true) :
    ∃ header : List String,
      message config recipient subject body =
        "\r\n".intercalate header ++ "\r\n" ++ "\r\n" ++ base64 (crlf body ++ "\r\n").toUTF8 (wrap := 76) ++ "\r\n" ∧
      (∃ subjectLines, header = ["From: " ++ config.sender, "To: " ++ recipient] ++ subjectLines ++
          ["MIME-Version: 1.0", "Content-Type: text/plain; charset=utf-8", "Content-Transfer-Encoding: base64"] ∧
        subjectField subject = "\r\n".intercalate subjectLines) ∧
      (∀ line ∈ header, ∀ c ∈ line.toList, c ≠ '\r' ∧ c ≠ '\n') ∧ ∀ line ∈ header, line ≠ "" := by
  obtain ⟨sl, hsl, _, _, hcs, hne, hpos⟩ := subjectField_lines subject
  refine ⟨["From: " ++ config.sender, "To: " ++ recipient] ++ sl ++
    ["MIME-Version: 1.0", "Content-Type: text/plain; charset=utf-8", "Content-Transfer-Encoding: base64"], ?_,
    ⟨sl, rfl, hsl⟩, ?_, ?_⟩
  · unfold message
    rw [hsl]
    cases sl with
    | nil => exact absurd rfl hne
    | cons l ls =>
      rw [String.intercalate_append_of_ne_nil (by simp) (by simp),
        String.intercalate_append_of_ne_nil (by simp) (by simp)]
      simp only [String.intercalate_cons_cons, String.intercalate_singleton,
        show "MIME-Version: 1.0\r\n" = "MIME-Version: 1.0" ++ "\r\n" from by decide,
        show "Content-Type: text/plain; charset=utf-8\r\n" = "Content-Type: text/plain; charset=utf-8" ++ "\r\n" from
          by decide,
        show "Content-Transfer-Encoding: base64\r\n" = "Content-Transfer-Encoding: base64" ++ "\r\n" from by decide,
        String.append_assoc]
  · intro line hm c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((rfl | rfl) | hm) | (rfl | rfl | rfl)
    · rw [String.toList_append, List.mem_append] at hc
      rcases hc with hc | hc
      · revert c; decide
      · have := validAddress_no_line_break _ hs
        constructor <;> rintro rfl
        · exact this.1 hc
        · exact this.2 hc
    · rw [String.toList_append, List.mem_append] at hc
      rcases hc with hc | hc
      · revert c; decide
      · have := validAddress_no_line_break _ hr
        constructor <;> rintro rfl
        · exact this.1 hc
        · exact this.2 hc
    · exact hcs line hm c hc
    · revert c; decide
    · revert c; decide
    · revert c; decide
  · intro line hm he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((rfl | rfl) | hm) | (rfl | rfl | rfl)
    · have := congrArg String.length he; simp at this
    · have := congrArg String.length he; simp at this
    · have := hpos line hm; rw [he] at this; simp at this
    · revert he; decide
    · revert he; decide
    · revert he; decide

/-! ### The subject field read back

One statement that joins `subjectField_words`, `chunkByBytes_join` and `base64_decode`: the text the actual
`subjectField` writes is either the cleaned subject itself or, read by the reader defined here, the UTF-8 bytes of the
cleaned subject. `foldSplit`, `foldedLines`, `encodedWordBytes`, `wordsBytes` and `encodedWordsBytes` are definitions
used only in theorems (nyxis never reads a subject field). -/

/-- The subject with its control characters removed (everything below U+0020, and U+007F): the string the actual
    `subjectField` works on (`subjectField_eq`). -/
def cleanSubject (subject : String) : String :=
  String.ofList (subject.toList.filter fun c => c.toNat ≥ 32 && c.toNat != 127)

/-- The test by which the actual `subjectField` uses a cleaned subject as is (`subjectField_eq`). -/
def usedAsIs (cleaned : String) : Bool :=
  cleaned.toList.all (·.toNat < 128) && cleaned.length + 9 ≤ 78 && (cleaned.splitOn "=?").length == 1

/-- The actual `subjectField`, with its cleaned subject and its test named. -/
theorem subjectField_eq (subject : String) :
    subjectField subject =
      if usedAsIs (cleanSubject subject) = true then "Subject: " ++ cleanSubject subject
      else "Subject: " ++ "\r\n ".intercalate ((chunkByBytes (cleanSubject subject) 39 45).map fun chunk =>
        "=?UTF-8?B?" ++ base64 chunk.toUTF8 ++ "?=") := rfl

/-- The line lengths of the encoded-word form. When the test `usedAsIs` refuses the cleaned subject, the output of the
    actual `subjectField` is lines joined by CRLF, every line at most 73 characters (within the 76 of RFC 2047 §2), no
    line holding a CR or an LF, at least one line and none empty. The premise is only the value of the test on this
    subject. Nothing is said about what the words decode to (`subjectField_read`). -/
theorem subjectField_encoded_lines (subject : String) (h : usedAsIs (cleanSubject subject) = false) :
    ∃ lines : List String, subjectField subject = "\r\n".intercalate lines ∧
      (∀ line ∈ lines, line.length ≤ 73) ∧
      (∀ line ∈ lines, ∀ c ∈ line.toList, c ≠ '\r' ∧ c ≠ '\n') ∧
      lines ≠ [] ∧ ∀ line ∈ lines, 0 < line.length := by
  rw [subjectField_eq]
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  exact encoded_lines (cleanSubject subject)

/-- Take a text apart at the folding separator (CR, LF, one space): the characters before the first separator, and the
    parts between the later ones. -/
def foldSplit : List Char → List Char × List (List Char)
  | [] => ([], [])
  | '\r' :: '\n' :: ' ' :: rest => ([], (foldSplit rest).1 :: (foldSplit rest).2)
  | c :: rest => (c :: (foldSplit rest).1, (foldSplit rest).2)

/-- The parts of a text between its folding separators (one part when there is no separator). -/
def foldedLines (text : List Char) : List (List Char) := (foldSplit text).1 :: (foldSplit text).2

/-- The bytes of one encoded-word `=?UTF-8?B?…?=`: `base64Decode` of what stands between the fixed 10 characters and
    the final `?=`. A part of any other form has no reading. -/
def encodedWordBytes (word : List Char) : Option (List UInt8) :=
  if word.take 10 = "=?UTF-8?B?".toList ∧ word.drop (word.length - 2) = "?=".toList ∧ 12 ≤ word.length then
    some (base64Decode ((word.drop 10).take (word.length - 12)))
  else none

/-- The bytes of a list of encoded-words, one after another; no reading if one of them has none. -/
def wordsBytes : List (List Char) → Option (List UInt8)
  | [] => some []
  | word :: rest =>
    match encodedWordBytes word, wordsBytes rest with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- Read a folded sequence of encoded-words: take the text apart at the folding separators and read each part as one
    encoded-word. -/
def encodedWordsBytes (text : List Char) : Option (List UInt8) := wordsBytes (foldedLines text)

private theorem foldSplit_append (w tail : List Char) (h : '\r' ∉ w) :
    foldSplit (w ++ tail) = (w ++ (foldSplit tail).1, (foldSplit tail).2) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc : ¬'\r' = c := fun e => h (e ▸ List.mem_cons_self)
    have hw : '\r' ∉ w := fun m => h (List.mem_cons_of_mem _ m)
    rw [List.cons_append, foldSplit.eq_def]
    split
    · rename_i e; cases e
    · rename_i e; injection e with e _; exact absurd e.symm hc
    · rename_i e; injection e with e1 e2; subst e1; subst e2; rw [ih hw]; rfl

private theorem foldedLines_intercalate (w : String) (ws : List String)
    (h : ∀ word ∈ w :: ws, '\r' ∉ word.toList) :
    foldedLines ("\r\n ".intercalate (w :: ws)).toList = (w :: ws).map String.toList := by
  induction ws generalizing w with
  | nil =>
    have := foldSplit_append w.toList [] (h w List.mem_cons_self)
    rw [List.append_nil] at this
    simp only [String.intercalate_singleton, foldedLines, this, List.map, foldSplit, List.append_nil]
  | cons w' ws ih =>
    have ih := ih w' fun word m => h word (List.mem_cons_of_mem _ m)
    have e : ("\r\n ".intercalate (w :: w' :: ws)).toList =
        w.toList ++ ('\r' :: '\n' :: ' ' :: ("\r\n ".intercalate (w' :: ws)).toList) := by
      simp [String.intercalate_cons_cons]
    rw [e]
    unfold foldedLines at ih ⊢
    rw [foldSplit_append _ _ (h w List.mem_cons_self), foldSplit]
    simp only [List.append_nil, ih, List.map]

private theorem foldedLines_words (words : List String) (hne : words ≠ [])
    (h : ∀ word ∈ words, '\r' ∉ word.toList) :
    foldedLines ("\r\n ".intercalate words).toList = words.map String.toList := by
  cases words with
  | nil => exact absurd rfl hne
  | cons w ws => exact foldedLines_intercalate w ws h

/-- The UTF-8 bytes of the joined strings are the bytes of each, one after another. -/
private theorem join_bytes (chunks : List String) :
    (String.join chunks).toUTF8.data.toList = chunks.flatMap fun chunk => chunk.toUTF8.data.toList := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simpa [String.join_cons] using ih

private theorem encodedWordBytes_word (bytes : ByteArray) :
    encodedWordBytes ("=?UTF-8?B?" ++ base64 bytes ++ "?=").toList = some bytes.data.toList := by
  have hb : (base64 bytes).toList.filter (fun c => c != '\r' && c != '\n') = (base64 bytes).toList := by
    rw [List.filter_eq_self]
    intro c hc
    have := (base64_chars bytes c hc).no_line_break
    simp [this.1, this.2]
  have hd := base64_decode bytes 0
  rw [hb] at hd
  have e : ("=?UTF-8?B?" ++ base64 bytes ++ "?=").toList =
      "=?UTF-8?B?".toList ++ ((base64 bytes).toList ++ "?=".toList) := by
    simp [String.toList_append]
  have l10 : "=?UTF-8?B?".toList.length = 10 := by decide
  have l2 : "?=".toList.length = 2 := by decide
  rw [e]
  unfold encodedWordBytes
  have h1 : ("=?UTF-8?B?".toList ++ ((base64 bytes).toList ++ "?=".toList)).take 10 = "=?UTF-8?B?".toList :=
    List.take_left' l10
  have hl : ("=?UTF-8?B?".toList ++ ((base64 bytes).toList ++ "?=".toList)).length =
      (base64 bytes).toList.length + 12 := by
    simp only [List.length_append, l10, l2]; omega
  have h2 : ("=?UTF-8?B?".toList ++ ((base64 bytes).toList ++ "?=".toList)).drop
      (("=?UTF-8?B?".toList ++ ((base64 bytes).toList ++ "?=".toList)).length - 2) = "?=".toList := by
    rw [← List.append_assoc]
    exact List.drop_left' (by simp only [List.length_append, l10, l2]; omega)
  have h3 : (("=?UTF-8?B?".toList ++ ((base64 bytes).toList ++ "?=".toList)).drop 10).take
      (("=?UTF-8?B?".toList ++ ((base64 bytes).toList ++ "?=".toList)).length - 12) = (base64 bytes).toList := by
    rw [List.drop_left' l10]
    exact List.take_left' (by rw [hl]; omega)
  have h4 : 12 ≤ ("=?UTF-8?B?".toList ++ ((base64 bytes).toList ++ "?=".toList)).length := by rw [hl]; omega
  simp only [h1, h2, h4, and_self, ↓reduceIte, h3, hd]

private theorem wordsBytes_words (chunks : List String) :
    wordsBytes (chunks.map fun chunk => ("=?UTF-8?B?" ++ base64 chunk.toUTF8 ++ "?=").toList) =
      some (chunks.flatMap fun chunk => chunk.toUTF8.data.toList) := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, wordsBytes, encodedWordBytes_word, ih, List.flatMap_cons]

/-- A cleaned subject that is empty is used as is. -/
private theorem usedAsIs_empty : usedAsIs "" = true := by
  have atEnd : String.Pos.Raw.atEnd "" 0 = true := by decide
  have split : ("".splitOnAux "=?" 0 0 0 []).length = 1 := by
    rw [String.splitOnAux, atEnd]
    simp
  simp [usedAsIs, String.splitOn, split]

/-- The subject field read back. The actual `subjectField` writes `Subject: ` and then either the cleaned subject
    itself (when the test `usedAsIs` holds of it) or a text that `encodedWordsBytes` reads to exactly the UTF-8 bytes
    of the cleaned subject: taken apart at the folding separators, every part is one `=?UTF-8?B?…?=` word, and the
    base64 of the words decodes, in order, to those bytes. So the field loses nothing of the cleaned subject and adds
    nothing to it. The reader is the one defined in this file; that a mail program reads an encoded-word this way
    (RFC 2047), and what it does with a subject used as is, are not stated. -/
theorem subjectField_read (subject : String) :
    (usedAsIs (cleanSubject subject) = true → subjectField subject = "Subject: " ++ cleanSubject subject) ∧
    (usedAsIs (cleanSubject subject) = false → ∃ text : String, subjectField subject = "Subject: " ++ text ∧
      encodedWordsBytes text.toList = some (cleanSubject subject).toUTF8.data.toList) := by
  rw [subjectField_eq]
  refine ⟨fun h => by simp only [h, ↓reduceIte], fun h => ?_⟩
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hj, _⟩ := chunkByBytes_join (cleanSubject subject) 39 45
  have hs : cleanSubject subject = String.join (chunkByBytes (cleanSubject subject) 39 45) := by
    apply String.ext
    rw [String.toList_join, ← hj, List.flatMap_def]
  cases hc : chunkByBytes (cleanSubject subject) 39 45 with
  | nil =>
    rw [hc] at hs
    rw [hs] at h
    exact absurd h (by rw [show String.join [] = "" from rfl, usedAsIs_empty]; decide)
  | cons c cs =>
    have hl : ∀ word ∈ (c :: cs).map (fun chunk => "=?UTF-8?B?" ++ base64 chunk.toUTF8 ++ "?="),
        '\r' ∉ word.toList := by
      intro word hw hm
      obtain ⟨chunk, _, rfl⟩ := List.mem_map.mp hw
      simp only [String.toList_append, List.mem_append] at hm
      rcases hm with (hm | hm) | hm
      · revert hm; decide
      · exact (base64_chars _ _ hm).no_line_break.1 rfl
      · revert hm; decide
    unfold encodedWordsBytes
    rw [foldedLines_words _ (by simp) hl, List.map_map]
    have := wordsBytes_words (c :: cs)
    rw [hs, hc, join_bytes]
    exact this

/-! ### Which subjects are used as is

The test `usedAsIs` counts the pieces `String.splitOn` cuts the cleaned subject into at `=?`. `usedAsIs_iff` reads the
test on the list of characters, by induction along the scan of `String.splitOnAux` (a definition by well-founded
recursion over byte positions; for the separator `=?`, two characters of one byte each, every position the scan reaches
from the start is a character boundary). -/

/-- `String.splitOnAux` returns at least one piece more than it was given. -/
private theorem splitOnAux_length (s sep : String) (b i j : String.Pos.Raw) (r : List String) :
    r.length + 1 ≤ (s.splitOnAux sep b i j r).length := by
  fun_induction String.splitOnAux s sep b i j r with
  | case1 b i j r h =>
    show r.length + 1 ≤ (String.Pos.Raw.extract s b i :: r).reverse.length
    simp
  | case2 b i j r h1 h2 i' j' h3 ih => simp only [List.length_cons] at ih; omega
  | case3 b i j r h1 h2 i' j' h3 ih => exact ih
  | case4 b i j r h1 h2 ih => exact ih

private theorem get0 : (0 : String.Pos.Raw).get "=?" = '=' := by decide
private theorem next0 : (0 : String.Pos.Raw).next "=?" = ⟨1⟩ := by decide
private theorem get1 : (⟨1⟩ : String.Pos.Raw).get "=?" = '?' := by decide
private theorem next1 : (⟨1⟩ : String.Pos.Raw).next "=?" = ⟨2⟩ := by decide
private theorem atEnd1 : (⟨1⟩ : String.Pos.Raw).atEnd "=?" = false := by decide
private theorem atEnd2 : (⟨2⟩ : String.Pos.Raw).atEnd "=?" = true := by decide

private theorem atEnd_cons (l : List Char) (c : Char) (m : List Char) :
    String.Pos.Raw.atEnd (String.ofList (l ++ c :: m)) ⟨String.utf8Len l⟩ = false := by
  cases h : String.Pos.Raw.atEnd (String.ofList (l ++ c :: m)) ⟨String.utf8Len l⟩ with
  | false => rfl
  | true => exact absurd ((String.atEnd_of_valid l (c :: m)).mp h) (by simp)

private theorem atEnd_nil (l : List Char) :
    String.Pos.Raw.atEnd (String.ofList l) ⟨String.utf8Len l⟩ = true := by
  have := (String.atEnd_of_valid l []).mpr rfl
  rwa [List.append_nil] at this

private theorem get_cons (l : List Char) (c : Char) (m : List Char) :
    String.Pos.Raw.get (String.ofList (l ++ c :: m)) ⟨String.utf8Len l⟩ = c :=
  String.get_of_valid l (c :: m)

private theorem next_cons (l : List Char) (c : Char) (m : List Char) :
    String.Pos.Raw.next (String.ofList (l ++ c :: m)) ⟨String.utf8Len l⟩ = ⟨String.utf8Len (l ++ [c])⟩ := by
  rw [String.next_of_valid]; simp

/-- The scan of `String.splitOnAux` for the separator `=?`, at a character boundary with nothing of the separator
    matched yet: it adds exactly one piece when no `=?` is ahead, and at least two when one is. -/
private theorem splitOnAux_scan (m : List Char) : ∀ (l : List Char) (b : String.Pos.Raw) (r : List String),
    (¬ ['=', '?'] <:+: m →
      ((String.ofList (l ++ m)).splitOnAux "=?" b ⟨String.utf8Len l⟩ 0 r).length = r.length + 1) ∧
    (['=', '?'] <:+: m →
      r.length + 2 ≤ ((String.ofList (l ++ m)).splitOnAux "=?" b ⟨String.utf8Len l⟩ 0 r).length) := by
  induction m with
  | nil =>
    intro l b r
    rw [List.append_nil, String.splitOnAux, atEnd_nil]
    simp
  | cons c m ih =>
    intro l b r
    have step : (l ++ [c]) ++ m = l ++ c :: m := by simp
    rw [String.splitOnAux, atEnd_cons, get_cons, get0, next_cons, next0]
    simp only [Bool.false_eq_true, ↓reduceIte, atEnd1]
    by_cases hc : c = '='
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte]
      cases m with
      | nil =>
        rw [String.splitOnAux, ← step, List.append_nil, atEnd_nil]
        simp
        decide
      | cons d m =>
        have step2 : (l ++ ['=']) ++ d :: m = l ++ '=' :: d :: m := by simp
        rw [String.splitOnAux, ← step2, atEnd_cons, get_cons, get1, next_cons, next1]
        simp only [Bool.false_eq_true, ↓reduceIte, atEnd2]
        by_cases hd : d = '?'
        · subst hd
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨fun h => absurd ⟨[], m, rfl⟩ h, fun _ => ?_⟩
          have := splitOnAux_length (String.ofList (l ++ ['='] ++ '?' :: m)) "=?"
            ⟨String.utf8Len (l ++ ['='] ++ ['?'])⟩ ⟨String.utf8Len (l ++ ['='] ++ ['?'])⟩ 0
            (String.Pos.Raw.extract (String.ofList (l ++ ['='] ++ '?' :: m)) b
              (String.Pos.Raw.unoffsetBy ⟨String.utf8Len (l ++ ['='] ++ ['?'])⟩ ⟨2⟩) :: r)
          simp only [List.length_cons] at this
          omega
        · have hne : (d == '?') = false := by simpa using hd
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have back : (String.Pos.Raw.unoffsetBy ⟨String.utf8Len (l ++ ['='])⟩ ⟨1⟩).next
              (String.ofList (l ++ ['='] ++ d :: m)) = ⟨String.utf8Len (l ++ ['='])⟩ := by
            have e : String.Pos.Raw.unoffsetBy ⟨String.utf8Len (l ++ ['='])⟩ ⟨1⟩ = ⟨String.utf8Len l⟩ := by
              have one : '='.utf8Size = 1 := by decide
              simp [String.Pos.Raw.unoffsetBy, one]
            rw [e, step2, next_cons]
          rw [back]
          have := ih (l ++ ['=']) b r
          have inf : ['=', '?'] <:+: '=' :: d :: m ↔ ['=', '?'] <:+: d :: m := by
            rw [List.infix_cons_iff]
            constructor
            · rintro (h | h)
              · have := List.cons_prefix_cons.mp h
                exact absurd (List.cons_prefix_cons.mp this.2).1.symm hd
              · exact h
            · exact .inr
          rw [inf]
          exact this
    · have hne : (c == '=') = false := by simpa using hc
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have back : (String.Pos.Raw.unoffsetBy ⟨String.utf8Len l⟩ 0).next
          (String.ofList (l ++ c :: m)) = ⟨String.utf8Len (l ++ [c])⟩ := by
        have e : String.Pos.Raw.unoffsetBy ⟨String.utf8Len l⟩ 0 = ⟨String.utf8Len l⟩ := rfl
        rw [e, next_cons]
      rw [back, ← step]
      have := ih (l ++ [c]) b r
      have inf : ['=', '?'] <:+: c :: m ↔ ['=', '?'] <:+: m := by
        rw [List.infix_cons_iff]
        constructor
        · rintro (h | h)
          · exact absurd (List.cons_prefix_cons.mp h).1.symm hc
          · exact h
        · exact .inr
      rw [inf]
      exact this

/-- Which cleaned subjects the actual `subjectField` uses as is: exactly those whose characters are all below U+0080,
    that have at most 69 characters, and in which no `=` is directly followed by `?`. The third part is the count of
    the pieces of `String.splitOn` in the test, read on the list of characters. What a mail program makes of such a
    subject is not stated. -/
theorem usedAsIs_iff (cleaned : String) :
    usedAsIs cleaned = true ↔
      (∀ c ∈ cleaned.toList, c.toNat < 128) ∧ cleaned.length ≤ 69 ∧ ¬ ['=', '?'] <:+: cleaned.toList := by
  have scan := splitOnAux_scan cleaned.toList [] 0 []
  simp only [List.nil_append, String.ofList_toList, List.length_nil, Nat.zero_add] at scan
  have z : (⟨String.utf8Len []⟩ : String.Pos.Raw) = 0 := rfl
  rw [z] at scan
  have split : (cleaned.splitOn "=?").length = 1 ↔ ¬ ['=', '?'] <:+: cleaned.toList := by
    have e : cleaned.splitOn "=?" = cleaned.splitOnAux "=?" 0 0 0 [] := by
      simp [String.splitOn]
    rw [e]
    constructor
    · intro h hin
      have := scan.2 hin
      omega
    · exact scan.1
  unfold usedAsIs
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, split]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, by omega, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, by omega⟩, c⟩

/-! ### Every character of the message is ASCII

The header comment and the docstring of `message` call the message 7-bit. Stated here on the characters of the
actual `message`, `subjectField` and `base64`, and then on the bytes of `String.toUTF8` of the message. -/

/-- The characters of strings joined by a separator are characters of the separator or of one of the strings. -/
private theorem intercalate_chars (sep : String) (P : Char → Prop) (hsep : ∀ c ∈ sep.toList, P c) :
    ∀ l : List String, (∀ w ∈ l, ∀ c ∈ w.toList, P c) → ∀ c ∈ (sep.intercalate l).toList, P c
  | [], _ => by simp
  | [w], h => by
    rw [String.intercalate_singleton]
    exact h w (by simp)
  | w :: u :: us, h => by
    intro c hc
    rw [String.intercalate_cons_cons, String.toList_append, String.toList_append] at hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact h w (by simp) c hc
    · exact hsep c hc
    · exact intercalate_chars sep P hsep (u :: us) (fun x hx => h x (by simp [hx])) c hc

/-- A character of the base64 alphabet, or `=`, has a code below 128. -/
theorem Base64Char.ascii {c : Char} (h : Base64Char c) : c.toNat < 128 := by
  have alphabet : ∀ c ∈ base64Alphabet, c.toNat < 128 := by decide
  rcases h with h | h
  · exact alphabet c h
  · subst h; decide

/-- Every character of the output of the actual `base64` has a code below 128, whatever the bytes and `wrap` are:
    each is a character of the alphabet, `=`, or the CR or LF of a line break (`base64_lines`). -/
theorem base64_ascii (bytes : ByteArray) (wrap : Nat) : ∀ c ∈ (base64 bytes wrap).toList, c.toNat < 128 := by
  obtain ⟨lines, he, hl, _, _⟩ := base64_lines bytes wrap
  rw [he]
  exact intercalate_chars "\r\n" (·.toNat < 128) (by decide) lines (fun w hw c hc => (hl w hw c hc).ascii)

/-- Every character of the output of the actual `subjectField` has a code below 128, whatever the subject is. A
    subject used as is passed the test `usedAsIs`, whose first part is this bound on the cleaned subject; the
    encoded-word form holds only `Subject: `, the folding separator, the fixed `=?UTF-8?B?` and `?=`, and the output
    of `base64`. -/
theorem subjectField_ascii (subject : String) : ∀ c ∈ (subjectField subject).toList, c.toNat < 128 := by
  rw [subjectField_eq]
  split
  · rename_i h
    intro c hc
    rw [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · revert c; decide
    · exact ((usedAsIs_iff _).mp h).1 c hc
  · intro c hc
    rw [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · revert c; decide
    · refine intercalate_chars "\r\n " (·.toNat < 128) (by decide) _ ?_ c hc
      intro w hw x hx
      obtain ⟨chunk, _, rfl⟩ := List.mem_map.mp hw
      simp only [String.toList_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · revert x; decide
      · exact base64_ascii _ _ x hx
      · revert x; decide

/-- Every character of the actual `message` has a code below 128 (it is an ASCII character) when the sender and the
    recipient are checked addresses (`send` checks both before it builds the message), whatever the subject and the
    body are. The premises are only the two checks. Stated on the characters of the string; nothing is said here
    about the bytes (`message_bytes`) or about how a relay treats them. -/
theorem message_ascii (config : Config) (recipient subject body : String)
    (hs : validAddress config.sender = true) (hr : validAddress recipient = true) :
    ∀ c ∈ (message config recipient subject body).toList, c.toNat < 128 := by
  have address : ∀ s, validAddress s = true → ∀ c ∈ s.toList, c.toNat < 128 := fun s h c hc =>
    Nat.lt_of_le_of_lt (validAddress_printable s h c hc).2 (by decide)
  intro c hc
  unfold message at hc
  simp only [String.toList_append, List.mem_append] at hc
  rcases hc with ((((((((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc
  · revert c; decide
  · exact address _ hs c hc
  · revert c; decide
  · revert c; decide
  · exact address _ hr c hc
  · revert c; decide
  · exact subjectField_ascii subject c hc
  · revert c; decide
  · revert c; decide
  · revert c; decide
  · revert c; decide
  · revert c; decide
  · exact base64_ascii _ _ c hc
  · revert c; decide

/-- A string whose characters all have a code below 128 has, as its UTF-8 encoding (`String.toUTF8`), one byte per
    character: the code of that character. -/
theorem ascii_bytes (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    s.toUTF8.data.toList = s.toList.map (fun c => c.val.toUInt8) := by
  have e : s.toUTF8 = s.toList.utf8Encode := by
    rw [← String.toByteArray_ofList, String.ofList_toList]; rfl
  rw [e]
  generalize s.toList = l at h
  unfold List.utf8Encode
  rw [List.data_toByteArray]
  induction l with
  | nil => rfl
  | cons a t ih =>
    have one : a.utf8Size = 1 := by
      have := h a (by simp)
      unfold Char.utf8Size
      have : a.val ≤ 127 := by
        rw [UInt32.le_iff_toNat_le]; show a.toNat ≤ 127; omega
      simp [this]
    simp only [List.flatMap_cons, List.map_cons, String.utf8EncodeChar_eq_singleton one, List.singleton_append,
      List.cons.injEq, true_and]
    exact ih (fun c hc => h c (by simp [hc]))

/-- Every byte of the UTF-8 encoding (`String.toUTF8`) of the actual `message` is below 128 — the message is 7-bit —
    when the sender and the recipient are checked addresses, whatever the subject and the body are (`message_ascii`
    with `ascii_bytes`). The premises are only the two checks. Not stated: that `IO.FS.Handle.putStr` writes exactly
    these bytes to the file (the Lean runtime), and what curl and the relay do with them. -/
theorem message_bytes (config : Config) (recipient subject body : String)
    (hs : validAddress config.sender = true) (hr : validAddress recipient = true) :
    ∀ b ∈ (message config recipient subject body).toUTF8.data.toList, b.toNat < 128 := by
  intro b hb
  rw [ascii_bytes _ (message_ascii config recipient subject body hs hr)] at hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  have := message_ascii config recipient subject body hs hr c hc
  show c.val.toUInt8.toNat < 128
  rw [UInt32.toNat_toUInt8]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this

end Nyxis.Internal.MailSend
