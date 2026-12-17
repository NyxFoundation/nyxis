import Nyxis.Internal.SupabaseJwt
import Nyxis.Internal.Log
import Nyxis.Internal.IOTrace
import Nyxis.Internal.CurlStdin

/-! HTTPS fetch of the JWKS through the approved curl (Assumptions 1 and 2; core only). Request data, a shell, command
substitution, and specifying a CA for testing do not enter this API. PATH, the curl/TLS versions, and the CA trust store
are the responsibility of the deployment environment.

Proved here, for the actual functions: what `fetch` and `requireCurl` do around the child process (`fetch_some`,
`fetch_none`, `fetch_ne_error`, `requireCurl_success`, `requireCurl_error`, `documentOfOutput_some`: curl is run at most
once per call, with fixed arguments and a URL derived from the configured issuer alone; a document is taken only from
a run that ended with 0 and the suffix `\n200`; a failed run is answered by `fetch` as "no document", never as an error (`fetch_ne_error`), and by `requireCurl` as the
fixed refusal (`requireCurl_error`)), and
the control flow of the private `run` around the process primitives (`ran_iff`, `runFailed_iff`). What the child
process does (that curl is found and started, TLS, the bytes it prints) is unproven and trusted. Which texts the
pure checks accept is stated by `urlOfIssuer_some`, `urlOfIssuer_chars`, `urlOfIssuer_layout` (where the characters
of an accepted issuer stand) and `supportedVersion_true`, and the position of the URL among curl's arguments by
`arguments_url`,
and that they accept exactly those texts by `urlOfIssuer_eq_some_iff`, `supportedVersion_true_iff` and
`documentOfOutput_eq_some_iff`.
-/
namespace Nyxis.Internal.JwksFetch

/-- The pieces of `s` between the occurrences of the character `c`. Written with `String.split` on the character,
which the standard library relates to `List.splitOn`, so that `pieces_join` can be stated. -/
def pieces (s : String) (c : Char) : List String := (s.split c).toList.map (·.copy)

/-- The pieces joined again with the character are exactly the string: nothing is dropped, added or reordered. -/
theorem pieces_join (s : String) (c : Char) : [c].intercalate ((pieces s c).map String.toList) = s.toList := by
  unfold pieces
  rw [String.toList_split_char]
  simp only [List.map_map]
  have : (String.toList ∘ String.ofList) = (id : List Char → List Char) := by
    funext l; simp
  rw [this, List.map_id]
  exact List.intercalate_splitOn c

/-- A character of lists joined with `c` is `c` or a character of one of the lists. -/
private theorem mem_join (c x : Char) (ls : List (List Char)) (h : x ∈ [c].intercalate ls) :
    x = c ∨ ∃ l ∈ ls, x ∈ l := by
  induction ls with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp at h
      exact .inr ⟨a, by simp, h⟩
    | cons b bs =>
      rw [List.intercalate_cons_cons] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (h | h) | h
      · exact .inr ⟨a, by simp, h⟩
      · exact .inl h
      · rcases ih h with h | ⟨l, hl, hx⟩
        · exact .inl h
        · exact .inr ⟨l, by simp [hl], hx⟩

/-- An intentionally narrow configuration: an HTTPS host written as DNS labels (a dotted IPv4 literal also has that
form and is accepted), an optional numeric port, and exactly the Supabase issuer
path (`urlOfIssuer_layout`). Credentials, query, fragment, escapes, control characters, and curl URL globbing are
rejected (`urlOfIssuer_chars`) before the process is started (`fetch_none`: no URL, no run of curl). -/
def urlOfIssuer (issuer : String) : Option String := do
  let some rest := issuer.dropPrefix? "https://" | none
  let parts := pieces rest.toString '/'
  let [authority, "auth", "v1"] := parts | none
  let hostPort := pieces authority ':'
  let host ← match hostPort with
    | [host] => some host
    | [host, port] => do
      if port.isEmpty || !port.toList.all Char.isDigit then none else do
        let n ← port.toNat?
        if n == 0 || n > 65535 then none else some host
    | _ => none
  let labels := pieces host '.'
  if host.length > 253 || !labels.all (fun label =>
      !label.isEmpty && label.length <= 63 &&
      label.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '-')) &&
      !label.startsWith "-" && !label.endsWith "-") then none
  else some (issuer ++ "/.well-known/jwks.json")

/-- A URL accepted by `urlOfIssuer` is the configured issuer followed by `/.well-known/jwks.json`, and the issuer has
exactly the accepted shape: it starts with `https://`, the rest splits at `/` into an authority, `auth` and `v1`, the
authority is a host alone or a host and a port of digits between 1 and 65535, the host is at most 253 characters, and
every label of the host passed the label check (not empty, at most 63 characters, ASCII letters, digits and `-`, no
leading or trailing `-`). The splitting is `pieces` (`pieces_join`: the pieces joined again are the text), and
`urlOfIssuer_chars` draws the characters of the issuer from this. Nothing is said about what `toNat?` computes, nor
that such a URL names the intended Supabase project. -/
theorem urlOfIssuer_some (issuer url : String) (h : urlOfIssuer issuer = some url) :
    url = issuer ++ "/.well-known/jwks.json" ∧
    ∃ rest authority host, issuer.dropPrefix? "https://" = some rest ∧
      pieces rest.toString '/' = [authority, "auth", "v1"] ∧
      (pieces authority ':' = [host] ∨
        ∃ port n, pieces authority ':' = [host, port] ∧ port.isEmpty = false ∧
          port.toList.all Char.isDigit = true ∧ port.toNat? = some n ∧ 0 < n ∧ n ≤ 65535) ∧
      host.length ≤ 253 ∧
      (pieces host '.').all (fun label =>
        !label.isEmpty && label.length <= 63 &&
        label.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '-')) &&
        !label.startsWith "-" && !label.endsWith "-") = true := by
  unfold urlOfIssuer at h
  simp only [bind, Option.bind] at h
  split at h
  · rename_i rest hrest
    split at h
    · rename_i authority hparts
      split at h
      · rename_i host hhp
        split at h
        · cases h
        · rename_i hc
          cases h
          simp at hc
          refine ⟨rfl, rest, authority, host, hrest, hparts, .inl hhp, ?_, ?_⟩
          · omega
          · simpa [and_assoc] using hc.2
      · rename_i host port hhp
        split at h
        · cases h
        · rename_i hp
          split at h
          · cases h
          · rename_i n hn
            dsimp only at h
            split at h
            · cases h
            · rename_i hr
              split at h
              · cases h
              · rename_i hc
                cases h
                simp at hc hp hr
                refine ⟨rfl, rest, authority, host, hrest, hparts,
                  .inr ⟨port, n, hhp, ?_, ?_, hn, ?_, ?_⟩, ?_, ?_⟩
                · simpa using hp.1
                · simpa using hp.2
                · omega
                · omega
                · omega
                · simpa [and_assoc] using hc.2
      · cases h
    · cases h
  · cases h

/-- Exactly the issuers of the shape named in `urlOfIssuer_some` are accepted, and the URL is the issuer followed by
`/.well-known/jwks.json`: `urlOfIssuer_some` and its converse. The shape is written with the same functions as the
definition (`dropPrefix?`, `pieces`, `toNat?`, `startsWith`, `endsWith`); what those compute is not stated here. -/
theorem urlOfIssuer_eq_some_iff (issuer url : String) :
    urlOfIssuer issuer = some url ↔
    url = issuer ++ "/.well-known/jwks.json" ∧
    ∃ rest authority host, issuer.dropPrefix? "https://" = some rest ∧
      pieces rest.toString '/' = [authority, "auth", "v1"] ∧
      (pieces authority ':' = [host] ∨
        ∃ port n, pieces authority ':' = [host, port] ∧ port.isEmpty = false ∧
          port.toList.all Char.isDigit = true ∧ port.toNat? = some n ∧ 0 < n ∧ n ≤ 65535) ∧
      host.length ≤ 253 ∧
      (pieces host '.').all (fun label =>
        !label.isEmpty && label.length <= 63 &&
        label.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '-')) &&
        !label.startsWith "-" && !label.endsWith "-") = true := by
  refine ⟨urlOfIssuer_some issuer url, ?_⟩
  rintro ⟨rfl, rest, authority, host, hrest, hparts, hhp, hlen, hlabels⟩
  have hnot : ¬ 253 < host.length := by omega
  unfold urlOfIssuer
  simp only [bind, Option.bind, hrest, hparts]
  rcases hhp with hhp | ⟨port, n, hhp, hne, hdigits, hn, hpos, hle⟩
  · simp only [hhp]
    simp [hnot, hlabels]
  · have h0 : ¬ n = 0 := by omega
    have hbig : ¬ 65535 < n := by omega
    simp only [hhp]
    simp [hne, hdigits, hn, h0, hbig, hnot, hlabels]

/-- A character an accepted issuer can contain: ASCII, and a letter, a digit, `-`, `.`, `:` or `/`. -/
def UrlChar (c : Char) : Prop :=
  c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '-' ∨ c = '.' ∨ c = ':' ∨ c = '/')

/-- Such a character is not a `"`, a `\`, a space, a line break, `@`, `?`, `#`, `%`, `[`, `]`, `{` or `}`. -/
theorem UrlChar.plain (c : Char) (h : UrlChar c) :
    c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ ' ' ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '@' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '%' ∧
      c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '{' ∧ c ≠ '}' := by
  have no : ∀ d : Char, ¬ UrlChar d → c ≠ d := fun d hd hcd => hd (hcd ▸ h)
  refine ⟨no _ ?_, no _ ?_, no _ ?_, no _ ?_, no _ ?_, no _ ?_, no _ ?_, no _ ?_, no _ ?_, no _ ?_, no _ ?_,
    no _ ?_, no _ ?_⟩ <;> (unfold UrlChar; decide)

private theorem digit_urlChar (c : Char) (h : c.isDigit = true) : UrlChar c := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, .inl ?_⟩
  · have := h.2
    show c.val.toNat < 128
    have : c.val.toNat ≤ 57 := this
    omega
  · simp only [Char.isAlphanum, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inr h

private theorem fixed_urlChar (text : String) (h : text = "https://" ∨ text = "auth" ∨ text = "v1") :
    ∀ c ∈ text.toList, UrlChar c := by
  unfold UrlChar
  rcases h with rfl | rfl | rfl <;> decide

/-- Every character of an issuer accepted by the actual `urlOfIssuer` is ASCII and a letter, a digit, `-`, `.`, `:`
or `/` (so, by `UrlChar.plain`, the issuer holds no quote, backslash, space, line break, credentials mark, query, fragment,
escape or globbing character; other control characters are outside `UrlChar` by its definition). Drawn from `urlOfIssuer_some`, `pieces_join` and the library's
`String.eq_append_of_dropPrefix?_string_eq_some`; nothing about the splitting is assumed. -/
theorem urlOfIssuer_chars (issuer url : String) (h : urlOfIssuer issuer = some url) :
    ∀ c ∈ issuer.toList, UrlChar c := by
  obtain ⟨_, rest, authority, host, hrest, hparts, hhp, _, hlabels⟩ := urlOfIssuer_some issuer url h
  have hissuer := String.eq_append_of_dropPrefix?_string_eq_some hrest
  have hrestl := pieces_join rest.toString '/'
  rw [hparts] at hrestl
  have hhost : ∀ c ∈ host.toList, UrlChar c := by
    intro c hc
    rw [← pieces_join host '.'] at hc
    rcases mem_join _ _ _ hc with hc | ⟨l, hl, hx⟩
    · subst hc; exact ⟨by decide, by simp⟩
    · simp only [List.mem_map] at hl
      obtain ⟨label, hlabel, rfl⟩ := hl
      have := List.all_eq_true.mp hlabels label hlabel
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at this
      have hx' := this.1.1.2 c hx
      exact ⟨hx'.1, hx'.2.elim .inl (fun h => .inr (.inl h))⟩
  have hauth : ∀ c ∈ authority.toList, UrlChar c := by
    intro c hc
    rw [← pieces_join authority ':'] at hc
    rcases hhp with hhp | ⟨port, n, hhp, _, hdigits, _⟩
    · rw [hhp] at hc
      simp at hc
      exact hhost c hc
    · rw [hhp] at hc
      rcases mem_join _ _ _ hc with hc | ⟨l, hl, hx⟩
      · subst hc; exact ⟨by decide, by simp⟩
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hhost c hx
        · exact digit_urlChar c (List.all_eq_true.mp hdigits c hx)
  intro c hc
  rw [hissuer, String.toList_append] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact fixed_urlChar _ (.inl rfl) c hc
  · have hc' : c ∈ rest.toString.toList := hc
    rw [← hrestl] at hc'
    rcases mem_join _ _ _ hc' with hc' | ⟨l, hl, hx⟩
    · subst hc'; exact ⟨by decide, by simp⟩
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hauth c hx
      · exact fixed_urlChar _ (.inr (.inl rfl)) c hx
      · exact fixed_urlChar _ (.inr (.inr rfl)) c hx

/-- A character the host of an accepted issuer can contain: ASCII, and a letter, a digit, `-` or `.`. -/
def HostChar (c : Char) : Prop :=
  c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '-' ∨ c = '.')

/-- Such a character is neither `:` nor `/`, and it is one of the characters of `UrlChar`. -/
theorem HostChar.plain (c : Char) (h : HostChar c) : c ≠ ':' ∧ c ≠ '/' ∧ UrlChar c := by
  refine ⟨?_, ?_, h.1, h.2.elim .inl (fun h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h))))⟩
  · rintro rfl
    revert h
    unfold HostChar
    decide
  · rintro rfl
    revert h
    unfold HostChar
    decide

private theorem digit_ne_slash (c : Char) (h : c.isDigit = true) : c ≠ '/' := by
  rintro rfl
  revert h
  decide

/-- Where the characters of an issuer accepted by the actual `urlOfIssuer` stand: the issuer is `https://`, the
authority and `/auth/v1`, one after another and nothing else; the authority holds no `/`; it is the host alone, or the
host, one `:` and a non-empty port of digits; and every character of the host is ASCII and a letter, a digit, `-` or
`.` (so, by `HostChar.plain`, the host holds no `:` and no `/`). The authority and the host are the ones of
`urlOfIssuer_some` (the same equations of `dropPrefix?` and `pieces` name them). Drawn from `urlOfIssuer_some`,
`pieces_join` and the library's `String.eq_append_of_dropPrefix?_string_eq_some`; nothing about the splitting is
assumed. Nothing is said about what `toNat?` computes for the port, nor
that the host exists or names the intended Supabase project. -/
theorem urlOfIssuer_layout (issuer url : String) (h : urlOfIssuer issuer = some url) :
    ∃ rest authority host, issuer.dropPrefix? "https://" = some rest ∧
      pieces rest.toString '/' = [authority, "auth", "v1"] ∧
      issuer.toList = "https://".toList ++ authority.toList ++ "/auth/v1".toList ∧
      (∀ c ∈ authority.toList, c ≠ '/') ∧
      (∀ c ∈ host.toList, HostChar c) ∧
      ((pieces authority ':' = [host] ∧ authority.toList = host.toList) ∨
        ∃ port, pieces authority ':' = [host, port] ∧ authority.toList = host.toList ++ ':' :: port.toList ∧
          port.isEmpty = false ∧ port.toList.all Char.isDigit = true) := by
  obtain ⟨_, rest, authority, host, hrest, hparts, hhp, _, hlabels⟩ := urlOfIssuer_some issuer url h
  have hissuer := String.eq_append_of_dropPrefix?_string_eq_some hrest
  have hrestl := pieces_join rest.toString '/'
  rw [hparts] at hrestl
  have hhost : ∀ c ∈ host.toList, HostChar c := by
    intro c hc
    rw [← pieces_join host '.'] at hc
    rcases mem_join _ _ _ hc with hc | ⟨l, hl, hx⟩
    · subst hc; exact ⟨by decide, by simp⟩
    · simp only [List.mem_map] at hl
      obtain ⟨label, hlabel, rfl⟩ := hl
      have := List.all_eq_true.mp hlabels label hlabel
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at this
      have hx' := this.1.1.2 c hx
      exact ⟨hx'.1, hx'.2.elim .inl (fun h => .inr (.inl h))⟩
  have hjoin := pieces_join authority ':'
  have hshape : (pieces authority ':' = [host] ∧ authority.toList = host.toList) ∨
      ∃ port, pieces authority ':' = [host, port] ∧ authority.toList = host.toList ++ ':' :: port.toList ∧
        port.isEmpty = false ∧ port.toList.all Char.isDigit = true := by
    rcases hhp with hhp | ⟨port, n, hhp, hne, hdigits, _⟩
    · rw [hhp] at hjoin
      exact .inl ⟨hhp, by simpa using hjoin.symm⟩
    · rw [hhp] at hjoin
      exact .inr ⟨port, hhp, by simpa [List.intercalate_cons_cons] using hjoin.symm, hne, hdigits⟩
  have hauth : ∀ c ∈ authority.toList, c ≠ '/' := by
    intro c hc
    rcases hshape with ⟨_, ha⟩ | ⟨port, _, ha, _, hdigits⟩
    · rw [ha] at hc
      exact (HostChar.plain c (hhost c hc)).2.1
    · rw [ha] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact (HostChar.plain c (hhost c hc)).2.1
      · rcases List.mem_cons.mp hc with rfl | hc
        · decide
        · exact digit_ne_slash c (List.all_eq_true.mp hdigits c hc)
  refine ⟨rest, authority, host, hrest, hparts, ?_, hauth, hhost, hshape⟩
  have hr : rest.toString.toList = authority.toList ++ "/auth/v1".toList := by
    rw [← hrestl]
    simp [List.intercalate_cons_cons]
  have hr' : rest.copy.toList = authority.toList ++ "/auth/v1".toList := hr
  rw [hissuer, String.toList_append, hr', List.append_assoc]

def supportedVersion (text : String) : Bool := Id.run do
  let "curl" :: version :: _ := text.splitOn " " | return false
  let major :: minor :: patch :: _ := version.splitOn "." | return false
  let some major := major.toNat? | return false
  let some minor := minor.toNat? | return false
  let patchDigits := (patch.takeWhile Char.isDigit).toString
  let some _ := patchDigits.toNat? | return false
  return major > 8 || (major == 8 && minor >= 4)

/-- A text accepted by `supportedVersion` splits at spaces into `curl`, a version and the rest; the version splits at
`.` into at least three parts; the first two are numbers, the digits at the head of the third are a number, and the
first two say 8.4 or later. Nothing is said about whether the text was printed by the curl that later runs. -/
theorem supportedVersion_true (text : String) (h : supportedVersion text = true) :
    ∃ version rest major minor patch more M m p, text.splitOn " " = "curl" :: version :: rest ∧
      version.splitOn "." = major :: minor :: patch :: more ∧
      major.toNat? = some M ∧ minor.toNat? = some m ∧
      (patch.takeWhile Char.isDigit).toString.toNat? = some p ∧ (8 < M ∨ (M = 8 ∧ 4 ≤ m)) := by
  unfold supportedVersion at h
  simp only [Id.run] at h
  split at h
  · rename_i version rest htext
    split at h
    · rename_i major minor patch more hv
      split at h
      · rename_i M hM
        split at h
        · rename_i m hm
          split at h
          · rename_i p hp
            simp only [gt_iff_lt, ge_iff_le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, pure] at h
            exact ⟨version, rest, major, minor, patch, more, M, m, p, htext, hv, hM, hm, hp, h⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Exactly the texts of the shape named in `supportedVersion_true` are accepted: `supportedVersion_true` and its
converse. The shape is written with the same functions as the definition (`splitOn`, `toNat?`, `takeWhile`); what
those compute is not stated here. -/
theorem supportedVersion_true_iff (text : String) :
    supportedVersion text = true ↔
    ∃ version rest major minor patch more M m p, text.splitOn " " = "curl" :: version :: rest ∧
      version.splitOn "." = major :: minor :: patch :: more ∧
      major.toNat? = some M ∧ minor.toNat? = some m ∧
      (patch.takeWhile Char.isDigit).toString.toNat? = some p ∧ (8 < M ∨ (M = 8 ∧ 4 ≤ m)) := by
  refine ⟨supportedVersion_true text, ?_⟩
  rintro ⟨version, rest, major, minor, patch, more, M, m, p, htext, hv, hM, hm, hp, h⟩
  unfold supportedVersion
  simp only [Id.run, htext, hv, hM, hm, hp]
  simpa [pure] using h

/-- The fixed transport policy. --disable must be the first argument (`arguments_url`). By the literal list, not by
a theorem: there is no -L, insecure, user header, proxy credentials, decompression, or request argument. -/
def arguments (url : String) : Array String := #[
  "--disable", "--silent", "--fail", "--globoff", "--noproxy", "*",
  "--proto", "=https", "--proto-redir", "=https", "--max-redirs", "0",
  "--connect-timeout", "3", "--max-time", "5", "--max-filesize", "65536",
  "--write-out", "\n%{http_code}", "--url", url]

/-- The URL enters the argument list of curl only as its last element: every other argument is the same for every
URL, and the first is `--disable`. -/
theorem arguments_url (url : String) :
    (arguments url).pop = (arguments "").pop ∧ (arguments url).back? = some url ∧
      (arguments url)[0]? = some "--disable" := ⟨rfl, rfl, rfl⟩

/-- Separate curl's status-code suffix from any newlines in the body. The UTF-8 read below handles invalid encoding by
rejecting it, not by replacing bytes (`CurlStdin.collected_iff`, `CurlStdin.collectFailed_iff`: the output of a run that
was read to its end is the text with exactly the bytes read, and bytes that are not valid UTF-8 are a read failure). -/
def documentOfOutput (code : UInt32) (output : String) : Option String := do
  if code != 0 || !output.endsWith "\n200" then none else do
    let body := (output.dropEnd 4).toString
    if body.isEmpty || body.utf8ByteSize > 65536 then none else some body

/-- A document is taken from curl's output only when curl ended with 0 and the output ends with the status-code suffix
`\n200`; the document is the output without that suffix, not empty and at most 64 KiB. Nothing is said about what
the bytes are. -/
theorem documentOfOutput_some (code : UInt32) (output document : String)
    (h : documentOfOutput code output = some document) :
    code = 0 ∧ output.endsWith "\n200" = true ∧ document = (output.dropEnd 4).toString ∧
      document.isEmpty = false ∧ document.utf8ByteSize ≤ 65536 := by
  unfold documentOfOutput at h
  split at h
  · cases h
  · rename_i hc
    dsimp only at h
    split at h
    · cases h
    · rename_i hb
      cases h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, Decidable.not_not,
        Bool.not_eq_false] at hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hb
      exact ⟨hc.1, hc.2, rfl, hb.1, by omega⟩

/-- Exactly the outputs named in `documentOfOutput_some` give a document: `documentOfOutput_some` and its
converse. -/
theorem documentOfOutput_eq_some_iff (code : UInt32) (output document : String) :
    documentOfOutput code output = some document ↔
    code = 0 ∧ output.endsWith "\n200" = true ∧ document = (output.dropEnd 4).toString ∧
      document.isEmpty = false ∧ document.utf8ByteSize ≤ 65536 := by
  refine ⟨documentOfOutput_some code output document, ?_⟩
  rintro ⟨rfl, hend, rfl, hne, hsize⟩
  simpa [documentOfOutput, hend] using And.intro hne hsize

/-- No document is taken exactly when curl ended with a code other than 0, or the output does not end with `\n200`,
or the output without that suffix is empty or longer than 64 KiB. -/
theorem documentOfOutput_eq_none_iff (code : UInt32) (output : String) :
    documentOfOutput code output = none ↔
    code ≠ 0 ∨ output.endsWith "\n200" = false ∨ (output.dropEnd 4).toString.isEmpty = true ∨
      65536 < (output.dropEnd 4).toString.utf8ByteSize := by
  unfold documentOfOutput
  by_cases hc : code = 0 <;> by_cases hend : output.endsWith "\n200" = true <;> simp [hc, hend]
  cases (output.dropEnd 4).isEmpty <;> simp

private def run (args : Array String) : IO (UInt32 × String) := do
  let child ← IO.Process.spawn {
    cmd := "curl", args, stdin := .null, stdout := .piped, stderr := .null }
  -- Always wait for the child process, including on invalid UTF-8 or a read failure (`runFailed_iff`, `ran_iff` with
  -- `CurlStdin.collectFailed_iff`); that the wait reaps it is the runtime's. Diagnostics are neither inherited nor
  -- returned. The transfer size and the duration are limited by curl's own options (curl's behaviour, not proved).
  try
    let output ← child.stdout.readToEnd
    let code ← child.wait
    return (code, output)
  catch _ =>
    try child.kill catch _ => pure ()
    let _ ← child.wait
    return (1, "")

/-- One execution of curl with exactly these arguments ended normally with this exit code and this standard output
(the equation of the private `run` itself; `ran_iff` opens it into the calls of the process primitives). What the
child process did is outside Lean. -/
def Ran (args : Array String) (code : UInt32) (output : String) (w w' : Void IO.RealWorld) : Prop :=
  run args w = .ok (code, output) w'

/-- One execution of curl with exactly these arguments ended with an IO error (the process could not be started, or
reading its output or waiting for it failed, the child was sent the kill, and the wait after the kill failed too:
`runFailed_iff`). -/
def RunFailed (args : Array String) (w w' : Void IO.RealWorld) : Prop :=
  ∃ e, run args w = .error e w'

/-- The private `run` is: start `curl` with exactly the given arguments (no standard input, standard output piped,
diagnostics discarded), then `CurlStdin.collect` with the exit code passed through. -/
private theorem run_eq (args : Array String) :
    run args = (do
      let child ← IO.Process.spawn { cmd := "curl", args, stdin := .null, stdout := .piped, stderr := .null }
      CurlStdin.collect child fun code => code) := rfl

/-- Every normal end of one execution: the process started is `curl` with exactly these arguments; then either its
output was read to the end and it was waited for (`code` and `output` are its exit code and output), or reading or
waiting failed, the child was sent the kill once and waited for, and the result is the fixed `1` and empty output.
`CurlStdin.collected_iff` and `CurlStdin.collectFailed_iff` read the two cases in terms of the bytes read. -/
theorem ran_iff (args : Array String) (code : UInt32) (output : String) (w w' : Void IO.RealWorld) :
    Ran args code output w w' ↔
      ∃ (child : CurlStdin.Reader) (w1 : Void IO.RealWorld),
        IO.Process.spawn { cmd := "curl", args, stdin := .null, stdout := .piped, stderr := .null } w =
          .ok child w1 ∧
        (CurlStdin.Collected child code output w1 w' ∨
         ∃ wf wk exit, CurlStdin.CollectFailed child w1 wf ∧ CurlStdin.Killed child wf wk ∧
           child.wait wk = .ok exit w' ∧ code = 1 ∧ output = "") := by
  unfold Ran
  rw [run_eq, IOTrace.bind_ok]
  constructor
  · rintro ⟨child, w1, hs, h⟩
    refine ⟨child, w1, hs, ?_⟩
    rcases (CurlStdin.collect_ok_iff _ _ _ _ _).mp h with ⟨exit, out, hc, hr⟩ | ⟨wf, wk, exit, hc, hk, hw, hr⟩
    · cases hr
      exact .inl hc
    · cases hr
      exact .inr ⟨wf, wk, exit, hc, hk, hw, rfl, rfl⟩
  · rintro ⟨child, w1, hs, hc⟩
    refine ⟨child, w1, hs, (CurlStdin.collect_ok_iff _ _ _ _ _).mpr ?_⟩
    rcases hc with hc | ⟨wf, wk, exit, hc, hk, hw, rfl, rfl⟩
    · exact .inl ⟨code, output, hc, rfl⟩
    · exact .inr ⟨wf, wk, exit, hc, hk, hw, rfl⟩

/-- Every failed execution: the process could not be started, or reading or waiting failed, the child was sent the
kill once and the wait after the kill failed too. -/
theorem runFailed_iff (args : Array String) (w w' : Void IO.RealWorld) :
    RunFailed args w w' ↔
      (∃ e, IO.Process.spawn { cmd := "curl", args, stdin := .null, stdout := .piped, stderr := .null } w =
        .error e w') ∨
      ∃ (child : CurlStdin.Reader) (w1 wf wk : Void IO.RealWorld) (e : IO.Error),
        IO.Process.spawn { cmd := "curl", args, stdin := .null, stdout := .piped, stderr := .null } w =
          .ok child w1 ∧
        CurlStdin.CollectFailed child w1 wf ∧ CurlStdin.Killed child wf wk ∧ child.wait wk = .error e w' := by
  unfold RunFailed
  constructor
  · rintro ⟨e, h⟩
    rw [run_eq] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hs | ⟨child, w1, hs, h⟩
    · exact .inl ⟨e, hs⟩
    · obtain ⟨wf, wk, hc, hk, hw⟩ := (CurlStdin.collect_error_iff _ _ _ _ _).mp h
      exact .inr ⟨child, w1, wf, wk, e, hs, hc, hk, hw⟩
  · rintro (⟨e, hs⟩ | ⟨child, w1, wf, wk, e, hs, hc, hk, hw⟩)
    · exact ⟨e, by rw [run_eq]; exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hs)⟩
    · exact ⟨e, by rw [run_eq]; exact (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨child, w1, hs,
        (CurlStdin.collect_error_iff _ _ _ _ _).mpr ⟨wf, wk, hc, hk, hw⟩⟩)⟩

/-- At startup, check once that the curl on PATH is 8.4 or later. If not, do not start (assumed, not stated by
a theorem: the curl on PATH does not change during the process lifetime; so it is not checked on every fetch). -/
def requireCurl : IO Unit := do
  let supported ← try
      let (code, version) ← run #["--disable", "--version"]
      pure (code == 0 && supportedVersion version)
    catch _ => pure false
  unless supported do Log.refuse .curl

/-- A startup check that passed ran curl exactly once, with the fixed arguments `--disable --version`; that run ended
with 0 and printed a version text accepted by `supportedVersion`. Nothing else was done. That the text is the version
of the curl later used by `fetch` is not stated (both resolve `curl` on PATH). -/
theorem requireCurl_success (w w' : Void IO.RealWorld) (h : requireCurl w = .ok () w') :
    ∃ version, Ran #["--disable", "--version"] 0 version w w' ∧ supportedVersion version = true := by
  unfold requireCurl at h
  obtain ⟨supported, wm, hs, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases supported with
  | false =>
    obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) .curl wm
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [he] at h
    cases h
  | true =>
    simp only [↓reduceIte] at h
    cases h
    change EST.tryCatch _ _ w = _ at hs
    unfold EST.tryCatch at hs
    split at hs
    · rename_i a wr hinner
      cases hs
      obtain ⟨⟨code, version⟩, w₁, hrun, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hinner
      change EST.Out.ok _ _ = EST.Out.ok _ _ at hp
      injection hp with hok hw
      subst hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hcode, hv⟩ := hok
      subst hcode
      exact ⟨version, hrun, hv⟩
    · cases hs

/-- A startup check that did not pass ends with exactly the fixed refusal of the class `curl`: the error carries no
version text, exit code or diagnostic of the run. curl was run at most once (with the call of `Log.emit` after it:
`requireCurl_error_iff`). -/
theorem requireCurl_error (w w' : Void IO.RealWorld) (e : IO.Error) (h : requireCurl w = .error e w') :
    e = IO.userError (Log.Event.refused .curl).line ∧
      ((∃ code version wm, Ran #["--disable", "--version"] code version w wm ∧
          (code == 0 && supportedVersion version) = false) ∨
        (∃ wm, RunFailed #["--disable", "--version"] w wm)) := by
  unfold requireCurl at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hs | ⟨supported, wm, hs, h⟩
  · exact absurd hs (IOTrace.tryCatch_pure_ne_error _ _ _ _ _)
  · cases supported with
    | true =>
      simp only [↓reduceIte] at h
      cases h
    | false =>
      obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) .curl wm
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [he] at h
      cases h
      refine ⟨rfl, ?_⟩
      change EST.tryCatch _ _ w = _ at hs
      unfold EST.tryCatch at hs
      split at hs
      · rename_i a wr hinner
        cases hs
        obtain ⟨⟨code, version⟩, w₁, hrun, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hinner
        change EST.Out.ok _ _ = EST.Out.ok _ _ at hp
        injection hp with hok hw
        subst hw
        exact .inl ⟨code, version, _, hrun, hok⟩
      · rename_i e₀ wf hinner
        cases hs
        rcases (IOTrace.bind_error _ _ _ _ _).mp hinner with hrun | ⟨⟨code, version⟩, w₁, hrun, hp⟩
        · exact .inr ⟨_, e₀, hrun⟩
        · cases hp

/-- The fetch for `SupabaseJwt.verifyFresh`. It fetches on every verification and never falls back to old keys on
failure. A failed fetch writes the fixed class `Log.Event.jwksUnavailable` to the log (no URL, status or diagnostic).
-/
def fetch (issuer : String) : IO (Option String) := do
  let document? ← match urlOfIssuer issuer with
    | none => pure none
    | some url =>
      try
        let (code, output) ← run (arguments url)
        pure (documentOfOutput code output)
      catch _ => pure none
  if document?.isNone then Log.emit .jwksUnavailable
  return document?

/-- How the fetch obtained its answer before the log line: the issuer gives no URL and curl was not run, or curl was
run exactly once with the fixed arguments on the URL derived from the issuer alone, and that run ended normally with
an output that `documentOfOutput` does not accept, or ended with an IO error. -/
def Unavailable (issuer : String) (w wm : Void IO.RealWorld) : Prop :=
  (urlOfIssuer issuer = none ∧ wm = w) ∨
  ∃ url, urlOfIssuer issuer = some url ∧
    ((∃ code output, Ran (arguments url) code output w wm ∧ documentOfOutput code output = none) ∨
      RunFailed (arguments url) w wm)

private theorem attempt_ok (url : String) (w wm : Void IO.RealWorld) (document? : Option String)
    (h : (try
          let (code, output) ← run (arguments url)
          pure (documentOfOutput code output)
        catch _ => pure none : IO (Option String)) w = .ok document? wm) :
    (∃ code output, Ran (arguments url) code output w wm ∧ documentOfOutput code output = document?) ∨
      (document? = none ∧ RunFailed (arguments url) w wm) := by
  change EST.tryCatch _ _ w = _ at h
  unfold EST.tryCatch at h
  split at h
  · rename_i a wr hinner
    cases h
    obtain ⟨⟨code, output⟩, w₁, hrun, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hinner
    cases hp
    exact .inl ⟨code, output, hrun, rfl⟩
  · rename_i e₀ wf hinner
    cases h
    rcases (IOTrace.bind_error _ _ _ _ _).mp hinner with hrun | ⟨⟨code, output⟩, w₁, hrun, hp⟩
    · exact .inr ⟨rfl, e₀, hrun⟩
    · cases hp

/-- A document returned by the actual `fetch` is the one `documentOfOutput` took from the output of exactly one
execution of curl, run with the fixed arguments on the URL derived from the core-configured issuer alone. The fetch
did nothing after that run (it ends in the IO state the run left; no log line). What curl sent and received, and
that the document is the JWKS of that issuer, are outside Lean (Assumptions 1 and 2). -/
theorem fetch_some (issuer document : String) (w w' : Void IO.RealWorld)
    (h : fetch issuer w = .ok (some document) w') :
    ∃ url code output, urlOfIssuer issuer = some url ∧ Ran (arguments url) code output w w' ∧
      documentOfOutput code output = some document := by
  unfold fetch at h
  cases hu : urlOfIssuer issuer with
  | none =>
    simp only [hu] at h
    obtain ⟨document?, wm, hd, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases hd
    simp only [Option.isNone_none, ↓reduceIte] at h
    obtain ⟨_, _, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases h
  | some url =>
    simp only [hu] at h
    obtain ⟨document?, wm, hd, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases document? with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte] at h
      obtain ⟨_, _, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases h
    | some d =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
      cases h
      rcases attempt_ok url w _ (some document) hd with ⟨code, output, hrun, hdoc⟩ | ⟨hnone, _⟩
      · exact ⟨url, code, output, rfl, hrun, hdoc⟩
      · cases hnone

/-- A `fetch` that returned no document did so in one of the ways of `Unavailable` (curl run at most once), and then
wrote the fixed log class `jwksUnavailable`. No document of an earlier fetch is involved: `fetch` has no state. -/
theorem fetch_none (issuer : String) (w w' : Void IO.RealWorld) (h : fetch issuer w = .ok none w') :
    ∃ wm, Unavailable issuer w wm ∧ Log.emit .jwksUnavailable wm = .ok () w' := by
  unfold fetch at h
  unfold Unavailable
  cases hu : urlOfIssuer issuer with
  | none =>
    simp only [hu] at h
    obtain ⟨document?, wm, hd, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases hd
    simp only [Option.isNone_none, ↓reduceIte] at h
    obtain ⟨u, we, he, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases h
    exact ⟨w, .inl ⟨rfl, rfl⟩, he⟩
  | some url =>
    simp only [hu] at h
    obtain ⟨document?, wm, hd, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases document? with
    | some d =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
      cases h
    | none =>
      simp only [Option.isNone_none, ↓reduceIte] at h
      obtain ⟨u, we, he, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases h
      refine ⟨wm, .inr ⟨url, rfl, ?_⟩, he⟩
      rcases attempt_ok url w wm none hd with ⟨code, output, hrun, hdoc⟩ | ⟨_, hfail⟩
      · exact .inl ⟨code, output, hrun, hdoc⟩
      · exact .inr hfail

private theorem finish_ne_error (document? : Option String) (wm w' : Void IO.RealWorld) (e : IO.Error)
    (h : (do
      if document?.isNone then Log.emit .jwksUnavailable
      return document? : IO (Option String)) wm = .error e w') : False := by
  cases document? with
  | some d =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  | none =>
    simp only [Option.isNone_none, ↓reduceIte] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with he | ⟨_, _, _, h⟩
    · obtain ⟨we, hok⟩ := Log.emit_success .jwksUnavailable wm
      rw [hok] at he
      cases he
    · cases h

/-- The actual `fetch` never ends with an error: a failure to start or wait for curl is answered as "no document",
and writing the log line does not fail (`Log.emit_success`). So verification that uses it sees a document or none,
never an exception of the transport. Termination is not stated. -/
theorem fetch_ne_error (issuer : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    fetch issuer w ≠ .error e w' := by
  intro h
  unfold fetch at h
  cases hu : urlOfIssuer issuer with
  | none =>
    simp only [hu] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hd | ⟨document?, wm, hd, h⟩
    · cases hd
    · exact finish_ne_error document? wm w' e h
  | some url =>
    simp only [hu] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hd | ⟨document?, wm, hd, h⟩
    · exact absurd hd (IOTrace.tryCatch_pure_ne_error _ _ _ _ _)
    · exact finish_ne_error document? wm w' e h

/-- Uses only the trusted core configuration. The token never affects the URL. -/
def verify (issuer : String) : String → IO (Option String) :=
  SupabaseJwt.verifyFresh issuer (fetch issuer)

/-- A user principal from the production JWKS verifier comes from keys prepared from the document returned by this fetch
for the core-configured issuer, and from the subject obtained by then verifying the same Bearer token against the real
clock. It keeps the same start/end IO states. The TLS/process internals of fetch, key preparation and the
cryptographic/claim checks, and the correctness of the clock value are not included. -/
theorem principalOf_user
    (userType : Cedar.Spec.EntityType) (issuer : String) (headers : Std.Http.Headers)
    (w w' : Void IO.RealWorld) (uid : Cedar.Spec.EntityUID)
    (h : HttpAuth.principalOf userType (verify issuer) headers w = .ok (.user uid) w') :
    ∃ token subject document verifier wf wp wc now,
      HttpAuth.bearer headers = some token ∧
      issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
      fetch issuer w = .ok (some document) wf ∧
      SupabaseJwt.prepare issuer document wf = .ok (some verifier) wp ∧
      Std.Time.Timestamp.now wp = .ok now wc ∧
      verifier.verifyAt token now wc = .ok (some subject) w' ∧
      uid = ⟨userType, subject⟩ ∧ subject.trimAscii.isEmpty = false ∧
      subject.contains '\x00' = false ∧ userType ≠ Authz.anonymousType := by
  exact SupabaseJwt.principalOf_fresh_user userType issuer (fetch issuer)
    Std.Time.Timestamp.now headers w w' uid h

/-- `principalOf_user` with the fetch unfolded by `fetch_some`: a user principal from the production JWKS verifier
comes from keys prepared from the document that `documentOfOutput` took from exactly one execution of curl, run with
the fixed arguments on the URL derived from the core-configured issuer alone (ended with 0 and the suffix `\n200`).
The token and the request do not appear in that run. -/
theorem principalOf_user_fetched
    (userType : Cedar.Spec.EntityType) (issuer : String) (headers : Std.Http.Headers)
    (w w' : Void IO.RealWorld) (uid : Cedar.Spec.EntityUID)
    (h : HttpAuth.principalOf userType (verify issuer) headers w = .ok (.user uid) w') :
    ∃ url code output document wf, urlOfIssuer issuer = some url ∧
      Ran (arguments url) code output w wf ∧ documentOfOutput code output = some document ∧
      ∃ token subject verifier wp wc now,
        HttpAuth.bearer headers = some token ∧
        SupabaseJwt.prepare issuer document wf = .ok (some verifier) wp ∧
        Std.Time.Timestamp.now wp = .ok now wc ∧
        verifier.verifyAt token now wc = .ok (some subject) w' ∧
        uid = ⟨userType, subject⟩ := by
  obtain ⟨token, subject, document, verifier, wf, wp, wc, now, hb, _, _, hf, hp, hn, hv, hu, _⟩ :=
    principalOf_user userType issuer headers w w' uid h
  obtain ⟨url, code, output, hurl, hrun, hd⟩ := fetch_some issuer document w wf hf
  exact ⟨url, code, output, document, wf, hurl, hrun, hd, token, subject, verifier, wp, wc, now, hb, hp, hn, hv, hu⟩

/-- Forward direction of `fetch_none`: whenever the attempt went one of the ways of `Unavailable` (no URL from the
issuer, one run of curl whose output `documentOfOutput` does not accept, or one run that ended with an IO error), the
actual `fetch` answers "no document" after writing the fixed log class. It cannot answer with a document then. -/
theorem fetch_unavailable (issuer : String) (w wm : Void IO.RealWorld) (h : Unavailable issuer w wm) :
    ∃ w', fetch issuer w = .ok none w' ∧ Log.emit .jwksUnavailable wm = .ok () w' := by
  unfold Unavailable RunFailed Ran at h
  cases hres : fetch issuer w with
  | error e w'' => exact absurd hres (fetch_ne_error issuer w w'' e)
  | ok document? w'' =>
    cases document? with
    | some document =>
      obtain ⟨url, code, output, hu, hrun, hd⟩ := fetch_some issuer document w w'' hres
      unfold Ran at hrun
      rcases h with ⟨hnone, _⟩ | ⟨url', hu', ⟨code', output', hrun', hd'⟩ | ⟨e, hfail⟩⟩
      · rw [hu] at hnone; cases hnone
      · rw [hu] at hu'; cases hu'
        rw [hrun] at hrun'; cases hrun'
        rw [hd] at hd'; cases hd'
      · rw [hu] at hu'; cases hu'
        rw [hrun] at hfail; cases hfail
    | none =>
      obtain ⟨wm', hun, hemit⟩ := fetch_none issuer w w'' hres
      refine ⟨w'', rfl, ?_⟩
      have hsame : wm' = wm := by
        unfold Unavailable RunFailed Ran at hun
        rcases h with ⟨hnone, hw⟩ | ⟨url, hu, ⟨code, output, hrun, _⟩ | ⟨e, hfail⟩⟩
        · rcases hun with ⟨_, hw'⟩ | ⟨url', hu', _⟩
          · rw [hw, hw']
          · rw [hnone] at hu'; cases hu'
        · rcases hun with ⟨hnone', _⟩ | ⟨url', hu', ⟨code', output', hrun', _⟩ | ⟨e', hfail'⟩⟩
          · rw [hu] at hnone'; cases hnone'
          · rw [hu] at hu'; cases hu'; rw [hrun] at hrun'; cases hrun'; rfl
          · rw [hu] at hu'; cases hu'; rw [hrun] at hfail'; cases hfail'
        · rcases hun with ⟨hnone', _⟩ | ⟨url', hu', ⟨code', output', hrun', _⟩ | ⟨e', hfail'⟩⟩
          · rw [hu] at hnone'; cases hnone'
          · rw [hu] at hu'; cases hu'; rw [hfail] at hrun'; cases hrun'
          · rw [hu] at hu'; cases hu'; rw [hfail] at hfail'; cases hfail'; rfl
      rw [hsame] at hemit
      exact hemit

/-- When the fetch of this request returns no document, the production principal conversion answers anonymous,
whatever the headers and the token (by the definitions, not by this statement: no key of an earlier request is
used, the clock is not read and the token is not verified). It ends in the IO state the fetch left (or, without a
Bearer credential or with a misconfigured issuer, without having fetched). -/
theorem principalOf_no_document
    (userType : Cedar.Spec.EntityType) (issuer : String) (headers : Std.Http.Headers)
    (w wf : Void IO.RealWorld) (hf : fetch issuer w = .ok none wf) :
    ∃ w', HttpAuth.principalOf userType (verify issuer) headers w = .ok .anonymous w' ∧ (w' = wf ∨ w' = w) := by
  cases ht : HttpAuth.bearer headers with
  | none => exact ⟨w, HttpAuth.principalOf_missing userType _ headers w ht, .inr rfl⟩
  | some token =>
    obtain ⟨w', hv, hw⟩ :=
      SupabaseJwt.verifyFresh_no_document issuer (fetch issuer) Std.Time.Timestamp.now token w wf hf
    exact ⟨w', HttpAuth.principalOf_rejected userType (verify issuer) headers token w w' ht hv, hw⟩

/-- `principalOf_no_document` composed with `fetch_unavailable`: if the attempt to fetch the JWKS for this request
went one of the ways of `Unavailable`, the production principal conversion answers anonymous for every request. A
failed fetch closes to anonymous; it never yields a user. -/
theorem principalOf_unavailable
    (userType : Cedar.Spec.EntityType) (issuer : String) (headers : Std.Http.Headers)
    (w wm : Void IO.RealWorld) (h : Unavailable issuer w wm) :
    ∃ w', HttpAuth.principalOf userType (verify issuer) headers w = .ok .anonymous w' := by
  obtain ⟨wf, hf, _⟩ := fetch_unavailable issuer w wm h
  obtain ⟨w', hp, _⟩ := principalOf_no_document userType issuer headers w wf hf
  exact ⟨w', hp⟩

/-! ## The converses: when the actual `requireCurl` and `fetch` return and when they fail -/

private theorem version_attempt_of (w wm : Void IO.RealWorld) (supported : Bool)
    (h : (∃ code version, Ran #["--disable", "--version"] code version w wm ∧
            (code == 0 && supportedVersion version) = supported) ∨
          (supported = false ∧ RunFailed #["--disable", "--version"] w wm)) :
    (try
        let (code, version) ← run #["--disable", "--version"]
        pure (code == 0 && supportedVersion version)
      catch _ => pure false : IO Bool) w = .ok supported wm := by
  unfold RunFailed Ran at h
  change EST.tryCatch (EST.bind _ _) _ w = _
  unfold EST.tryCatch EST.bind
  rcases h with ⟨code, version, hrun, rfl⟩ | ⟨rfl, e, hrun⟩
  · simp only [hrun]
    rfl
  · simp only [hrun]
    rfl

private theorem attempt_of (url : String) (w wm : Void IO.RealWorld) (document? : Option String)
    (h : (∃ code output, Ran (arguments url) code output w wm ∧ documentOfOutput code output = document?) ∨
      (document? = none ∧ RunFailed (arguments url) w wm)) :
    (try
        let (code, output) ← run (arguments url)
        pure (documentOfOutput code output)
      catch _ => pure none : IO (Option String)) w = .ok document? wm := by
  unfold RunFailed Ran at h
  change EST.tryCatch (EST.bind _ _) _ w = _
  unfold EST.tryCatch EST.bind
  rcases h with ⟨code, output, hrun, rfl⟩ | ⟨rfl, e, hrun⟩
  · simp only [hrun]
    rfl
  · simp only [hrun]
    rfl

/-- `requireCurl_success` with its converse: the actual `requireCurl` returns at the state `w'` exactly when the one
run of curl with the fixed arguments `--disable --version` ended from `w` to `w'` with 0 and a version text accepted
by `supportedVersion`. So the equation of that one run determines the passing check and its final IO state. What the
child process did, and that the text is the version of the curl later used by `fetch`, are not included. -/
theorem requireCurl_ok_iff (w w' : Void IO.RealWorld) :
    requireCurl w = .ok () w' ↔
      ∃ version, Ran #["--disable", "--version"] 0 version w w' ∧ supportedVersion version = true := by
  refine ⟨requireCurl_success w w', ?_⟩
  rintro ⟨version, hrun, hv⟩
  unfold requireCurl
  rw [IOTrace.bind_of_ok (version_attempt_of w w' true (.inl ⟨0, version, hrun, by simp [hv]⟩))]
  rfl

/-- A failed startup check, as an equivalence (`requireCurl_error` with the state between the attempt and the log line
named, and the converse): the actual `requireCurl` ends with the error `e` at the state `w'` exactly when `e` is the
fixed refusal of the class `curl`, the one run of curl with the fixed arguments either ended from `w` to a state `wm`
with a non-zero code or a version text `supportedVersion` does not accept, or ended there with an IO error, and the
one call of `Log.emit` for that refusal returned from `wm` to `w'`. Whether the log line was delivered is not
included. -/
theorem requireCurl_error_iff (w w' : Void IO.RealWorld) (e : IO.Error) :
    requireCurl w = .error e w' ↔
      e = IO.userError (Log.Event.refused .curl).line ∧
      ∃ wm, ((∃ code version, Ran #["--disable", "--version"] code version w wm ∧
                (code == 0 && supportedVersion version) = false) ∨
              RunFailed #["--disable", "--version"] w wm) ∧
        Log.emit (.refused .curl) wm = .ok () w' := by
  constructor
  · intro h
    unfold requireCurl at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hs | ⟨supported, wm, hs, h⟩
    · exact absurd hs (IOTrace.tryCatch_pure_ne_error _ _ _ _ _)
    · cases supported with
      | true =>
        simp only [↓reduceIte] at h
        cases h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨rfl, hemit⟩ := Log.refuse_error h
        refine ⟨rfl, wm, ?_, hemit⟩
        change EST.tryCatch _ _ w = _ at hs
        unfold EST.tryCatch at hs
        split at hs
        · rename_i a wr hinner
          cases hs
          obtain ⟨⟨code, version⟩, w₁, hrun, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hinner
          change EST.Out.ok _ _ = EST.Out.ok _ _ at hp
          injection hp with hok hw
          subst hw
          exact .inl ⟨code, version, hrun, hok⟩
        · rename_i e₀ wf hinner
          cases hs
          rcases (IOTrace.bind_error _ _ _ _ _).mp hinner with hrun | ⟨⟨code, version⟩, w₁, hrun, hp⟩
          · exact .inr ⟨e₀, hrun⟩
          · cases hp
  · rintro ⟨rfl, wm, hattempt, hemit⟩
    have hs := version_attempt_of w wm false (hattempt.elim
      (fun ⟨code, version, hrun, hc⟩ => .inl ⟨code, version, hrun, hc⟩) (fun hf => .inr ⟨rfl, hf⟩))
    unfold requireCurl
    rw [IOTrace.bind_of_ok hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (Log.refuse_error_iff .curl wm w' _).mpr ⟨rfl, hemit⟩

/-- `fetch_some` with its converse: the actual `fetch` returns the document `document` at the state `w'` exactly when
the issuer gives a URL, the one run of curl with the fixed arguments on that URL ended normally from `w` to `w'`, and
`documentOfOutput` takes `document` from its exit code and output. So the equation of that one run determines the
returned document and the final IO state (no log line is written). What curl sent and received is not included. -/
theorem fetch_some_iff (issuer document : String) (w w' : Void IO.RealWorld) :
    fetch issuer w = .ok (some document) w' ↔
      ∃ url code output, urlOfIssuer issuer = some url ∧ Ran (arguments url) code output w w' ∧
        documentOfOutput code output = some document := by
  refine ⟨fetch_some issuer document w w', ?_⟩
  rintro ⟨url, code, output, hu, hrun, hd⟩
  unfold fetch
  simp only [hu]
  rw [IOTrace.bind_of_ok (attempt_of url w w' (some document) (.inl ⟨code, output, hrun, hd⟩))]
  rfl

/-- `fetch_none` with its converse (`fetch_unavailable`), as one equivalence: the actual `fetch` returns no document at
the state `w'` exactly when the attempt went one of the ways of `Unavailable` from `w` to some state `wm` and the one
call of `Log.emit` for the class `jwksUnavailable` returned from `wm` to `w'`. With `fetch_some_iff` and
`fetch_ne_error` this covers every result of `fetch`. -/
theorem fetch_none_iff (issuer : String) (w w' : Void IO.RealWorld) :
    fetch issuer w = .ok none w' ↔
      ∃ wm, Unavailable issuer w wm ∧ Log.emit .jwksUnavailable wm = .ok () w' := by
  refine ⟨fetch_none issuer w w', ?_⟩
  rintro ⟨wm, hun, hemit⟩
  obtain ⟨w'', hf, hemit'⟩ := fetch_unavailable issuer w wm hun
  rw [hemit] at hemit'
  cases hemit'
  exact hf

/-! ## The converses: when the production principal conversion returns a user -/

/-- `principalOf_user` with its converse: the actual principal conversion with the production JWKS verifier returns the
user `uid` at the state `w'` exactly when the headers carry a Bearer token, the core-configured issuer is not blank and
holds no NUL, this `fetch` returned a document, `SupabaseJwt.prepare` made a verifier from it, the real clock was read
after that, `verifyAt` returned a subject for the same token and that time (the IO states follow one another from `w`
to `w'`), the subject is not blank and holds no NUL, the configured user type is not the reserved anonymous type, and
`uid` is that type with that subject. What curl, the library and the clock did inside is not included. -/
theorem principalOf_user_iff
    (userType : Cedar.Spec.EntityType) (issuer : String) (headers : Std.Http.Headers)
    (w w' : Void IO.RealWorld) (uid : Cedar.Spec.EntityUID) :
    HttpAuth.principalOf userType (verify issuer) headers w = .ok (.user uid) w' ↔
      ∃ token subject document verifier wf wp wc now,
        HttpAuth.bearer headers = some token ∧
        issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
        fetch issuer w = .ok (some document) wf ∧
        SupabaseJwt.prepare issuer document wf = .ok (some verifier) wp ∧
        Std.Time.Timestamp.now wp = .ok now wc ∧
        verifier.verifyAt token now wc = .ok (some subject) w' ∧
        uid = ⟨userType, subject⟩ ∧ subject.trimAscii.isEmpty = false ∧
        subject.contains '\x00' = false ∧ userType ≠ Authz.anonymousType := by
  refine ⟨principalOf_user userType issuer headers w w' uid, ?_⟩
  rintro ⟨token, subject, document, verifier, wf, wp, wc, now, hb, hi, hn, hf, hp, hc, hv, hu, hs, hz, ht⟩
  subst hu
  have hissuer : (issuer.trimAscii.isEmpty || issuer.contains '\x00') = false := by
    simp only [hi, hn, Bool.or_self]
  have hsubject : (subject.trimAscii.isEmpty || subject.contains '\x00' ||
      userType == Authz.anonymousType) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨hs, hz⟩, ht⟩
  have hfresh : verify issuer token w = .ok (some subject) w' :=
    (SupabaseJwt.verifyFresh_ok_iff issuer (fetch issuer) Std.Time.Timestamp.now token (some subject) w w').mpr
      (.checked w wf wp w' document verifier (some subject) hissuer hf hp
        ((HttpAuth.withClock_ok_iff Std.Time.Timestamp.now verifier.verifyAt token wp w' (some subject)).mpr
          (.verified wp wc w' now (some subject) hc hv)))
  exact (HttpAuth.principalOf_ok_iff userType (verify issuer) headers w w' _).mpr
    (.verified w w' token subject hb hfresh hsubject)

/-- `principalOf_user_fetched` with its converse, and with the conditions on the issuer, the subject and the user type
that `principalOf_user_fetched` leaves out: the actual principal conversion with the production JWKS verifier returns
the user `uid` at the state `w'` exactly when the issuer gives a URL, the one run of curl with the fixed arguments on
that URL ended normally from `w` to `wf`, `documentOfOutput` took a document from its exit code and output, and the
remaining steps of `principalOf_user_iff` (Bearer token, issuer not blank and without NUL, preparation, clock,
`verifyAt`, valid subject, user type not the anonymous type) hold from `wf` to `w'`. So the equations of that one run
and of the calls after it determine the user and the final IO state. The token and the request do not appear in the
run of curl. -/
theorem principalOf_user_fetched_iff
    (userType : Cedar.Spec.EntityType) (issuer : String) (headers : Std.Http.Headers)
    (w w' : Void IO.RealWorld) (uid : Cedar.Spec.EntityUID) :
    HttpAuth.principalOf userType (verify issuer) headers w = .ok (.user uid) w' ↔
      ∃ url code output document wf, urlOfIssuer issuer = some url ∧
        Ran (arguments url) code output w wf ∧ documentOfOutput code output = some document ∧
        ∃ token subject verifier wp wc now,
          HttpAuth.bearer headers = some token ∧
          issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
          SupabaseJwt.prepare issuer document wf = .ok (some verifier) wp ∧
          Std.Time.Timestamp.now wp = .ok now wc ∧
          verifier.verifyAt token now wc = .ok (some subject) w' ∧
          uid = ⟨userType, subject⟩ ∧ subject.trimAscii.isEmpty = false ∧
          subject.contains '\x00' = false ∧ userType ≠ Authz.anonymousType := by
  rw [principalOf_user_iff]
  constructor
  · rintro ⟨token, subject, document, verifier, wf, wp, wc, now, hb, hi, hn, hf, rest⟩
    obtain ⟨url, code, output, hurl, hrun, hd⟩ := (fetch_some_iff issuer document w wf).mp hf
    exact ⟨url, code, output, document, wf, hurl, hrun, hd, token, subject, verifier, wp, wc, now, hb, hi, hn, rest⟩
  · rintro ⟨url, code, output, document, wf, hurl, hrun, hd,
      token, subject, verifier, wp, wc, now, hb, hi, hn, rest⟩
    exact ⟨token, subject, document, verifier, wf, wp, wc, now, hb, hi, hn,
      (fetch_some_iff issuer document w wf).mpr ⟨url, code, output, hurl, hrun, hd⟩, rest⟩

end Nyxis.Internal.JwksFetch
