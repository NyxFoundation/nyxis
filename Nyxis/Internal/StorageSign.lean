import Nyxis.Internal.Json
import Nyxis.Internal.JwksFetch
import Nyxis.Internal.CurlStdin
import Nyxis.Internal.IOTrace

/-! Issuing Supabase Storage signed URLs through the approved curl (Assumptions 2 and 3; core only). What a successful
`sign` checked and handed to curl is proved at the end of this file; curl and Storage themselves are trusted.

The connection layer (`PostgresRun.runStaged`) calls this only for external-effect records that the authorization layer
(`Nyxis.Authz.signStep`) permitted (`Nyxis.Authz.External`: the kind and the object path). The URL reached is derived in
a fixed form from the core configuration `Config.url` (the Supabase project's HTTPS URL), the fixed bucket, and the path
nyxis determined; the request's URL, headers, and body are not used. The credential (the service_role key) is passed in
a curl configuration on standard input, not as an argument, and does not appear in the process arguments.

- Upload: `POST {url}/storage/v1/object/upload/sign/{bucket}/{object}` → `{"url": "/object/upload/sign/…?token=…"}`.
- Download: `POST {url}/storage/v1/object/sign/{bucket}/{object}` (body `{"expiresIn": 600}`) → `{"signedURL": "…"}`.

The returned URL is relative, following `{url}/storage/v1`, so it is made absolute and returned as `some`. If Storage
reports "object not found" (HTTP 404, or HTTP 400 with `error` equal to `not_found`; `isNotFound`), `none`. Any other
failure (connection, TLS, 5xx, malformed response, body over 64KiB) is an exception: the whole request becomes 503 and
no checked `COMMIT` completes (`PostgresRun.handleStaged_error`: one ROLLBACK attempt after the idle check, its
outcome not stated) (unlike `JwksFetch`, it is
never silently treated as success). The download URL's expiry
is fixed by the core configuration (`expiresIn`, 10 minutes). The upload URL's expiry is determined by Supabase Storage
(the API has no parameter for it, and Supabase fixes it at 2 hours). `sign` repeats the same checks as `Config.parse`
before using the configuration (it does not issue with a `Config` built from values that do not pass the checks). Same
transport policy as the JWKS fetch (by the two definitions of `arguments`; not a theorem): HTTPS only, no redirect
following, 3 seconds to connect and 5 seconds for the whole
transfer, 64KiB body, `--disable` first.
-/
namespace Nyxis.Internal.StorageSign

/-- Storage configuration. The URL is `https://host[:port]` (no path, query, or credentials), the bucket is a string
    usable as a Storage bucket name, and the service_role key is printable ASCII (containing no whitespace, quotes, or
    backslashes). `parse` checks them. -/
structure Config where
  url : String
  bucket : String
  serviceKey : String

/-- The expiry of signed URLs (seconds). Fixed by the core configuration. -/
def expiresIn : Nat := 600

/-- Whether the URL is just an HTTPS DNS host (with an optional numeric port) (same rule as `JwksFetch.urlOfIssuer`). -/
def validUrl (url : String) : Bool :=
  (JwksFetch.urlOfIssuer (url ++ "/auth/v1")).isSome && !url.endsWith "/"

/-- A URL accepted by `validUrl` does not end with `/`, and `JwksFetch.urlOfIssuer` accepts it followed by `/auth/v1`
(so `JwksFetch.urlOfIssuer_some` gives its shape: `https://`, a DNS host, an optional numeric port, nothing else). -/
theorem validUrl_true (url : String) (h : validUrl url = true) :
    (∃ jwks, JwksFetch.urlOfIssuer (url ++ "/auth/v1") = some jwks) ∧ url.endsWith "/" = false := by
  unfold validUrl at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at h
  exact h

/-- A bucket name: alphanumerics, `-`, `_`, `.` (1 to 100 characters). -/
def validBucket (bucket : String) : Bool :=
  bucket.length > 0 && bucket.length ≤ 100 &&
    bucket.toList.all fun c => c.toNat < 128 && (c.isAlphanum || c == '-' || c == '_' || c == '.')

/-- A service_role key: printable ASCII containing no whitespace, `"`, or `\` (so it can be placed as is as a value in
    the curl configuration). -/
def validKey (key : String) : Bool :=
  key.length > 0 && key.length ≤ 4096 &&
    key.toList.all fun c => 33 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\'

/-- Check the three settings and assemble them. `none` if any is invalid. -/
def Config.parse (url bucket key : String) : Option Config :=
  if validUrl url && validBucket bucket && validKey key then some ⟨url, bucket, key⟩ else none

/-- The API path to issue against (relative to `/storage/v1`; `upload` issues an upload, otherwise a download). The
    object path is `table/<primary key>/<name>` as determined by `Nyxis.Db.objectPath` (only alphanumerics, `-`, `_`,
    and `/`), so it can be placed as is. -/
def endpoint (upload : Bool) (bucket object : String) : String :=
  if upload then "/object/upload/sign/" ++ bucket ++ "/" ++ object
  else "/object/sign/" ++ bucket ++ "/" ++ object

/-- The configuration passed to curl on standard input (`--config -`). The credential and the request values do not
    appear in the arguments. -/
def configText (config : Config) (upload : Bool) (object : String) : String :=
  let lines := [
    "url = \"" ++ config.url ++ "/storage/v1" ++ endpoint upload config.bucket object ++ "\"",
    "request = \"POST\"",
    "header = \"Authorization: Bearer " ++ config.serviceKey ++ "\"",
    "header = \"Content-Type: application/json\""] ++
    (if upload then ["data = \"{}\""]
      else ["data = \"{\\\"expiresIn\\\":" ++ toString expiresIn ++ "}\""])
  String.intercalate "\n" lines ++ "\n"

/-- The fixed transport policy: the arguments of `JwksFetch.arguments` without `--fail`, with `--config -` in place of
    `--url` (by the two definitions; not a theorem). The status code is read at the end of the body. -/
def arguments : Array String := #[
  "--disable", "--silent", "--globoff", "--noproxy", "*",
  "--proto", "=https", "--proto-redir", "=https", "--max-redirs", "0",
  "--connect-timeout", "3", "--max-time", "5", "--max-filesize", "65536",
  "--write-out", "\n%{http_code}", "--config", "-"]

/-- Read the signed URL (relative) from the response body: `url` for uploads, `signedURL` for downloads. -/
def relativeUrlOf (upload : Bool) (body : String) : Option String := do
  let json ← (Json.parse body).toOption
  let field := if upload then "url" else "signedURL"
  let value ← json.get? field
  let s ← value.getStr?
  if s.startsWith "/" && !s.contains '\x00' && s.length ≤ 4096 then some s else none

/-- Split curl's output (body + newline + status code) into the status code and the body (`CurlStdin.splitStatus`). -/
def splitOutput (output : String) : Option (Nat × String) := CurlStdin.splitStatus output

/-- What the actual `splitOutput` returns: the status is `String.toNat?` of a string `code`, and the output is exactly
    the body, a line feed and `code` (or `code` alone with an empty body, when the output has no line feed). -/
theorem splitOutput_some (output : String) (status : Nat) (body : String)
    (h : splitOutput output = some (status, body)) :
    ∃ code, code.toNat? = some status ∧ ((output = code ∧ body = "") ∨ output = body ++ "\n" ++ code) :=
  CurlStdin.splitStatus_some output status body h

/-- `splitOutput_some` with the fact that the `code` holds no line feed (`CurlStdin.splitStatus_code`): the body is
    everything before the output's last line feed. -/
theorem splitOutput_code (output : String) (status : Nat) (body : String)
    (h : splitOutput output = some (status, body)) :
    ∃ code, code.toNat? = some status ∧ (∀ c ∈ code.toList, c ≠ '\n') ∧
      ((output = code ∧ body = "") ∨ output = body ++ "\n" ++ code) :=
  CurlStdin.splitStatus_code output status body h

/-- Whether it is Storage's "object not found" response: HTTP 404, or HTTP 400 with the body's `error` equal to
    `not_found` (Supabase Storage returns `{"statusCode":"404","error":"not_found",…}` with HTTP 400 when the object
    does not exist on a download issue). -/
def isNotFound (status : Nat) (body : String) : Bool :=
  status == 404 || (status == 400 &&
    (match (Json.parse body).toOption >>= fun j => j.get? "error" >>= fun v => v.getStr? with
      | some "not_found" => true
      | _ => false))

/-- Issue a signed URL. `some url` is an absolute URL, `none` means the object does not exist (`isNotFound`). Other
    failures are exceptions. -/
def sign (config : Config) (upload : Bool) (object : String) : IO (Option String) := do
  -- Re-check the configuration and the target (do not issue with values that bypassed the check via the constructor, or
  -- with a target that is not a path element).
  unless validUrl config.url && validBucket config.bucket && validKey config.serviceKey do
    throw (IO.userError "storage configuration invalid")
  unless object.length > 0 && object.length ≤ 512 &&
      object.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '-' || c == '_' || c == '/')) do
    throw (IO.userError "storage object path invalid")
  let (code, output) ← CurlStdin.run arguments (configText config upload object)
  unless code == 0 do throw (IO.userError "storage request failed")
  unless output.utf8ByteSize ≤ 65536 do throw (IO.userError "storage response too large")
  let some (status, body) := splitOutput output | throw (IO.userError "storage response unreadable")
  if isNotFound status body then return none
  unless status == 200 do throw (IO.userError "storage request rejected")
  let some relative := relativeUrlOf upload body | throw (IO.userError "storage response unreadable")
  return some (config.url ++ "/storage/v1" ++ relative)

/-! ## What a successful issuance did

Theorems about the actual `sign`. They unfold its definition; nothing is assumed about curl or Storage. -/

/-- The check `sign` applies to the object path before it issues. -/
def validObject (object : String) : Bool :=
  object.length > 0 && object.length ≤ 512 &&
    object.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '-' || c == '_' || c == '/'))

/-- Everything the actual `relativeUrlOf` checked before it returned a value: the body parsed as JSON, the value is the
    string under the key for this kind of issuance (`url` for uploads, `signedURL` for downloads), and that string
    starts with `/`, holds no NUL and is at most 4096 characters long. Which texts `Json.parse` reads as which value
    is `Json.parse_ok_iff`. Not stated: which other characters the string holds (they are Storage's). -/
theorem relativeUrlOf_checks (upload : Bool) (body relative : String) (h : relativeUrlOf upload body = some relative) :
    (∃ json value, (Json.parse body).toOption = some json ∧
      json.get? (if upload then "url" else "signedURL") = some value ∧
      value.getStr? = some relative) ∧
    (∃ rest, relative.toList = '/' :: rest) ∧ (∀ c ∈ relative.toList, c ≠ '\x00') ∧ relative.length ≤ 4096 := by
  unfold relativeUrlOf at h
  simp only [Option.bind_eq_bind] at h
  cases h1 : (Json.parse body).toOption with
  | none => simp [h1] at h
  | some json =>
    simp only [h1, Option.bind_some] at h
    cases h2 : json.get? (if upload = true then "url" else "signedURL") with
    | none => simp [h2] at h
    | some value =>
      simp only [h2, Option.bind_some] at h
      cases h3 : value.getStr? with
      | none => simp [h3] at h
      | some s =>
        simp only [h3, Option.bind_some] at h
        split at h
        · rename_i hc
          cases h
          simp at hc
          obtain ⟨rest, hrest⟩ := hc.1.1
          refine ⟨⟨json, value, rfl, h2, h3⟩, ⟨rest, by simpa using hrest.symm⟩, ?_, hc.2⟩
          intro c hc' hz
          subst hz
          exact hc.1.2 hc'
        · cases h

/-- A relative URL read from a response starts with `/`, so the absolute URL `sign` returns continues the configured
    URL and `/storage/v1` with a path and, under URL syntax (outside Lean), cannot change the host. What the rest of
    the value is depends on Storage. -/
theorem relativeUrlOf_some (upload : Bool) (body relative : String) (h : relativeUrlOf upload body = some relative) :
    relative.startsWith "/" = true := by
  unfold relativeUrlOf at h
  simp only [Option.bind_eq_bind] at h
  cases h1 : (Json.parse body).toOption with
  | none => simp [h1] at h
  | some json =>
    simp only [h1, Option.bind_some] at h
    cases h2 : json.get? (if upload = true then "url" else "signedURL") with
    | none => simp [h2] at h
    | some value =>
      simp only [h2, Option.bind_some] at h
      cases h3 : value.getStr? with
      | none => simp [h3] at h
      | some s =>
        simp only [h3, Option.bind_some] at h
        split at h
        · rename_i hc
          cases h
          simp at hc
          simp [hc.1.1]
        · cases h

/-- An accepted bucket name has 1 to 100 characters, each an ASCII letter or digit, `-`, `_` or `.`. -/
theorem validBucket_chars (bucket : String) (h : validBucket bucket = true) :
    0 < bucket.length ∧ bucket.length ≤ 100 ∧
      ∀ c ∈ bucket.toList, c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '-' ∨ c = '_' ∨ c = '.') := by
  simp only [validBucket, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    gt_iff_lt, or_assoc] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- An accepted service_role key has 1 to 4096 characters, each printable ASCII other than the space (code 33 to 126)
    and none a `"` or a `\`. So it contains no line break. -/
theorem validKey_chars (key : String) (h : validKey key = true) :
    0 < key.length ∧ key.length ≤ 4096 ∧
      ∀ c ∈ key.toList, 33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '"' ∧ c ≠ '\\' := by
  simp only [validKey, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    gt_iff_lt, and_assoc] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- An accepted object path has 1 to 512 characters, each an ASCII letter or digit, `-`, `_` or `/`. -/
theorem validObject_chars (object : String) (h : validObject object = true) :
    0 < object.length ∧ object.length ≤ 512 ∧
      ∀ c ∈ object.toList, c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '-' ∨ c = '_' ∨ c = '/') := by
  simp only [validObject, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    gt_iff_lt, or_assoc] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A configuration `Config.parse` returns holds exactly the three given values, and each passed its check. -/
theorem Config.parse_some (url bucket key : String) (config : Config) (h : Config.parse url bucket key = some config) :
    config = ⟨url, bucket, key⟩ ∧ validUrl url = true ∧ validBucket bucket = true ∧ validKey key = true := by
  unfold Config.parse at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases h
    exact ⟨rfl, hc.1.1, hc.1.2, hc.2⟩
  · cases h

/-- The `Authorization` header that `configText` writes between double quotes without `CurlStdin.quote` is read back
    by `CurlStdin.readQuoted` as exactly `Authorization: Bearer ` followed by the checked key, and the reading stops at
    the closing `"`: a checked key cannot end the value early or continue onto another line of the configuration.
    The `url` line is `url_read`, the fixed lines are `fixed_read`. Not stated: that curl reads its configuration as `readQuoted` does. -/
theorem header_read (key : String) (h : validKey key = true) (rest : List Char) :
    CurlStdin.readQuoted (("Authorization: Bearer " ++ key).toList ++ '"' :: rest) =
      some (("Authorization: Bearer " ++ key).toList, rest) := by
  apply CurlStdin.plain_read
  intro c hc
  simp only [String.toList_append, List.mem_append] at hc
  rcases hc with hc | hc
  · revert c; decide
  · exact (validKey_chars key h).2.2 c hc |>.2.2

/-- Every character of a URL accepted by `validUrl` is ASCII and a letter, a digit, `-`, `.`, `:` or `/`
    (`JwksFetch.urlOfIssuer_chars`), so it holds no quote, backslash, whitespace or line break
    (`JwksFetch.UrlChar.plain`). -/
theorem validUrl_chars (url : String) (h : validUrl url = true) : ∀ c ∈ url.toList, JwksFetch.UrlChar c := by
  obtain ⟨⟨jwks, hj⟩, _⟩ := validUrl_true url h
  intro c hc
  exact JwksFetch.urlOfIssuer_chars _ jwks hj c (by simp [String.toList_append, hc])

private theorem pathChar_plain (c : Char)
    (h : c.isAlphanum = true ∨ c = '-' ∨ c = '_' ∨ c = '.' ∨ c = '/') : c ≠ '"' ∧ c ≠ '\\' := by
  constructor <;> (rintro rfl; revert h; decide)

private theorem fixed_plain (text : String)
    (h : text = "/storage/v1" ∨ text = "/object/upload/sign/" ∨ text = "/object/sign/" ∨ text = "/") :
    ∀ c ∈ text.toList, c ≠ '"' ∧ c ≠ '\\' := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- The `url` line that `configText` writes between double quotes without `CurlStdin.quote` is read back by
    `CurlStdin.readQuoted` as exactly the configured URL, `/storage/v1` and the endpoint, and the reading stops at
    the closing `"`, when the URL, the bucket and the object path passed their checks (which `sign` applies before it
    writes the configuration; `sign_success`). Not stated: that curl reads its configuration as `readQuoted` does. -/
theorem url_read (config : Config) (upload : Bool) (object : String) (rest : List Char)
    (hu : validUrl config.url = true) (hb : validBucket config.bucket = true) (ho : validObject object = true) :
    CurlStdin.readQuoted
        ((config.url ++ "/storage/v1" ++ endpoint upload config.bucket object).toList ++ '"' :: rest) =
      some ((config.url ++ "/storage/v1" ++ endpoint upload config.bucket object).toList, rest) := by
  apply CurlStdin.plain_read
  have hurl : ∀ c ∈ config.url.toList, c ≠ '"' ∧ c ≠ '\\' := fun c hc =>
    let p := JwksFetch.UrlChar.plain c (validUrl_chars _ hu c hc)
    ⟨p.1, p.2.1⟩
  have hbucket : ∀ c ∈ config.bucket.toList, c ≠ '"' ∧ c ≠ '\\' := fun c hc =>
    pathChar_plain c (((validBucket_chars _ hb).2.2 c hc).2.elim .inl
      (fun h => h.elim (fun h => .inr (.inl h)) (fun h => h.elim (fun h => .inr (.inr (.inl h)))
        (fun h => .inr (.inr (.inr (.inl h)))))))
  have hobject : ∀ c ∈ object.toList, c ≠ '"' ∧ c ≠ '\\' := fun c hc =>
    pathChar_plain c (((validObject_chars _ ho).2.2 c hc).2.elim .inl
      (fun h => h.elim (fun h => .inr (.inl h)) (fun h => h.elim (fun h => .inr (.inr (.inl h)))
        (fun h => .inr (.inr (.inr (.inr h)))))))
  intro c hc
  cases upload <;>
    simp only [endpoint, String.toList_append, List.mem_append, ite_true, Bool.false_eq_true, ite_false] at hc
  · rcases hc with (hc | hc) | ((hc | hc) | hc) | hc
    · exact hurl c hc
    · exact fixed_plain _ (.inl rfl) c hc
    · exact fixed_plain _ (.inr (.inr (.inl rfl))) c hc
    · exact hbucket c hc
    · exact fixed_plain _ (.inr (.inr (.inr rfl))) c hc
    · exact hobject c hc
  · rcases hc with (hc | hc) | ((hc | hc) | hc) | hc
    · exact hurl c hc
    · exact fixed_plain _ (.inl rfl) c hc
    · exact fixed_plain _ (.inr (.inl rfl)) c hc
    · exact hbucket c hc
    · exact fixed_plain _ (.inr (.inr (.inr rfl))) c hc
    · exact hobject c hc

/-- The lines of `configText`, by name: `url`, `request`, the `Authorization` header, the `Content-Type` header and
    `data`, in this order. (`configText` writes the same list inline; `configText_lines`.) -/
def configLines (config : Config) (upload : Bool) (object : String) : List String :=
  ["url = \"" ++ config.url ++ "/storage/v1" ++ endpoint upload config.bucket object ++ "\"",
   "request = \"POST\"",
   "header = \"Authorization: Bearer " ++ config.serviceKey ++ "\"",
   "header = \"Content-Type: application/json\"",
   if upload then "data = \"{}\"" else "data = \"{\\\"expiresIn\\\":600}\""]

/-- The actual `configText` is the five lines of `configLines` joined by line feeds, followed by one more line feed. -/
theorem configText_lines (config : Config) (upload : Bool) (object : String) :
    configText config upload object = String.intercalate "\n" (configLines config upload object) ++ "\n" ∧
      (configLines config upload object).length = 5 := by
  cases upload
  · refine ⟨?_, rfl⟩
    have : toString expiresIn = "600" := by decide
    simp [configText, configLines, this]
  · exact ⟨rfl, rfl⟩

/-- When the URL, the bucket, the key and the object path passed their checks (which `sign` applies before it writes
    the configuration; `sign_success`), no line of the configuration contains a line feed or a carriage return: every
    value stays on the line it was written on. -/
theorem configLines_no_line_break (config : Config) (upload : Bool) (object : String)
    (hu : validUrl config.url = true) (hb : validBucket config.bucket = true)
    (hk : validKey config.serviceKey = true) (ho : validObject object = true)
    (line : String) (hl : line ∈ configLines config upload object) (x : Char) (hx : x ∈ line.toList) :
    x ≠ '\n' ∧ x ≠ '\r' := by
  have hurl : ∀ c ∈ config.url.toList, c ≠ '\n' ∧ c ≠ '\r' := fun c hc =>
    let p := JwksFetch.UrlChar.plain c (validUrl_chars _ hu c hc)
    ⟨p.2.2.2.1, p.2.2.2.2.1⟩
  have path : ∀ c : Char, c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '-' ∨ c = '_' ∨ c = '.' ∨ c = '/') →
      c ≠ '\n' ∧ c ≠ '\r' := by
    intro c h
    constructor <;> (rintro rfl; revert h; decide)
  have hbucket : ∀ c ∈ config.bucket.toList, c ≠ '\n' ∧ c ≠ '\r' := fun c hc =>
    let p := (validBucket_chars _ hb).2.2 c hc
    path c ⟨p.1, p.2.elim .inl (fun h => h.elim (fun h => .inr (.inl h)) (fun h => h.elim (fun h => .inr (.inr (.inl h)))
        (fun h => .inr (.inr (.inr (.inl h))))))⟩
  have hobject : ∀ c ∈ object.toList, c ≠ '\n' ∧ c ≠ '\r' := fun c hc =>
    let p := (validObject_chars _ ho).2.2 c hc
    path c ⟨p.1, p.2.elim .inl (fun h => h.elim (fun h => .inr (.inl h)) (fun h => h.elim (fun h => .inr (.inr (.inl h)))
        (fun h => .inr (.inr (.inr (.inr h))))))⟩
  have hkey : ∀ c ∈ config.serviceKey.toList, c ≠ '\n' ∧ c ≠ '\r' := by
    intro c hc
    have p := (validKey_chars _ hk).2.2 c hc
    constructor <;> (rintro rfl; revert p; decide)
  have fixed : ∀ text : String, text ∈ ["url = \"", "/storage/v1", "/object/upload/sign/", "/object/sign/", "/", "\"",
      "request = \"POST\"", "header = \"Authorization: Bearer ", "header = \"Content-Type: application/json\"",
      "data = \"{}\"", "data = \"{\\\"expiresIn\\\":600}\""] → ∀ c ∈ text.toList, c ≠ '\n' ∧ c ≠ '\r' := by decide
  simp only [configLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with hl | hl | hl | hl | hl
  · subst hl
    cases upload <;>
      simp only [endpoint, String.toList_append, List.mem_append, ite_true, Bool.false_eq_true, ite_false] at hx
    · rcases hx with (((hx | hx) | hx) | ((hx | hx) | hx) | hx) | hx
      · exact fixed _ (by decide) x hx
      · exact hurl x hx
      · exact fixed _ (by decide) x hx
      · exact fixed _ (by decide) x hx
      · exact hbucket x hx
      · exact fixed _ (by decide) x hx
      · exact hobject x hx
      · exact fixed _ (by decide) x hx
    · rcases hx with (((hx | hx) | hx) | ((hx | hx) | hx) | hx) | hx
      · exact fixed _ (by decide) x hx
      · exact hurl x hx
      · exact fixed _ (by decide) x hx
      · exact fixed _ (by decide) x hx
      · exact hbucket x hx
      · exact fixed _ (by decide) x hx
      · exact hobject x hx
      · exact fixed _ (by decide) x hx
  · subst hl; exact fixed _ (by decide) x hx
  · subst hl
    simp only [String.toList_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact fixed _ (by decide) x hx
    · exact hkey x hx
    · exact fixed _ (by decide) x hx
  · subst hl; exact fixed _ (by decide) x hx
  · subst hl; cases upload
    · exact fixed _ (by decide) x hx
    · exact fixed _ (by decide) x hx

/-- The fixed values of the `request` line, the `Content-Type` header line and the `data` line (the two forms: upload
    and download) are read back by `CurlStdin.readQuoted` as `POST`, `Content-Type: application/json`, `{}` and
    `{"expiresIn":600}`, and the reading stops at the closing `"`. Not stated: that curl reads its configuration as
    `readQuoted` does. -/
theorem fixed_read (rest : List Char) :
    CurlStdin.readQuoted ("POST".toList ++ '"' :: rest) = some ("POST".toList, rest) ∧
    CurlStdin.readQuoted ("Content-Type: application/json".toList ++ '"' :: rest) =
      some ("Content-Type: application/json".toList, rest) ∧
    CurlStdin.readQuoted ("{}".toList ++ '"' :: rest) = some ("{}".toList, rest) ∧
    CurlStdin.readQuoted ("{\\\"expiresIn\\\":600}".toList ++ '"' :: rest) =
      some ("{\"expiresIn\":600}".toList, rest) := by
  refine ⟨CurlStdin.plain_read _ _ (by decide), CurlStdin.plain_read _ _ (by decide),
    CurlStdin.plain_read _ _ (by decide), ?_⟩
  have h := CurlStdin.escape_read "{\"expiresIn\":600}".toList rest
  have e : "{\"expiresIn\":600}".toList.flatMap CurlStdin.escape = "{\\\"expiresIn\\\":600}".toList := by decide
  rw [e] at h
  exact h

/-- Under the same checks the configuration text holds exactly five line feeds: the four that join the five lines and
    the final one. So the text has the five lines of `configLines` and no other. Not stated: that curl reads one
    option per line. -/
theorem configText_line_feeds (config : Config) (upload : Bool) (object : String)
    (hu : validUrl config.url = true) (hb : validBucket config.bucket = true)
    (hk : validKey config.serviceKey = true) (ho : validObject object = true) :
    (configText config upload object).toList.count '\n' = 5 := by
  have h := configLines_no_line_break config upload object hu hb hk ho
  have z : ∀ line ∈ configLines config upload object, line.toList.count '\n' = 0 := fun line hl =>
    List.count_eq_zero.mpr (fun hx => (h line hl _ hx).1 rfl)
  rw [(configText_lines config upload object).1]
  simp only [configLines, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at z
  obtain ⟨z1, z2, z3, z4, z5⟩ := z
  simp only [String.toList_append, List.count_append] at z1 z3
  cases upload <;>
    simp [configLines, List.count_append] <;> omega

/-- When `isNotFound` holds, the status is 404, or it is 400 and the body parses as JSON whose `error` is the string
    `not_found`. -/
theorem isNotFound_true (status : Nat) (body : String) (h : isNotFound status body = true) :
    status = 404 ∨ (status = 400 ∧
      ((Json.parse body).toOption >>= fun j => j.get? "error" >>= fun v => v.getStr?) =
        some "not_found") := by
  unfold isNotFound at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · refine .inr ⟨h1, ?_⟩
    split at h2
    · assumption
    · cases h2

/-- If the actual `sign` completes successfully, then the configuration and the object path passed its checks, and
    curl was started exactly once, with the fixed `arguments` and with the configuration text `configText` built from
    the configuration, the kind and the object path only, and exited with code 0. The result is `none` only when the
    response was Storage's "not found", and otherwise it is the configured URL followed by `/storage/v1` and the
    relative URL read from a 200 response. The premise is only the successful completion of `sign` itself. Not stated:
    what curl sends for the configuration text, what Storage does and returns, and that the output is curl's (these
    are the child process and the network). -/
theorem sign_success (config : Config) (upload : Bool) (object : String) (w w' : Void IO.RealWorld)
    (r : Option String) (h : sign config upload object w = .ok r w') :
    validUrl config.url = true ∧ validBucket config.bucket = true ∧ validKey config.serviceKey = true ∧
    validObject object = true ∧
    ∃ output status body,
      CurlStdin.run arguments (configText config upload object) w = .ok (0, output) w' ∧
      splitOutput output = some (status, body) ∧
      ((r = none ∧ isNotFound status body = true) ∨
       (∃ relative, status = 200 ∧ relativeUrlOf upload body = some relative ∧
          r = some (config.url ++ "/storage/v1" ++ relative))) := by
  unfold sign at h
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc1 =>
  try dsimp only at h
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc2 =>
  try dsimp only at h
  obtain ⟨⟨code, output⟩, w3, hrun, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  try dsimp only at h
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc3 =>
  try dsimp only at h
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc4 =>
  try dsimp only at h
  simp only [Bool.and_eq_true] at hc1
  have hcode : code = 0 := by simpa using hc3
  subst hcode
  refine ⟨hc1.1.1, hc1.1.2, hc1.2, hc2, ?_⟩
  rcases hs : splitOutput output with _ | ⟨status, body⟩
  · simp only [hs] at h; cases h
  · simp only [hs] at h
    cases hn : isNotFound status body with
    | true =>
      simp only [hn, ↓reduceIte] at h
      change EST.Out.ok none w3 = EST.Out.ok r w' at h
      cases h
      exact ⟨output, status, body, hrun, hs, Or.inl ⟨rfl, hn⟩⟩
    | false =>
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      case isFalse => exact (IOTrace.throw_bind h).elim
      case isTrue hc5 =>
      try dsimp only at h
      rcases hr : relativeUrlOf upload body with _ | relative
      · simp only [hr] at h; cases h
      · simp only [hr] at h
        change EST.Out.ok _ w3 = EST.Out.ok r w' at h
        cases h
        exact ⟨output, status, body, hrun, hs, Or.inr ⟨relative, by simpa using hc5, hr, rfl⟩⟩

/-! ## What a failed issuance did

The other direction of `sign_success`, for the actual `sign`. Nothing is assumed about curl or Storage. -/

/-- If the actual `sign` ends with an error, it stopped at one of these places. (1) The configuration did not
    pass its checks: the fixed error, the IO state unchanged — curl was not started. (2) The object path did not pass
    `validObject`: the fixed error, the IO state unchanged — curl was not started. (3) The one run of curl, with the
    fixed `arguments` and the configuration text `configText` of the configuration, the kind and the object path,
    itself ended with that error. (4) That one run of curl returned, and `sign` did nothing further (the final IO
    state is the one curl left) and rejected what it returned with a fixed error: a non-zero exit code, an output over
    the size limit, an output `splitOutput` cannot read, a status other than 200 that is not Storage's "not found", or
    a 200 response without the relative URL. So a failed `sign` started curl at most once, with the same arguments and
    configuration text as a successful one, and its error is the one of `CurlStdin.run` or one of six fixed texts,
    which carry nothing of the response. The premise is only that `sign` ended with an error. Not stated: what curl sent before it
    failed or was rejected, and what Storage did (a failed `sign` may have left a signed URL issued on the Storage
    side; the URL is not returned to anyone). -/
theorem sign_error (config : Config) (upload : Bool) (object : String) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : sign config upload object w = .error e w') :
    (w' = w ∧ (validUrl config.url && validBucket config.bucket && validKey config.serviceKey) = false ∧
      e = IO.userError "storage configuration invalid") ∨
    (w' = w ∧ validObject object = false ∧ e = IO.userError "storage object path invalid") ∨
    (validObject object = true ∧ CurlStdin.run arguments (configText config upload object) w = .error e w') ∨
    (validObject object = true ∧ ∃ code output,
      CurlStdin.run arguments (configText config upload object) w = .ok (code, output) w' ∧
      ((code ≠ 0 ∧ e = IO.userError "storage request failed") ∨
       (code = 0 ∧ ¬ output.utf8ByteSize ≤ 65536 ∧ e = IO.userError "storage response too large") ∨
       (code = 0 ∧ splitOutput output = none ∧ e = IO.userError "storage response unreadable") ∨
       (code = 0 ∧ ∃ status body, splitOutput output = some (status, body) ∧ isNotFound status body = false ∧
          ((status ≠ 200 ∧ e = IO.userError "storage request rejected") ∨
           (status = 200 ∧ relativeUrlOf upload body = none ∧ e = IO.userError "storage response unreadable"))))) := by
  unfold sign at h
  split at h
  case isFalse hc1 =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact .inl ⟨rfl, Bool.eq_false_iff.mpr hc1, rfl⟩
  case isTrue hc1 =>
  try dsimp only at h
  split at h
  case isFalse hc2 =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact .inr (.inl ⟨rfl, Bool.eq_false_iff.mpr hc2, rfl⟩)
  case isTrue hc2 =>
  try dsimp only at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hrun | ⟨⟨code, output⟩, w3, hrun, h⟩
  · exact .inr (.inr (.inl ⟨hc2, hrun⟩))
  try dsimp only at h
  refine .inr (.inr (.inr ⟨hc2, code, output, ?_⟩))
  split at h
  case isFalse hc3 =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact ⟨hrun, .inl ⟨by simpa using hc3, rfl⟩⟩
  case isTrue hc3 =>
  try dsimp only at h
  have hcode : code = 0 := by simpa using hc3
  split at h
  case isFalse hc4 =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact ⟨hrun, .inr (.inl ⟨hcode, hc4, rfl⟩)⟩
  case isTrue hc4 =>
  try dsimp only at h
  rcases hs : splitOutput output with _ | ⟨status, body⟩
  · simp only [hs] at h
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact ⟨hrun, .inr (.inr (.inl ⟨hcode, rfl, rfl⟩))⟩
  · simp only [hs] at h
    cases hn : isNotFound status body with
    | true =>
      simp only [hn, ↓reduceIte] at h
      change EST.Out.ok _ _ = EST.Out.error _ _ at h
      cases h
    | false =>
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      case isFalse hc5 =>
        obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
        exact ⟨hrun, .inr (.inr (.inr ⟨hcode, status, body, rfl, hn, .inl ⟨by simpa using hc5, rfl⟩⟩))⟩
      case isTrue hc5 =>
      try dsimp only at h
      rcases hr : relativeUrlOf upload body with _ | relative
      · simp only [hr] at h
        obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
        exact ⟨hrun, .inr (.inr (.inr ⟨hcode, status, body, rfl, hn, .inr ⟨by simpa using hc5, hr, rfl⟩⟩))⟩
      · simp only [hr] at h
        change EST.Out.ok _ _ = EST.Out.error _ _ at h
        cases h

/-! ## The converses: when the actual `sign` returns and when it fails -/

/-- `sign_success` with the size check named, and its converse: the actual `sign` returns `r` at the state `w'` exactly
    when the configuration passed `validUrl` / `validBucket` / `validKey`, the object path passed `validObject`, the
    one run of curl through `CurlStdin.run` with the fixed `arguments` and the text `configText config upload object`
    ended from `w` to `w'` with code 0 and an output of at most 65536 bytes that `splitOutput` reads, and either the
    reply is Storage's "not found" and `r` is `none`, or it is not, the status is 200 and `r` is the configured URL
    followed by `/storage/v1` and the relative URL `relativeUrlOf` reads from the body. So these checks and the
    equation of the one run determine the result and the final IO state. Not included: what curl sends for the
    configuration text, that the output is curl's, and what Storage does and returns. -/
theorem sign_ok_iff (config : Config) (upload : Bool) (object : String) (w w' : Void IO.RealWorld)
    (r : Option String) :
    sign config upload object w = .ok r w' ↔
      validUrl config.url = true ∧ validBucket config.bucket = true ∧ validKey config.serviceKey = true ∧
      validObject object = true ∧
      ∃ output status body,
        CurlStdin.run arguments (configText config upload object) w = .ok (0, output) w' ∧
        output.utf8ByteSize ≤ 65536 ∧ splitOutput output = some (status, body) ∧
        ((r = none ∧ isNotFound status body = true) ∨
         (∃ relative, isNotFound status body = false ∧ status = 200 ∧
            relativeUrlOf upload body = some relative ∧ r = some (config.url ++ "/storage/v1" ++ relative))) := by
  constructor
  · intro h
    unfold sign at h
    split at h
    case isFalse => exact (IOTrace.throw_bind h).elim
    case isTrue hc1 =>
    try dsimp only at h
    split at h
    case isFalse => exact (IOTrace.throw_bind h).elim
    case isTrue hc2 =>
    try dsimp only at h
    obtain ⟨⟨code, output⟩, w3, hrun, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    try dsimp only at h
    split at h
    case isFalse => exact (IOTrace.throw_bind h).elim
    case isTrue hc3 =>
    try dsimp only at h
    split at h
    case isFalse => exact (IOTrace.throw_bind h).elim
    case isTrue hc4 =>
    try dsimp only at h
    simp only [Bool.and_eq_true] at hc1
    have hcode : code = 0 := by simpa using hc3
    subst hcode
    refine ⟨hc1.1.1, hc1.1.2, hc1.2, hc2, ?_⟩
    rcases hs : splitOutput output with _ | ⟨status, body⟩
    · simp only [hs] at h; cases h
    · simp only [hs] at h
      cases hn : isNotFound status body with
      | true =>
        simp only [hn, ↓reduceIte] at h
        change EST.Out.ok none w3 = EST.Out.ok r w' at h
        cases h
        exact ⟨output, status, body, hrun, hc4, hs, Or.inl ⟨rfl, hn⟩⟩
      | false =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        case isFalse => exact (IOTrace.throw_bind h).elim
        case isTrue hc5 =>
        try dsimp only at h
        rcases hr : relativeUrlOf upload body with _ | relative
        · simp only [hr] at h; cases h
        · simp only [hr] at h
          change EST.Out.ok _ w3 = EST.Out.ok r w' at h
          cases h
          exact ⟨output, status, body, hrun, hc4, hs, Or.inr ⟨relative, hn, by simpa using hc5, hr, rfl⟩⟩
  · rintro ⟨h1, h2, h3, h4, output, status, body, hrun, hsize, hs, hcase⟩
    unfold validObject at h4
    unfold sign
    simp only [h1, h2, h3, h4, Bool.and_self, ↓reduceIte]
    rw [IOTrace.bind_of_ok hrun]
    simp only [beq_self_eq_true, hsize, ↓reduceIte]
    simp only [hs]
    rcases hcase with ⟨rfl, hn⟩ | ⟨relative, hn, rfl, hr, rfl⟩
    · simp only [hn, ↓reduceIte]
      rfl
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      simp only [hr]
      rfl

/-- A failed `sign`, as an equivalence (`sign_error` with the checks already passed named in every case, and the
    converse): the actual `sign` ends with the error `e` at the state `w'` exactly in one of these cases. The
    configuration did not pass its checks: the fixed error, the IO state unchanged. Otherwise the configuration
    passed, and: the object path did not pass `validObject` (the fixed error, the state unchanged); or it passed and
    the one run of curl ended with `e` from `w` to `w'`; or it passed, that run returned from `w` to `w'`, and what
    it returned was rejected with a fixed error — a non-zero exit code; code 0 and an output over 65536 bytes; code
    0, an output within the limit that `splitOutput` cannot read; or code 0, an output within the limit that is read
    as a status and a body that are not Storage's "not found", with a status other than 200, or with the status 200
    and no relative URL in the body. Not included: what curl sent before it failed or was rejected, and what Storage
    did. -/
theorem sign_error_iff (config : Config) (upload : Bool) (object : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    sign config upload object w = .error e w' ↔
    (w' = w ∧ (validUrl config.url && validBucket config.bucket && validKey config.serviceKey) = false ∧
      e = IO.userError "storage configuration invalid") ∨
    ((validUrl config.url && validBucket config.bucket && validKey config.serviceKey) = true ∧
     ((w' = w ∧ validObject object = false ∧ e = IO.userError "storage object path invalid") ∨
      (validObject object = true ∧ CurlStdin.run arguments (configText config upload object) w = .error e w') ∨
      (validObject object = true ∧ ∃ code output,
        CurlStdin.run arguments (configText config upload object) w = .ok (code, output) w' ∧
        ((code ≠ 0 ∧ e = IO.userError "storage request failed") ∨
         (code = 0 ∧ ¬ output.utf8ByteSize ≤ 65536 ∧ e = IO.userError "storage response too large") ∨
         (code = 0 ∧ output.utf8ByteSize ≤ 65536 ∧
           ((splitOutput output = none ∧ e = IO.userError "storage response unreadable") ∨
            (∃ status body, splitOutput output = some (status, body) ∧ isNotFound status body = false ∧
              ((status ≠ 200 ∧ e = IO.userError "storage request rejected") ∨
               (status = 200 ∧ relativeUrlOf upload body = none ∧
                 e = IO.userError "storage response unreadable"))))))))) := by
  constructor
  · intro h
    unfold sign at h
    split at h
    case isFalse hc1 =>
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
      exact .inl ⟨rfl, Bool.eq_false_iff.mpr hc1, rfl⟩
    case isTrue hc1 =>
    try dsimp only at h
    refine .inr ⟨hc1, ?_⟩
    split at h
    case isFalse hc2 =>
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
      exact .inl ⟨rfl, Bool.eq_false_iff.mpr hc2, rfl⟩
    case isTrue hc2 =>
    try dsimp only at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hrun | ⟨⟨code, output⟩, w3, hrun, h⟩
    · exact .inr (.inl ⟨hc2, hrun⟩)
    try dsimp only at h
    refine .inr (.inr ⟨hc2, code, output, ?_⟩)
    split at h
    case isFalse hc3 =>
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
      exact ⟨hrun, .inl ⟨by simpa using hc3, rfl⟩⟩
    case isTrue hc3 =>
    try dsimp only at h
    have hcode : code = 0 := by simpa using hc3
    split at h
    case isFalse hc4 =>
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
      exact ⟨hrun, .inr (.inl ⟨hcode, hc4, rfl⟩)⟩
    case isTrue hc4 =>
    try dsimp only at h
    rcases hs : splitOutput output with _ | ⟨status, body⟩
    · simp only [hs] at h
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
      exact ⟨hrun, .inr (.inr ⟨hcode, hc4, .inl ⟨rfl, rfl⟩⟩)⟩
    · simp only [hs] at h
      cases hn : isNotFound status body with
      | true =>
        simp only [hn, ↓reduceIte] at h
        change EST.Out.ok _ _ = EST.Out.error _ _ at h
        cases h
      | false =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        case isFalse hc5 =>
          obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
          exact ⟨hrun, .inr (.inr ⟨hcode, hc4,
            .inr ⟨status, body, rfl, hn, .inl ⟨by simpa using hc5, rfl⟩⟩⟩)⟩
        case isTrue hc5 =>
        try dsimp only at h
        rcases hr : relativeUrlOf upload body with _ | relative
        · simp only [hr] at h
          obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
          exact ⟨hrun, .inr (.inr ⟨hcode, hc4,
            .inr ⟨status, body, rfl, hn, .inr ⟨by simpa using hc5, hr, rfl⟩⟩⟩)⟩
        · simp only [hr] at h
          change EST.Out.ok _ _ = EST.Out.error _ _ at h
          cases h
  · rintro (⟨rfl, hc, rfl⟩ | ⟨hc, hrest⟩)
    · unfold sign
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold sign
      simp only [hc, ↓reduceIte]
      rcases hrest with ⟨rfl, ho, rfl⟩ | ⟨ho, hrun⟩ | ⟨ho, code, output, hrun, hcase⟩
      · unfold validObject at ho
        simp only [ho, Bool.false_eq_true, ↓reduceIte]
        rfl
      · unfold validObject at ho
        simp only [ho, ↓reduceIte]
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hrun)
      · unfold validObject at ho
        simp only [ho, ↓reduceIte]
        rw [IOTrace.bind_of_ok hrun]
        rcases hcase with ⟨hne, rfl⟩ | ⟨rfl, hbig, rfl⟩ | ⟨rfl, hsize, hcase⟩
        · have hb : (code == 0) = false := by simpa using hne
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          rfl
        · simp only [beq_self_eq_true, hbig, ↓reduceIte]
          rfl
        · simp only [beq_self_eq_true, hsize, ↓reduceIte]
          rcases hcase with ⟨hs, rfl⟩ | ⟨status, body, hs, hn, hcase⟩
          · simp only [hs]
            rfl
          · simp only [hs, hn, Bool.false_eq_true, ↓reduceIte]
            rcases hcase with ⟨hne, rfl⟩ | ⟨rfl, hr, rfl⟩
            · have hb : (status == 200) = false := by simpa using hne
              simp only [hb, Bool.false_eq_true, ↓reduceIte]
              rfl
            · simp only [beq_self_eq_true, ↓reduceIte]
              simp only [hr]
              rfl

end Nyxis.Internal.StorageSign
