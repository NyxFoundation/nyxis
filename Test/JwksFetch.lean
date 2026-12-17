import Nyxis.Internal.JwksFetch

open Nyxis.Internal.JwksFetch

#guard urlOfIssuer "https://example.supabase.co/auth/v1" ==
  some "https://example.supabase.co/auth/v1/.well-known/jwks.json"
#guard urlOfIssuer "https://localhost:443/auth/v1" ==
  some "https://localhost:443/auth/v1/.well-known/jwks.json"
#guard (["http://example.com/auth/v1", "https://user@example.com/auth/v1",
  "https://example.com/auth/v1/", "https://example.com/auth/v1?x=1",
  "https://example.com/auth/v1#x", "https://example.com:0/auth/v1",
  "https://example.com:65536/auth/v1", "https://example.com:x/auth/v1",
  "https://-host/auth/v1", "https://host../auth/v1", "https://[::1]/auth/v1",
  "https://host%2ecom/auth/v1", "https://ho st/auth/v1", "https://host\n/auth/v1",
  "https://host\\other/auth/v1", "https://host/auth/v1\x00",
  "https://{host,other}/auth/v1", "--insecure"].all (urlOfIssuer · == none))

/-- `urlOfIssuer` as it was written before, with the library's `String.splitOn` on a string separator. Kept here only
to compare: the definition in use splits with `pieces` (on a character), about which theorems are stated. -/
def urlOfIssuerSplitOn (issuer : String) : Option String := do
  let some rest := issuer.dropPrefix? "https://" | none
  let parts := rest.toString.splitOn "/"
  let [authority, "auth", "v1"] := parts | none
  let hostPort := authority.splitOn ":"
  let host ← match hostPort with
    | [host] => some host
    | [host, port] => do
      if port.isEmpty || !port.toList.all Char.isDigit then none else do
        let n ← port.toNat?
        if n == 0 || n > 65535 then none else some host
    | _ => none
  let labels := host.splitOn "."
  if host.length > 253 || !labels.all (fun label =>
      !label.isEmpty && label.length <= 63 &&
      label.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '-')) &&
      !label.startsWith "-" && !label.endsWith "-") then none
  else some (issuer ++ "/.well-known/jwks.json")

/-- Every text over the alphabet of at most the given length. -/
def words (alphabet : List Char) : Nat → List String
  | 0 => [""]
  | n + 1 => "" :: (words alphabet n).flatMap fun w => alphabet.map fun c => String.singleton c ++ w

-- `pieces` and `String.splitOn` agree on every text of at most 8 characters over a letter, the separator and a
-- two-byte character, for each of the three separators.
#guard ['/', ':', '.'].all fun sep =>
  (words ['a', sep, 'é'] 8).all fun w => pieces w sep == w.splitOn (String.singleton sep)
-- The two definitions agree on every authority of at most 6 characters over the characters the checks tell apart,
-- with the fixed path, and on every tail of at most 6 characters after `https://`.
#guard (words ['a', '1', '0', '-', '.', ':', '/'] 6).all fun w =>
  urlOfIssuer ("https://" ++ w ++ "/auth/v1") == urlOfIssuerSplitOn ("https://" ++ w ++ "/auth/v1") &&
  urlOfIssuer ("https://" ++ w) == urlOfIssuerSplitOn ("https://" ++ w)
#guard (words ['a', '1', '0', '-', '.', ':', '/'] 6).any fun w => (urlOfIssuer ("https://" ++ w ++ "/auth/v1")).isSome
#guard ["", "https://", "https:/", "https://a.b:65535/auth/v1", "https://a.b:65536/auth/v1", "https://a:1:2/auth/v1",
    "https://example.supabase.co/auth/v1", "https://example.supabase.co//auth/v1", "https://é.example/auth/v1",
    "https://example.com/auth/v1/", "https://user@example.com/auth/v1", "https://a..b/auth/v1",
    "https://" ++ String.ofList (List.replicate 64 'a') ++ ".example/auth/v1",
    "https://" ++ ".".intercalate (List.replicate 4 (String.ofList (List.replicate 63 'a'))) ++ "/auth/v1",
    "https://" ++ ".".intercalate (List.replicate 3 (String.ofList (List.replicate 63 'a'))) ++ ".example/auth/v1"].all
  fun issuer => urlOfIssuer issuer == urlOfIssuerSplitOn issuer
#guard supportedVersion "curl 8.4.0 (test)"
#guard supportedVersion "curl 8.5.0-2ubuntu1 (test)"
#guard supportedVersion "curl 8.7.1-DEV (test)"
#guard supportedVersion "curl 9.0.0 (test)"
#guard !supportedVersion "curl 8.3.9 (test)"
#guard !supportedVersion "curl 7.99.0 (test)"
#guard !supportedVersion "curl nonsense"
#guard documentOfOutput 0 "{\"keys\":[]}\n200" == some "{\"keys\":[]}"
#guard documentOfOutput 0 "a\n200\nb\n200" == some "a\n200\nb"
#guard documentOfOutput 0 "\n200" == none
#guard documentOfOutput 0 "{}\n201" == none
#guard documentOfOutput 0 "{}\n302" == none
#guard documentOfOutput 28 "{}\n200" == none
#guard documentOfOutput 0 (String.ofList (List.replicate 65536 'x') ++ "\n200") |>.isSome
#guard documentOfOutput 0 (String.ofList (List.replicate 65537 'x') ++ "\n200") == none
#guard documentOfOutput 0 (String.ofList (List.replicate 32769 'é') ++ "\n200") == none

/-- Transport probe only; not an application or HTTP API. CA and executable
configuration are inherited from the test process's deployment environment. -/
def main (args : List String) : IO Unit := do
  let [issuer] := args | throw (IO.userError "expected issuer")
  let result ← fetch issuer
  IO.println (if result.isSome then "accepted" else "rejected")
