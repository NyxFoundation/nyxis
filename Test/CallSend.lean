import Nyxis.Internal.CallSend

/-!
# Test.CallSend — the pure parts of the connection layer for external API calls

Checks with `#guard` the lenient decoding of responses (`CallSend.decode`: only missing declared keys and type
mismatches are rejected, extra keys are dropped, and a `null` under an optional key is the key being absent), the body
JSON and its form-encoded text, the curl configuration (the authentication header, the idempotency header and the body
are placed only inside the configuration), and the splitting of curl's output. Actual sending (HTTPS to a
mock API) is done in the integration tests (`Test.ExternalCalls` and `scripts/check-external-calls.py`).
-/

namespace Test.CallSend

open Cedar.Spec
open Cedar.Data
open Nyxis.Db
open Nyxis.Internal.CallSend

def strV (s : String) : Value := .prim (.string s)
def intV (n : Int) : Value := .prim (.int (Int64.ofInt n))

def chargeTy : Cedar.Validation.CedarType :=
  .record (Map.make [("id", .required .string), ("status", .required .string),
    ("meta", .optional (.record (Map.make [("n", .required .int)]))),
    ("tags", .optional (.set .string)), ("when", .optional (.ext .datetime)), ("owner", .optional (.entity ⟨"User", []⟩))])

def parse (s : String) : Nyxis.Internal.Json := (Nyxis.Internal.Json.parse s).toOption.getD .null

-- Only the declared keys remain; extra keys are dropped
#guard decode chargeTy (parse "{\"id\":\"ch_1\",\"status\":\"ok\",\"extra\":[1,2]}")
  == some (.record (Map.make [("id", strV "ch_1"), ("status", strV "ok")]))
-- Optional keys are decoded if present and absent otherwise. Nesting, sets, datetimes, entity references
#guard decode chargeTy (parse "{\"id\":\"c\",\"status\":\"s\",\"meta\":{\"n\":7,\"x\":1},\"tags\":[\"a\",\"b\",\"a\"],\"when\":1700000000000,\"owner\":\"alice\"}")
  == some (.record (Map.make [("id", strV "c"), ("status", strV "s"), ("meta", .record (Map.make [("n", intV 7)])),
    ("tags", .set (Set.make [strV "a", strV "b"])), ("when", .ext (.datetime ⟨1700000000000⟩)),
    ("owner", .prim (.entityUID ⟨⟨"User", []⟩, "alice"⟩))]))
-- Missing non-optional keys and type mismatches (top level, nested, set elements) are rejected
#guard decode chargeTy (parse "{\"id\":\"ch_1\"}") == none
#guard decode chargeTy (parse "{\"id\":1,\"status\":\"ok\"}") == none
#guard decode chargeTy (parse "{\"id\":\"c\",\"status\":\"s\",\"meta\":{\"n\":\"seven\"}}") == none
#guard decode chargeTy (parse "{\"id\":\"c\",\"status\":\"s\",\"meta\":{}}") == none
#guard decode chargeTy (parse "{\"id\":\"c\",\"status\":\"s\",\"tags\":[\"a\",1]}") == none
-- Non-object responses and null are rejected
#guard decode chargeTy (parse "[1]") == none
#guard decode chargeTy (parse "null") == none
#guard decode chargeTy (parse "{\"id\":null,\"status\":\"s\"}") == none
-- A `null` under a key declared optional is the key being absent (top level and nested); a `null` under a required
-- key (top level, nested) and a `null` set element are still mismatches
#guard decode chargeTy (parse "{\"id\":\"c\",\"status\":\"s\",\"meta\":null,\"tags\":null,\"when\":null,\"owner\":null}")
  == some (.record (Map.make [("id", strV "c"), ("status", strV "s")]))
#guard decode chargeTy (parse "{\"id\":\"c\",\"status\":null}") == none
#guard decode chargeTy (parse "{\"id\":\"c\",\"status\":\"s\",\"meta\":{\"n\":null}}") == none
#guard decode chargeTy (parse "{\"id\":\"c\",\"status\":\"s\",\"tags\":[null]}") == none
#guard decode (.record (Map.make [("a", .optional (.record (Map.make [("b", .optional .int), ("c", .required .string)])))]))
    (parse "{\"a\":{\"b\":null,\"c\":\"x\"}}")
  == some (.record (Map.make [("a", .record (Map.make [("c", strV "x")]))]))
-- A declared attribute list that repeats a key and is not sorted (not a well-formed map): every declared entry is read
-- in order, and a required one that is missing still rejects
#guard decode (.record (Map.mk [("b", .optional .string), ("a", .required .int), ("b", .optional (.entity ⟨"U", []⟩))]))
    (parse "{\"a\":1,\"b\":\"x\",\"z\":true}")
  == some (.record (Map.make [("a", intV 1), ("b", strV "x")]))
#guard decode (.record (Map.mk [("b", .optional .string), ("a", .required .int)])) (parse "{\"b\":\"x\"}") == none
-- Nested sets of records: each element is decoded at the element type; an empty record type accepts any object
#guard decode (.set (.set (.record (Map.make [("n", .required .int)])))) (parse "[[{\"n\":1,\"x\":2}],[]]")
  == some (.set (Set.make [.set (Set.make [.record (Map.make [("n", intV 1)])]), .set (Set.make [])]))
#guard decode (.record (Map.make [])) (parse "{\"x\":1}") == some (.record (Map.make []))
#guard decode (.ext .ipAddr) (parse "\"127.0.0.1\"") == none
#guard decodeFields (parse "{\"n\":1,\"o\":null,\"x\":2}") [("n", .required .int), ("o", .optional .string)] == some [("n", intV 1)]
-- Integers: fractions are rejected, values outside the Int64 range are rejected. Numbers denoting integers such as 1e2
-- are accepted
#guard decode .int (parse "12") == some (intV 12)
#guard decode .int (parse "1.5") == none
#guard decode .int (parse "1e2") == some (intV 100)
#guard decode .int (parse "9223372036854775808") == none
#guard decode .int (parse "-9223372036854775808") == some (.prim (.int (Int64.ofInt (-9223372036854775808))))
-- Booleans, strings, decimals
#guard decode (.bool .anyBool) (parse "true") == some (.prim (.bool true))
#guard decode .string (parse "\"x\"") == some (strV "x")
#guard decode (.ext .decimal) (parse "\"1.5\"") == some (.ext (.decimal (Int64.ofInt 15000)))
#guard decode (.ext .decimal) (parse "1.5") == none

-- The body JSON: column names in ascending order with their values (entity references are the ID, datetimes epoch
-- milliseconds)
#guard body [("subject", strV "s"), ("n", intV 7), ("doc", .prim (.entityUID ⟨⟨"Doc", []⟩, "d1"⟩)),
  ("at", .ext (.datetime ⟨1700000000000⟩))] == "{\"at\":1700000000000,\"doc\":\"d1\",\"n\":7,\"subject\":\"s\"}"

-- The curl configuration: the URL, method, body (with Content-Type), and authentication header are only inside the
-- configuration. With GET there is neither a body nor a Content-Type
#guard configText "https://api.example/v1/charges/n1" .post (some [("n", intV 7)]) (some "Authorization: Bearer secret")
  == "url = \"https://api.example/v1/charges/n1\"\nrequest = \"POST\"\nheader = \"Content-Type: application/json\"\ndata = \"{\\\"n\\\":7}\"\nheader = \"Authorization: Bearer secret\"\n"
#guard configText "https://api.example/v1/charges/n1" .get none none
  == "url = \"https://api.example/v1/charges/n1\"\nrequest = \"GET\"\n"
-- Form-encoded bodies: everything except ASCII letters, digits and `-._~` is percent-encoded as UTF-8 bytes; pairs
-- are in ascending order of the object's keys, whatever the order of the members in the text; arrays and objects use
-- bracket notation; `null` is an empty value
#guard percentEncode "Az09-._~" == "Az09-._~"
#guard percentEncode "a b/α&=+%@" == "a%20b%2F%CE%B1%26%3D%2B%25%40"
#guard percentEncode "\n\"" == "%0A%22"
#guard formOfJson (parse "{\"note\":\"x y\",\"amount\":1200,\"ok\":true}") == some "amount=1200&note=x%20y&ok=true"
#guard formOfJson (parse "{\"a\":[1,\"z\"],\"d\":{\"k\":false,\"n\":null,\"deep\":[{\"x\":-3}]}}")
  == some "a%5B0%5D=1&a%5B1%5D=z&d%5Bdeep%5D%5B0%5D%5Bx%5D=-3&d%5Bk%5D=false&d%5Bn%5D="
#guard formOfJson (parse "{}") == some ""
#guard formOfJson (parse "[1]") == none && formOfJson (parse "\"x\"") == none
#guard encodeBody .json "{\"n\":7}" == some ("application/json", "{\"n\":7}")
#guard encodeBody .form "{\"n\":7,\"at\":\"@file\"}" == some ("application/x-www-form-urlencoded", "at=%40file&n=7")
-- The order of the members and the whitespace of the stored text (PostgreSQL's `jsonb` returns its own) do not change
-- the form text, at any depth
#guard encodeBody .form "{\"note\": \"first\", \"plan\": {\"b\": 1, \"a\": [{\"y\": 2, \"x\": 1}]}, \"amount\": 1200}"
  == encodeBody .form "{\"amount\":1200,\"note\":\"first\",\"plan\":{\"a\":[{\"x\":1,\"y\":2}],\"b\":1}}"
#guard (encodeBody .form "{\"note\": \"first\", \"plan\": {\"b\": 1, \"a\": [{\"y\": 2, \"x\": 1}]}, \"amount\": 1200}").map (·.2)
  == some "amount=1200&note=first&plan%5Ba%5D%5B0%5D%5Bx%5D=1&plan%5Ba%5D%5B0%5D%5By%5D=2&plan%5Bb%5D=1"
-- A text that is not accepted as JSON has no form text: the same key twice, and an unpaired surrogate
#guard encodeBody .form "{\"n\":7,\"n\":8}" == none && encodeBody .form "{\"n\":\"\\ud83d\"}" == none
#guard encodeBody .form "not json" == none && encodeBody .form "[1]" == none
-- `encodeBody` (the outbox path) reads the fields back from the text of the body JSON
#guard encodeBody .form (body [("note", strV "first"), ("amount", intV 1200)]) == some ("application/x-www-form-urlencoded", "amount=1200&note=first")
-- A `sync` call makes the form text from the fields without printing and parsing the body JSON (`encodeFields`); on
-- these examples it is the text `encodeBody` makes of the printed body, and for `json` it is the printed body
#guard encodeFields .form [("note", strV "first"), ("amount", intV 1200)] == some ("application/x-www-form-urlencoded", "amount=1200&note=first")
#guard encodeFields .json [("n", intV 7)] == some ("application/json", "{\"n\":7}")
#guard [[], [("b", intV 1), ("a", strV "x y"), ("b", strV "α\"\\\n&=%[0]")], [("a[b]", .prim (.bool true)), ("at", .ext (.datetime ⟨-5⟩)),
    ("no", .prim (.bool false)), ("ctl", strV (String.ofList [Char.ofNat 0, '\t', '\r', Char.ofNat 0x1f, Char.ofNat 0x7f, Char.ofNat 0x1f600])),
    ("dur", .ext (.duration ⟨-86400000⟩)), ("dec", .ext (.decimal (Int64.ofInt (-15000)))), ("max", intV 9223372036854775807)]
    ++ ((Cedar.Spec.Ext.IPAddr.ip "10.0.0.1").toList.map fun a => ("ip", .ext (.ipaddr a))), [("a[b]", .prim (.bool true)),
    ("doc", .prim (.entityUID ⟨⟨"Doc", []⟩, "d 1"⟩)), ("tags", .set (Cedar.Data.Set.make [strV "t", intV 2])),
    ("r", .record (Cedar.Data.Map.make [("k", strV ""), ("deep", .set (Cedar.Data.Set.make [.record (Cedar.Data.Map.make [("x", intV (-3))])]))]))]].all
  fun fields => (encodeFields .form fields).isSome && encodeFields .form fields == encodeBody .form (body fields)
    && encodeFields .json fields == encodeBody .json (body fields)
-- The configuration for a form body with an authentication header and an idempotency header (all inside the
-- configuration); a call without a body still carries the header lines
#guard configTextWith "https://api.example/v1/subs" .post (some ("application/x-www-form-urlencoded", "amount=1200&note=first"))
    ["Authorization: Bearer secret", idempotencyLine "Idempotency-Key" "req-1-s0"]
  == "url = \"https://api.example/v1/subs\"\nrequest = \"POST\"\nheader = \"Content-Type: application/x-www-form-urlencoded\"\ndata = \"amount=1200&note=first\"\nheader = \"Authorization: Bearer secret\"\nheader = \"Idempotency-Key: req-1-s0\"\n"
#guard configTextWith "https://api.example/v1/subs/n1" .get none [idempotencyLine "X-Request-Id" "req-1-0"]
  == "url = \"https://api.example/v1/subs/n1\"\nrequest = \"GET\"\nheader = \"X-Request-Id: req-1-0\"\n"
#guard configTextWith "https://api.example/x" .post (some ("application/json", "{\"n\":7}")) ["Authorization: Bearer secret"]
  == configTextJson "https://api.example/x" .post (some "{\"n\":7}") (some "Authorization: Bearer secret")
-- Idempotency keys: ASCII letters, digits and `-` only (the shape of the request's unique ID plus nyxis's suffix)
#guard validKey "00000000-0000-4000-8000-000000000002-s0" && validKey "req-12-1"
#guard !validKey "" && !validKey "a b" && !validKey "a\nb" && !validKey "a:b" && !validKey "é" && !validKey ("".pushn 'a' 256)
-- Secret values: printable ASCII without spaces. Only a `header` value may contain interior spaces (SP), e.g. Basic
-- authentication
#guard validSecret false "sk_live_abc-123"
#guard !validSecret false "Basic dXNlcjpwYXNz"
#guard validSecret true "Basic dXNlcjpwYXNz"
#guard !validSecret true "" && !validSecret true " " && !validSecret true " a" && !validSecret true "a "
#guard !validSecret true "a\nb" && !validSecret true "a\rb" && !validSecret true "a\tb"
#guard !validSecret true "a\x00b" && !validSecret true "a\x7Fb" && !validSecret true "café"
#guard validSecret true ("".pushn 'a' 4096) && !validSecret true ("".pushn 'a' 4097)
-- The authentication header, URL, and body do not appear in the arguments (only the fixed transport policy)
#guard (arguments 3 10 65536).all fun a => !(a.splitOn "Authorization").length > 1 && !(a.splitOn "https://").length > 1
#guard (arguments 3 7 1024).contains "7" && (arguments 3 7 1024).contains "1024" && (arguments 3 7 1024).contains "=https"
-- The sync arguments are unchanged: the body is received before the status code, under the body limit
#guard arguments 3 7 1024 == #["--disable", "--silent", "--globoff", "--noproxy", "*",
  "--proto", "=https", "--proto-redir", "=https", "--max-redirs", "0", "--connect-timeout", "3", "--max-time", "7",
  "--max-filesize", "1024", "--write-out", "\n%{http_code}", "--config", "-"]
-- An outbox delivery discards the body unread (no body limit either) and outputs only the status code; same transport policy
#guard arguments 3 7 1024 (discardBody := true) == #["--disable", "--silent", "--globoff", "--noproxy", "*",
  "--proto", "=https", "--proto-redir", "=https", "--max-redirs", "0", "--connect-timeout", "3", "--max-time", "7",
  "--output", "/dev/null", "--write-out", "\n%{http_code}", "--config", "-"]

-- Splitting the output: body + newline + status code
#guard splitOutput "{\"id\":\"c\"}\n200" == some (200, "{\"id\":\"c\"}")
#guard splitOutput "line1\nline2\n404" == some (404, "line1\nline2")
#guard splitOutput "\n204" == some (204, "")
#guard splitOutput "no code" == none
#guard splitOutput "200" == some (200, "")
#guard splitOutput "" == none
#guard splitOutput "200\n" == none
#guard splitOutput "a\n\n201" == some (201, "a\n")
#guard splitOutput "é\r\nb\n500" == some (500, "é\r\nb")

-- What the two library functions of `secret` and `natEnv` make of a text (`trimAscii_spec`, `toNat?_eq_some_iff`).
#guard " \t10\r\n".trimAscii.toString == "10"
#guard "a b ".trimAscii.toString == "a b"
#guard "1_000".toNat? == some 1000
#guard ["", "_1", "1_", "1__0", "+1", "-1", "1 0", "1.0"].all fun s => s.toNat? == none

-- The header line per authentication scheme (loading the configuration requires environment variables, so only the
-- shape of the line)
#guard (CallMethod.get.hasBody, CallMethod.delete.hasBody, CallMethod.post.hasBody, CallMethod.put.hasBody,
  CallMethod.patch.hasBody) == (false, false, true, true, true)
#guard [CallMethod.get, .post, .put, .patch, .delete].map CallMethod.name == ["GET", "POST", "PUT", "PATCH", "DELETE"]

end Test.CallSend
