import Nyxis.Internal.Json

/-!
# Test.Json — the JSON reader and writer

Checks with `#guard` which texts `Json.parse` accepts and rejects, what `Json.compress` writes, and what
`JsonNumber.toInt?` reads. The theorems (`Json.parse_ok_iff`, `Json.parse_compress`) say this for every text and
value; the examples here show the definitions run and pin the cases the documents name.
-/

namespace Test.Json

open Nyxis.Internal

/-- The text `compress` writes of what `parse` reads, or `none` when `parse` rejects the text. -/
def reread (s : String) : Option String := (Json.parse s).toOption.map Json.compress

def rejected (s : String) : Bool := (Json.parse s).toOption.isNone

-- Values of every kind, with whitespace anywhere the grammar allows it
#guard reread "null" == some "null" && reread " true " == some "true" && reread "false" == some "false"
#guard reread "\t\n\r [ 1 , \"x\" , { \"a\" : [ ] , \"b\" : { } } ] \n" == some "[1,\"x\",{\"a\":[],\"b\":{}}]"
#guard reread "[]" == some "[]" && reread "[ ]" == some "[]" && reread "{}" == some "{}" && reread "{ }" == some "{}"
-- An object keeps its members in the order of the text
#guard reread "{\"b\":1,\"a\":2}" == some "{\"b\":1,\"a\":2}"

-- Strings: every escape of the grammar; a surrogate pair is one character; characters outside ASCII as themselves
#guard reread "\"a\\n\\t\\\"\\\\\\/\\b\\f\\r\"" == some "\"a\\n\\u0009\\\"\\\\/\\u0008\\u000c\\r\""
#guard (Json.parse "\"\\u0041\\u00e9\\ud83d\\ude00\"").toOption.bind Json.getStr? == some "Aé😀"
#guard (Json.parse "\"é😀\"").toOption.bind Json.getStr? == some "é😀"
-- A `\u` escape that is an unpaired surrogate is rejected: a high one at the end, before a character, before an
-- escape that is not a low surrogate, a low one alone, and two high ones
#guard rejected "\"\\ud83d\"" && rejected "\"\\ud83dx\"" && rejected "\"\\ud83d\\u0041\"" && rejected "\"\\ude00\""
  && rejected "\"\\ud83d\\ud83d\""
-- `\u0000` is a character like any other escape; upper-case hex in a surrogate pair
#guard reread "\"\\u0000\"" == some "\"\\u0000\"" && (Json.parse "\"\\uD83D\\uDE00\"").toOption.bind Json.getStr? == some "😀"
-- Only the four whitespace characters are whitespace
#guard rejected "\uFEFF1" && rejected "\u00A01" && rejected "\x0c1"
-- A character below U+0020 written as itself, an unknown escape and an unfinished string are rejected
#guard rejected "\"a\nb\"" && rejected "\"\\x\"" && rejected "\"abc" && rejected "\"\\u12\""

-- An object that holds the same key twice is rejected, at any depth, also when the key is written with an escape
#guard rejected "{\"a\":1,\"a\":2}" && rejected "[{\"k\":{\"a\":1,\"b\":2,\"a\":3}}]" && rejected "{\"a\":1,\"\\u0061\":2}"
#guard rejected "{\"😀\":1,\"\\ud83d\\ude00\":2}"
-- The same key in two different objects is not a repetition
#guard reread "[{\"a\":1},{\"a\":2}]" == some "[{\"a\":1},{\"a\":2}]"

-- Numbers are kept as written: mantissa × 10 ^ exponent, with no power of ten computed
def number (s : String) : Option (Int × Int) :=
  match Json.parse s with
  | .ok (.num n) => some (n.mantissa, n.exponent)
  | _ => none

#guard number "0" == some (0, 0) && number "-0" == some (0, 0) && number "12" == some (12, 0)
#guard number "-12.50" == some (-1250, -2) && number "1e5" == some (1, 5) && number "1E+5" == some (1, 5)
#guard number "1.5e-3" == some (15, -4) && number "1e999999999" == some (1, 999999999)
#guard rejected "01" && rejected "1." && rejected ".5" && rejected "1e" && rejected "-" && rejected "+1" && rejected "1e+"
-- The integer a number denotes
def int (s : String) : Option Int := (number s).bind fun (m, e) => (JsonNumber.mk m e).toInt?

#guard int "12" == some 12 && int "1.0" == some 1 && int "10e-1" == some 1 && int "1e2" == some 100
#guard int "-1200e-2" == some (-12) && int "1.5" == none && int "0e999999999" == some 0
#guard int "1e19" == some 10000000000000000000 && int "10e18" == int "1e19" && int "0.1e20" == int "1e19"
-- An integer of more than 256 digits is not read, however it is written
#guard int "1e255" == some (10 ^ 255) && int "1e256" == none && int "1e999999999" == none
#guard int (String.ofList (List.replicate 256 '9')) == some (10 ^ 256 - 1)
  && int (String.ofList (List.replicate 257 '9')) == none && int ("-" ++ String.ofList (List.replicate 257 '9')) == none
#guard int "1e-999999999" == none

-- Other texts outside the grammar
#guard rejected "" && rejected " " && rejected "nul" && rejected "truex" && rejected "1 2" && rejected "[1 2]"
  && rejected "[1,]" && rejected "[,1]" && rejected "{\"a\":1,}" && rejected "{\"a\" 1}" && rejected "{a:1}"
  && rejected "[1" && rejected "]"

-- Nesting: 128 deep is accepted, 129 deep is rejected (arrays and objects count alike)
def nested (n : Nat) : String := String.ofList (List.replicate n '[' ++ List.replicate n ']')

#guard !rejected (nested 128) && rejected (nested 129) && rejected (String.ofList (List.replicate 5000 '['))
#guard !rejected (String.ofList (List.replicate 127 '[') ++ "{\"a\":1}" ++ String.ofList (List.replicate 127 ']'))
  && rejected (String.ofList (List.replicate 128 '[') ++ "{\"a\":1}" ++ String.ofList (List.replicate 128 ']'))

-- The writer: no whitespace; `"`, `\`, line feed and carriage return as two-character escapes, other characters
-- below U+0020 as `\u00XX` in lower case, everything else as itself
#guard Json.compress (.arr #[.str "a\"\\\n\r\t\x01\x1fé😀", .num (-120 : Int), .num ⟨15, -1⟩, .bool true, .null,
    .obj [("k", .null), ("b", .bool false)], .arr #[]])
  == "[\"a\\\"\\\\\\n\\r\\u0009\\u0001\\u001fé😀\",-120,15e-1,true,null,{\"k\":null,\"b\":false},[]]"
-- `mkObj` puts the fields in ascending order of keys, and a repeated key keeps its last value
#guard (Json.mkObj [("b", .num (2 : Int)), ("a", .null), ("b", .bool true)]).compress == "{\"a\":null,\"b\":true}"
#guard ((Json.mkObj [("b", .num (2 : Int)), ("a", .null), ("b", .bool true)]).get? "b").map Json.compress == some "true"
-- What the writer writes is read back as the same text
#guard ["[\"a\\\"\\\\\\n\\r\\u0009\\u0001\\u001fé😀\",-120,15e-1,true,null,{\"k\":null,\"b\":false},[]]",
  "{\"a\":{\"b\":[1,2,{\"c\":\"\"}]}}", "\"\"", "-5e-7"].all fun s => reread s == some s

end Test.Json
