import Std.Data.TreeSet

/-! JSON values, a reader and a writer that nyxis owns, with the theorems that say what they do. Nothing here is
`partial`: every function is defined by a recursion with a termination proof, so every function has equations, and
the theorems below are about the definitions that run (not about a model of them).

What is stated:

* `Grammar` is the grammar of RFC 8259 as an inductive relation between a text and the value it denotes, with three
  restrictions: an object does not hold the same key twice and a `\u` escape is not an unpaired surrogate (the two
  points of RFC 7493), and arrays and objects are nested at most `maxDepth` deep (RFC 8259 section 9 allows such a
  limit).
* `parse_ok_iff`: `parse` returns a value for a text exactly when the grammar relates the text to that value. So a
  text that `parse` accepts denotes exactly one value, and a text outside the grammar is rejected.
* `parse_compress`: `parse` reads the text `compress` writes back as the same value, for every value whose objects
  have no repeated key and whose nesting is at most `maxDepth` (`Valid`).

A number is kept as its digits and its exponent: `mantissa × 10 ^ exponent`, with no power of ten computed while
reading (so the size of a written exponent, as in `1e999999999`, costs nothing; `-0` is kept as `0`).
`JsonNumber.toInt?` gives the integer a number denotes, when it denotes one of at most `maxIntDigits` digits.
-/
namespace Nyxis.Internal

/-- A JSON number as written: `mantissa × 10 ^ exponent`. Two different pairs can denote the same number (`10` and
    `1e1`); `toInt?` compares by what they denote. -/
structure JsonNumber where
  mantissa : Int
  exponent : Int
  deriving DecidableEq, Repr, Inhabited

/-- A JSON value. An object is the list of its members in the order of the text. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (s : String)
  | arr (elems : Array Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json

/-- The largest nesting of arrays and objects that `parse` accepts. -/
def maxDepth : Nat := 128

/-! ## Lexical pieces -/

/-- The four whitespace characters of RFC 8259. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The value of a list of decimal digits (most significant first). -/
def digitsVal (ds : List Char) : Nat := ds.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- The value of a hexadecimal digit. -/
def hexVal (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- The value of four hexadecimal digits. -/
def hex4 (a b c d : Char) : Option Nat :=
  match hexVal a, hexVal b, hexVal c, hexVal d with
  | some a, some b, some c, some d => some (((a * 16 + b) * 16 + c) * 16 + d)
  | _, _, _, _ => none

/-- The character a two-character escape denotes. -/
def simpleEscape (e : Char) : Option Char :=
  if e = '"' then some '"'
  else if e = '\\' then some '\\'
  else if e = '/' then some '/'
  else if e = 'b' then some (Char.ofNat 8)
  else if e = 'f' then some (Char.ofNat 12)
  else if e = 'n' then some '\n'
  else if e = 'r' then some '\r'
  else if e = 't' then some '\t'
  else none

/-- The character a surrogate pair denotes. -/
def pairChar (hi lo : Nat) : Char := Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))

/-! ## The grammar -/

/-- One item of a string's text and the character it denotes: a character written as itself (not `"`, not `\`, not
    below U+0020), a two-character escape, a `\u` escape that is not a surrogate, or a `\u` high surrogate
    immediately followed by a `\u` low surrogate. An unpaired surrogate is not an item. -/
inductive StrItem : List Char → Char → Prop
  | raw (c : Char) (hq : c ≠ '"') (hb : c ≠ '\\') (hc : 0x20 ≤ c.toNat) : StrItem [c] c
  | esc (e c : Char) (h : simpleEscape e = some c) : StrItem ['\\', e] c
  | uni (a b c d : Char) (n : Nat) (h : hex4 a b c d = some n) (hn : n < 0xD800 ∨ 0xE000 ≤ n) :
      StrItem ['\\', 'u', a, b, c, d] (Char.ofNat n)
  | pair (a b c d e f g h : Char) (hi lo : Nat) (h1 : hex4 a b c d = some hi) (h2 : hex4 e f g h = some lo)
      (hhi : 0xD800 ≤ hi ∧ hi < 0xDC00) (hlo : 0xDC00 ≤ lo ∧ lo < 0xE000) :
      StrItem ['\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h] (pairChar hi lo)

/-- The text between the quotes of a string and the characters it denotes. -/
inductive StrBody : List Char → List Char → Prop
  | nil : StrBody [] []
  | cons {t ts : List Char} {c : Char} {s : List Char} (h : StrItem t c) (hs : StrBody ts s) :
      StrBody (t ++ ts) (c :: s)

/-- A nonempty list of decimal digits. -/
def Digits (ds : List Char) : Prop := ds ≠ [] ∧ ∀ c ∈ ds, c.isDigit = true

/-- The integer part of a number: `0`, or digits that do not start with `0`. -/
def IntText (ds : List Char) : Prop := Digits ds ∧ (ds = ['0'] ∨ ds.head? ≠ some '0')

/-- The fraction part of a number's text and its digits: nothing, or `.` and at least one digit. -/
inductive FracText : List Char → List Char → Prop
  | none : FracText [] []
  | some (ds : List Char) (h : Digits ds) : FracText ('.' :: ds) ds

/-- The exponent part of a number's text and its value: nothing, or `e` / `E`, an optional sign, and at least one
    digit. -/
inductive ExpText : List Char → Int → Prop
  | none : ExpText [] 0
  | bare (m : Char) (ds : List Char) (hm : m = 'e' ∨ m = 'E') (h : Digits ds) : ExpText (m :: ds) (digitsVal ds)
  | plus (m : Char) (ds : List Char) (hm : m = 'e' ∨ m = 'E') (h : Digits ds) :
      ExpText (m :: '+' :: ds) (digitsVal ds)
  | minus (m : Char) (ds : List Char) (hm : m = 'e' ∨ m = 'E') (h : Digits ds) :
      ExpText (m :: '-' :: ds) (-(digitsVal ds : Int))

/-- A number's text and the number it denotes: an optional `-`, the integer part, the fraction part and the exponent
    part. The mantissa is the integer and fraction digits read as one integer, and the exponent is the written
    exponent less the number of fraction digits. -/
inductive NumText : List Char → JsonNumber → Prop
  | mk (neg : Bool) (ints ft fracs et : List Char) (e : Int) (hi : IntText ints) (hf : FracText ft fracs)
      (he : ExpText et e) :
      NumText ((if neg then ['-'] else []) ++ ints ++ ft ++ et)
        ⟨(if neg then -1 else 1) * (digitsVal (ints ++ fracs) : Int), e - fracs.length⟩

/-- What a piece of text denotes: a value, a value with whitespace around it, the elements of an array, one member of
    an object, or the members of an object. -/
inductive Piece where
  | val (j : Json)
  | elem (j : Json)
  | elems (xs : List Json)
  | member (kv : String × Json)
  | members (kvs : List (String × Json))

/-- The grammar of RFC 8259 with the restrictions named at the top of this file. `Grammar d t p`: the text `t` denotes
    `p`, with arrays and objects nested at most `d` deep. -/
inductive Grammar : Nat → List Char → Piece → Prop
  | null (d : Nat) : Grammar d ['n', 'u', 'l', 'l'] (.val .null)
  | true (d : Nat) : Grammar d ['t', 'r', 'u', 'e'] (.val (.bool true))
  | false (d : Nat) : Grammar d ['f', 'a', 'l', 's', 'e'] (.val (.bool false))
  | num (d : Nat) {t : List Char} {n : JsonNumber} (h : NumText t n) : Grammar d t (.val (.num n))
  | str (d : Nat) {t s : List Char} (h : StrBody t s) : Grammar d ('"' :: t ++ ['"']) (.val (.str (String.ofList s)))
  | arrEmpty (d : Nat) (w : List Char) (hw : ∀ c ∈ w, isWs c = true) :
      Grammar (d + 1) ('[' :: w ++ [']']) (.val (.arr #[]))
  | arr {d : Nat} {t : List Char} {xs : List Json} (h : Grammar d t (.elems xs)) :
      Grammar (d + 1) ('[' :: t ++ [']']) (.val (.arr xs.toArray))
  | objEmpty (d : Nat) (w : List Char) (hw : ∀ c ∈ w, isWs c = true) :
      Grammar (d + 1) ('{' :: w ++ ['}']) (.val (.obj []))
  | obj {d : Nat} {t : List Char} {kvs : List (String × Json)} (h : Grammar d t (.members kvs))
      (hk : (kvs.map (·.1)).Nodup) : Grammar (d + 1) ('{' :: t ++ ['}']) (.val (.obj kvs))
  | elem {d : Nat} {t : List Char} {j : Json} (w1 w2 : List Char) (h1 : ∀ c ∈ w1, isWs c = true)
      (h2 : ∀ c ∈ w2, isWs c = true) (h : Grammar d t (.val j)) : Grammar d (w1 ++ t ++ w2) (.elem j)
  | elemsOne {d : Nat} {t : List Char} {j : Json} (h : Grammar d t (.elem j)) : Grammar d t (.elems [j])
  | elemsCons {d : Nat} {t ts : List Char} {j : Json} {xs : List Json} (h : Grammar d t (.elem j))
      (hs : Grammar d ts (.elems xs)) : Grammar d (t ++ ',' :: ts) (.elems (j :: xs))
  | member {d : Nat} {t k ks : List Char} {j : Json} (w1 w2 : List Char) (h1 : ∀ c ∈ w1, isWs c = true)
      (h2 : ∀ c ∈ w2, isWs c = true) (hk : StrBody k ks) (h : Grammar d t (.elem j)) :
      Grammar d (w1 ++ '"' :: k ++ '"' :: w2 ++ ':' :: t) (.member (String.ofList ks, j))
  | membersOne {d : Nat} {t : List Char} {kv : String × Json} (h : Grammar d t (.member kv)) :
      Grammar d t (.members [kv])
  | membersCons {d : Nat} {t ts : List Char} {kv : String × Json} {kvs : List (String × Json)}
      (h : Grammar d t (.member kv)) (hs : Grammar d ts (.members kvs)) :
      Grammar d (t ++ ',' :: ts) (.members (kv :: kvs))

/-! ## The reader -/

/-- Reads one item of a string. -/
def strItem : List Char → Option (Char × List Char)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    match hex4 a b c d with
    | none => none
    | some n =>
      if n < 0xD800 ∨ 0xE000 ≤ n then some (Char.ofNat n, rest)
      else if n < 0xDC00 then
        match rest with
        | '\\' :: 'u' :: e :: f :: g :: h :: rest' =>
          match hex4 e f g h with
          | some m => if 0xDC00 ≤ m ∧ m < 0xE000 then some (pairChar n m, rest') else none
          | none => none
        | _ => none
      else none
  | '\\' :: e :: rest => (simpleEscape e).map fun c => (c, rest)
  | c :: rest => if c = '"' ∨ c = '\\' ∨ c.toNat < 0x20 then none else some (c, rest)
  | [] => none

private theorem strItem_length {cs rest : List Char} {c : Char} (h : strItem cs = some (c, rest)) :
    rest.length < cs.length := by
  unfold strItem at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h; simp only [List.length_cons]; omega
      · split at h
        · split at h
          · split at h
            · split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h
                simp only [List.length_cons]; omega
              · cases h
            · cases h
          · cases h
        · cases h
  · rcases Option.map_eq_some_iff.mp h with ⟨c', _, heq⟩
    cases heq; simp only [List.length_cons]; omega
  · split at h
    · cases h
    · cases h; simp only [List.length_cons]; omega
  · cases h

/-- Reads the rest of a string after its opening quote, up to and including the closing quote. `acc` holds the
    characters read so far, last first. -/
def strLoop (cs : List Char) (acc : List Char) : Option (List Char × List Char) :=
  if cs.head? = some '"' then some (acc.reverse, cs.tail)
  else
    match _h : strItem cs with
    | some (c, rest) => strLoop rest (c :: acc)
    | none => none
termination_by cs.length
decreasing_by exact strItem_length (by assumption)

/-- Reads the fraction part: its digits and the rest. -/
def frac (cs : List Char) : Option (List Char × List Char) :=
  match cs with
  | '.' :: r => if (r.takeWhile Char.isDigit).isEmpty then none else some (r.takeWhile Char.isDigit, r.dropWhile Char.isDigit)
  | _ => some ([], cs)

/-- Reads digits (at least one): their value and the rest. -/
def expDigits (cs : List Char) : Option (Nat × List Char) :=
  if (cs.takeWhile Char.isDigit).isEmpty then none
  else some (digitsVal (cs.takeWhile Char.isDigit), cs.dropWhile Char.isDigit)

/-- Reads the exponent part: its value and the rest. -/
def expo (cs : List Char) : Option (Int × List Char) :=
  match cs with
  | m :: r =>
    if m = 'e' ∨ m = 'E' then
      match r with
      | '+' :: r' => (expDigits r').map fun p => ((p.1 : Int), p.2)
      | '-' :: r' => (expDigits r').map fun p => (-(p.1 : Int), p.2)
      | _ => (expDigits r).map fun p => ((p.1 : Int), p.2)
    else some (0, cs)
  | [] => some (0, cs)

/-- Reads the integer part: its digits and the rest. -/
def ints (cs : List Char) : Option (List Char × List Char) :=
  match cs.takeWhile Char.isDigit with
  | [] => none
  | ['0'] => some (['0'], cs.dropWhile Char.isDigit)
  | '0' :: _ => none
  | ds => some (ds, cs.dropWhile Char.isDigit)

/-- Reads a number without its sign. -/
def unsigned (neg : Bool) (cs : List Char) : Option (JsonNumber × List Char) :=
  match ints cs with
  | none => none
  | some (is, cs2) =>
    match frac cs2 with
    | none => none
    | some (fs, cs3) =>
      match expo cs3 with
      | none => none
      | some (e, rest) => some (⟨(if neg then -1 else 1) * (digitsVal (is ++ fs) : Int), e - fs.length⟩, rest)

/-- Reads a number. -/
def number (cs : List Char) : Option (JsonNumber × List Char) :=
  match cs with
  | '-' :: r => unsigned true r
  | _ => unsigned false cs

/-- Reads a value with whitespace around it, given the reader of values. -/
def elem (pv : List Char → Option (Json × List Char)) (cs : List Char) : Option (Json × List Char) :=
  match pv (cs.dropWhile isWs) with
  | some (j, rest) => some (j, rest.dropWhile isWs)
  | none => none

/-- Reads the elements of an array up to and including the closing bracket, given the reader of values. `fuel` bounds
    the number of elements (`value` passes the length of the whole text, which is enough). -/
def arrLoop (pv : List Char → Option (Json × List Char)) :
    Nat → List Char → Array Json → Option (Array Json × List Char)
  | 0, _, _ => none
  | fuel + 1, cs, acc =>
    match elem pv cs with
    | some (j, ',' :: rest) => arrLoop pv fuel rest (acc.push j)
    | some (j, ']' :: rest) => some (acc.push j, rest)
    | _ => none

/-- Reads one member of an object: the key, the value, and the rest. -/
def member (pv : List Char → Option (Json × List Char)) (cs : List Char) :
    Option ((String × Json) × List Char) :=
  match cs.dropWhile isWs with
  | '"' :: r =>
    match strLoop r [] with
    | some (k, r2) =>
      match r2.dropWhile isWs with
      | ':' :: r3 =>
        match elem pv r3 with
        | some (j, rest) => some ((String.ofList k, j), rest)
        | none => none
      | _ => none
    | none => none
  | _ => none

/-- Reads the members of an object up to and including the closing brace, given the reader of values. A key that was
    already read is rejected; `seen` holds the keys read so far. -/
def objLoop (pv : List Char → Option (Json × List Char)) :
    Nat → List Char → Std.TreeSet String → Array (String × Json) → Option (List (String × Json) × List Char)
  | 0, _, _, _ => none
  | fuel + 1, cs, seen, acc =>
    match member pv cs with
    | some (kv, ',' :: rest) =>
      if seen.contains kv.1 then none else objLoop pv fuel rest (seen.insert kv.1) (acc.push kv)
    | some (kv, '}' :: rest) =>
      if seen.contains kv.1 then none else some ((acc.push kv).toList, rest)
    | _ => none

/-- Reads a value, with arrays and objects nested at most `d` deep. `fuel` bounds the number of elements of each array
    and of members of each object; `parse` passes the length of the whole text, which is enough (`parse_ok_iff`), and
    the same number is passed down unchanged, so no length is computed again while reading. -/
def value (fuel : Nat) : Nat → List Char → Option (Json × List Char)
  | d, cs =>
    match cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, rest)
    | '"' :: rest =>
      match strLoop rest [] with
      | some (s, rest') => some (.str (String.ofList s), rest')
      | none => none
    | '[' :: rest =>
      match d with
      | 0 => none
      | d + 1 =>
        match rest.dropWhile isWs with
        | ']' :: rest' => some (.arr #[], rest')
        | _ =>
          match arrLoop (value fuel d) fuel rest #[] with
          | some (xs, rest') => some (.arr xs, rest')
          | none => none
    | '{' :: rest =>
      match d with
      | 0 => none
      | d + 1 =>
        match rest.dropWhile isWs with
        | '}' :: rest' => some (.obj [], rest')
        | _ =>
          match objLoop (value fuel d) fuel rest ∅ #[] with
          | some (kvs, rest') => some (.obj kvs, rest')
          | none => none
    | _ =>
      match number cs with
      | some (n, rest) => some (.num n, rest)
      | none => none

/-- Reads a whole text as one JSON value. -/
def parse (s : String) : Except String Json :=
  match elem (value s.toList.length maxDepth) s.toList with
  | some (j, []) => .ok j
  | _ => .error "invalid JSON"

/-! ## The writer -/

/-- The decimal digits of a natural number. -/
def natDigits (n : Nat) : List Char :=
  if n < 10 then [Char.ofNat (48 + n)] else natDigits (n / 10) ++ [Char.ofNat (48 + n % 10)]
termination_by n
decreasing_by omega

/-- The decimal text of an integer. -/
def intText (i : Int) : List Char :=
  if i < 0 then '-' :: natDigits i.natAbs else natDigits i.natAbs

/-- The text of a number: the mantissa, and `e` and the exponent unless the exponent is 0. -/
def numText (n : JsonNumber) : List Char :=
  intText n.mantissa ++ (if n.exponent = 0 then [] else 'e' :: intText n.exponent)

/-- A hexadecimal digit, lower case. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- The text of one character of a string: `"`, `\`, line feed and carriage return as two-character escapes, any
    other character below U+0020 as a `\u` escape, and every other character as itself. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if 0x20 ≤ c.toNat then [c]
  else ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]

/-- The text of a string, with its quotes. -/
def strText (s : String) : List Char := '"' :: s.toList.flatMap escapeChar ++ ['"']

mutual

/-- The text of a value, without any whitespace. -/
def text : Json → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => numText n
  | .str s => strText s
  | .arr ⟨xs⟩ => '[' :: elemsText xs ++ [']']
  | .obj kvs => '{' :: membersText kvs ++ ['}']

/-- The texts of an array's elements, separated by commas. -/
def elemsText : List Json → List Char
  | [] => []
  | [x] => text x
  | x :: y :: xs => text x ++ ',' :: elemsText (y :: xs)

/-- The texts of an object's members, separated by commas. -/
def membersText : List (String × Json) → List Char
  | [] => []
  | [(k, v)] => strText k ++ ':' :: text v
  | (k, v) :: kv :: kvs => strText k ++ ':' :: text v ++ ',' :: membersText (kv :: kvs)

end

mutual

/-- The text of a value, last character first, in front of `acc`: what `compress` runs. It is `text` (`emit_eq`),
    written with an accumulator so that an array or an object with many members is written by a loop and not by a
    recursion as deep as the number of its members. -/
def emit : Json → List Char → List Char
  | .null, acc => 'l' :: 'l' :: 'u' :: 'n' :: acc
  | .bool true, acc => 'e' :: 'u' :: 'r' :: 't' :: acc
  | .bool false, acc => 'e' :: 's' :: 'l' :: 'a' :: 'f' :: acc
  | .num n, acc => (numText n).reverseAux acc
  | .str s, acc => (strText s).reverseAux acc
  | .arr ⟨xs⟩, acc => ']' :: emitElems xs ('[' :: acc)
  | .obj kvs, acc => '}' :: emitMembers kvs ('{' :: acc)

/-- `emit` of an array's elements, separated by commas. -/
def emitElems : List Json → List Char → List Char
  | [], acc => acc
  | [x], acc => emit x acc
  | x :: y :: xs, acc => emitElems (y :: xs) (',' :: emit x acc)

/-- `emit` of an object's members, separated by commas. -/
def emitMembers : List (String × Json) → List Char → List Char
  | [], acc => acc
  | [(k, v)], acc => emit v (':' :: (strText k).reverseAux acc)
  | (k, v) :: kv :: kvs, acc => emitMembers (kv :: kvs) (',' :: emit v (':' :: (strText k).reverseAux acc))

end

/-- Writes a value as text without any whitespace: the text `text` gives (`compress_eq`). -/
def compress (j : Json) : String := String.ofList (emit j []).reverse

mutual

/-- A value whose arrays and objects are nested at most `d` deep and whose objects hold no key twice. -/
def Valid : Nat → Json → Prop
  | _, .null => True
  | _, .bool _ => True
  | _, .num _ => True
  | _, .str _ => True
  | 0, .arr _ => False
  | d + 1, .arr ⟨xs⟩ => ValidElems d xs
  | 0, .obj _ => False
  | d + 1, .obj kvs => (kvs.map (·.1)).Nodup ∧ ValidMembers d kvs

/-- Every value of the list is `Valid d`. -/
def ValidElems : Nat → List Json → Prop
  | _, [] => True
  | d, x :: xs => Valid d x ∧ ValidElems d xs

/-- Every member's value is `Valid d`. -/
def ValidMembers : Nat → List (String × Json) → Prop
  | _, [] => True
  | d, (_, v) :: kvs => Valid d v ∧ ValidMembers d kvs

end

/-! ## Numbers as integers, and objects by key -/

instance : Coe Int JsonNumber := ⟨fun i => ⟨i, 0⟩⟩

instance : ToString JsonNumber := ⟨fun n => String.ofList (numText n)⟩

/-- The largest number of decimal digits of an integer `toInt?` reads. -/
def maxIntDigits : Nat := 256

/-- The integer a number denotes, when it denotes one of at most `maxIntDigits` decimal digits
    (`JsonNumber.toInt?_eq_some`). The bound is on the integer, not on how the number is written, and it keeps the
    cost small: an exponent of `maxIntDigits` or more is never raised, and for a negative exponent the power of ten
    has at most about as many digits as the mantissa. -/
def _root_.Nyxis.Internal.JsonNumber.toInt? (n : JsonNumber) : Option Int :=
  if n.mantissa = 0 then some 0
  else if 0 ≤ n.exponent then
    if n.exponent.toNat < maxIntDigits ∧ (n.mantissa * (10 : Int) ^ n.exponent.toNat).natAbs < 10 ^ maxIntDigits then
      some (n.mantissa * (10 : Int) ^ n.exponent.toNat)
    else none
  else if Nat.log2 n.mantissa.natAbs + 1 < (-n.exponent).toNat then none
  else if n.mantissa % (10 : Int) ^ (-n.exponent).toNat = 0 ∧
      (n.mantissa / (10 : Int) ^ (-n.exponent).toNat).natAbs < 10 ^ maxIntDigits then
    some (n.mantissa / (10 : Int) ^ (-n.exponent).toNat)
  else none

/-- The value an object holds under a key (the first member with that key; an object that `parse` returns has at most
    one). `none` for a value that is not an object. -/
def get? : Json → String → Option Json
  | .obj kvs, k => (kvs.find? fun p => p.1 == k).map (·.2)
  | _, _ => none

/-- The string of a string value. -/
def getStr? : Json → Option String
  | .str s => some s
  | _ => none

/-- Puts a member into a list of members kept in ascending order of keys, replacing a member with the same key. -/
def insertField (k : String) (v : Json) : List (String × Json) → List (String × Json)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    match compare k k' with
    | .lt => (k, v) :: (k', v') :: rest
    | .eq => (k, v) :: rest
    | .gt => (k', v') :: insertField k v rest

/-- The members of the object `mkObj` builds: the fields in ascending order of keys, a repeated key with its last
    value. -/
def fieldsOf (fields : List (String × Json)) : List (String × Json) :=
  fields.foldl (fun acc p => insertField p.1 p.2 acc) []

/-- The object of a list of fields: its members are in ascending order of keys, and a repeated key keeps its last
    value. -/
def mkObj (fields : List (String × Json)) : Json := .obj (fieldsOf fields)

mutual

/-- The value with the members of every object, at every depth, put in ascending order of keys (`fieldsOf`; a key
    that occurs twice in one object keeps its last value). -/
def sortKeys : Json → Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr ⟨xs⟩ => .arr ⟨sortKeysElems xs⟩
  | .obj kvs => .obj (fieldsOf (sortKeysMembers kvs))

/-- `sortKeys` of every element. -/
def sortKeysElems : List Json → List Json
  | [] => []
  | x :: xs => sortKeys x :: sortKeysElems xs

/-- `sortKeys` of every member's value. -/
def sortKeysMembers : List (String × Json) → List (String × Json)
  | [] => []
  | (k, v) :: kvs => (k, sortKeys v) :: sortKeysMembers kvs

end


private theorem takeWhile_append_stop {p : Char → Bool} {l r : List Char} (hl : ∀ c ∈ l, p c = true)
    (hr : ∀ c, r.head? = some c → p c = false) :
    (l ++ r).takeWhile p = l ∧ (l ++ r).dropWhile p = r := by
  induction l with
  | nil =>
    cases r with
    | nil => simp
    | cons c r => have := hr c rfl; simp [this]
  | cons a l ih =>
    have ha := hl a (by simp)
    have := ih (fun c hc => hl c (by simp [hc]))
    simp [ha, this]

private theorem dropWhile_head {p : Char → Bool} (l : List Char) (c : Char) (h : (l.dropWhile p).head? = some c) :
    p c = false := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.dropWhile_cons] at h
    split at h
    · exact ih h
    · simp at h; subst h; simpa using ‹¬ p a = true›

private theorem mem_takeWhile {p : Char → Bool} (l : List Char) (c : Char) (h : c ∈ l.takeWhile p) : p c = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact ih h
    · simp at h

private theorem strItem_sound {cs rest : List Char} {c : Char} (h : strItem cs = some (c, rest)) :
    ∃ t, cs = t ++ rest ∧ StrItem t c := by
  unfold strItem at h
  split at h
  next a b c' d rest0 =>
    split at h
    next => cases h
    next n hn =>
      split at h
      next hr =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨['\\', 'u', a, b, c', d], rfl, .uni a b c' d n hn hr⟩
      next hr =>
        split at h
        next hlo =>
          split at h
          next e f g h' rest1 =>
            split at h
            next m hm =>
              split at h
              next hm2 =>
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨['\\', 'u', a, b, c', d, '\\', 'u', e, f, g, h'], rfl,
                  .pair a b c' d e f g h' n m hn hm ⟨by omega, hlo⟩ hm2⟩
              next => cases h
            next => cases h
          next => cases h
        next => cases h
  next e rest0 _ =>
    rcases Option.map_eq_some_iff.mp h with ⟨c', hc, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨['\\', e], rfl, .esc e c' hc⟩
  next c' rest0 _ _ =>
    split at h
    next => cases h
    next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[c'], rfl, .raw c' (by intro h; exact hc (.inl h)) (by intro h; exact hc (.inr (.inl h)))
        (by have : ¬ c'.toNat < 0x20 := fun h => hc (.inr (.inr h)); omega)⟩
  next => cases h

private theorem simpleEscape_u : simpleEscape 'u' = none := by decide

private theorem strItem_complete {t : List Char} {c : Char} (h : StrItem t c) (rest : List Char) :
    strItem (t ++ rest) = some (c, rest) := by
  cases h with
  | raw c hq hb hc =>
    show strItem (c :: rest) = _
    unfold strItem
    split
    next heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 hb
    next heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 hb
    next heq =>
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have : ¬ (c = '"' ∨ c = '\\' ∨ c.toNat < 0x20) := by
        rintro (h | h | h)
        · exact hq h
        · exact hb h
        · omega
      simp [this]
    next heq => cases heq
  | esc e c h =>
    show strItem ('\\' :: e :: rest) = _
    unfold strItem
    split
    next heq =>
      simp only [List.cons.injEq] at heq
      obtain ⟨_, rfl, _⟩ := heq
      rw [simpleEscape_u] at h; cases h
    next heq =>
      simp only [List.cons.injEq] at heq
      obtain ⟨_, rfl, rfl⟩ := heq
      simp [h]
    next x1 x2 x3 x4 x5 =>
      simp only [List.cons.injEq] at x5
      exact absurd x5.2.symm (x4 e rest x5.1.symm)
    next heq => cases heq
  | uni a b c d n h hn =>
    show strItem ('\\' :: 'u' :: a :: b :: c :: d :: rest) = _
    simp [strItem, h, hn]
  | pair a b c d e f g h hi lo h1 h2 hhi hlo =>
    show strItem ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: rest) = _
    have h3 : ¬ (hi < 0xD800 ∨ 0xE000 ≤ hi) := by omega
    simp [strItem, h1, h2, h3, hhi.2, hlo]

private theorem strItem_not_quote {t : List Char} {c : Char} (h : StrItem t c) (rest : List Char) :
    (t ++ rest).head? ≠ some '"' := by
  cases h with
  | raw c hq hb hc => simpa using hq
  | esc e c h => simp
  | uni a b c d n h hn => simp
  | pair a b c d e f g h hi lo h1 h2 hhi hlo => simp

private theorem strLoop_sound : ∀ (n : Nat) (cs acc s rest : List Char), cs.length ≤ n → strLoop cs acc = some (s, rest) →
    ∃ t s', cs = t ++ '"' :: rest ∧ s = acc.reverse ++ s' ∧ StrBody t s' := by
  intro n
  induction n with
  | zero =>
    intro cs acc s rest hn h
    have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rw [strLoop] at h
    simp [strItem] at h
  | succ n ih =>
    intro cs acc s rest hn h
    rw [strLoop] at h
    split at h
    next hq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases cs with
      | nil => simp at hq
      | cons c cs =>
        simp at hq; subst hq
        exact ⟨[], [], by simp, by simp, .nil⟩
    next hq =>
      split at h
      next c r hi =>
        have hlen := strItem_length hi
        obtain ⟨t, s', rfl, rfl, hb⟩ := ih r (c :: acc) s rest (by omega) h
        obtain ⟨t0, rfl, hit⟩ := strItem_sound hi
        exact ⟨t0 ++ t, c :: s', by simp, by simp, .cons hit hb⟩
      next => cases h

private theorem strLoop_complete {t s : List Char} (h : StrBody t s) (rest acc : List Char) :
    strLoop (t ++ '"' :: rest) acc = some (acc.reverse ++ s, rest) := by
  induction h generalizing acc with
  | nil => rw [strLoop]; simp
  | @cons t ts c s hi hs ih =>
    rw [strLoop]
    have hq := strItem_not_quote hi (ts ++ '"' :: rest)
    rw [List.append_assoc]
    simp only [hq, ite_false]
    have := strItem_complete hi (ts ++ '"' :: rest)
    split
    next c' r heq =>
      rw [this] at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [ih]; simp
    next heq => rw [this] at heq; cases heq

/-- What may follow a number: nothing, or a character that cannot continue it. -/
private def NumStop (rest : List Char) : Prop :=
  ∀ c, rest.head? = some c → c.isDigit = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E'

private theorem digits_head {ds : List Char} (h : Digits ds) : ∃ a l, ds = a :: l ∧ a.isDigit = true := by
  cases ds with
  | nil => exact absurd rfl h.1
  | cons a l => exact ⟨a, l, rfl, h.2 a (by simp)⟩

private theorem ints_sound {cs is rest : List Char} (h : ints cs = some (is, rest)) : cs = is ++ rest ∧ IntText is := by
  unfold ints at h
  have hsplit := List.takeWhile_append_dropWhile (p := Char.isDigit) (l := cs)
  have hall := mem_takeWhile (p := Char.isDigit) cs
  generalize cs.takeWhile Char.isDigit = ds at h hsplit hall
  split at h
  next => cases h
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hsplit.symm, ⟨by simp, hall⟩, .inl rfl⟩
  next => cases h
  next h1 h2 h3 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hsplit.symm, ⟨fun h0 => h1 h0, hall⟩, .inr ?_⟩
    cases ds with
    | nil => exact absurd rfl h1
    | cons a l =>
      intro h0
      simp only [List.head?_cons, Option.some.injEq] at h0
      subst h0
      cases l with
      | nil => exact h2 rfl
      | cons b l => exact h3 _ rfl

private theorem ints_complete {is rest : List Char} (h : IntText is) (hr : ∀ c, rest.head? = some c → c.isDigit = false) :
    ints (is ++ rest) = some (is, rest) := by
  obtain ⟨⟨hne, hall⟩, hz⟩ := h
  obtain ⟨h1, h2⟩ := takeWhile_append_stop hall hr
  unfold ints
  rw [h1, h2]
  cases is with
  | nil => exact absurd rfl hne
  | cons a l =>
    rcases hz with hz | hz
    · cases hz; rfl
    · have ha : a ≠ '0' := by simpa using hz
      split
      next heq => cases heq
      next heq => cases heq; exact absurd rfl ha
      next heq => cases heq; exact absurd rfl ha
      next => rfl

private theorem frac_sound {cs fs rest : List Char} (h : frac cs = some (fs, rest)) :
    ∃ ft, cs = ft ++ rest ∧ FracText ft fs := by
  unfold frac at h
  split at h
  next r =>
    split at h
    next => cases h
    next hne =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨'.' :: r.takeWhile Char.isDigit, ?_, .some _ ⟨?_, mem_takeWhile r⟩⟩
      · simp [List.takeWhile_append_dropWhile]
      · intro h0; simp [h0] at hne
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, .none⟩

private theorem frac_complete {ft fs rest : List Char} (h : FracText ft fs)
    (hr : ∀ c, rest.head? = some c → c.isDigit = false ∧ c ≠ '.') : frac (ft ++ rest) = some (fs, rest) := by
  cases h with
  | none =>
    show frac rest = _
    unfold frac
    split
    next r => exact absurd rfl (hr '.' rfl).2
    next => rfl
  | some ds hd =>
    obtain ⟨h1, h2⟩ := takeWhile_append_stop hd.2 (fun c hc => (hr c hc).1)
    show frac ('.' :: (fs ++ rest)) = _
    simp only [frac, h1, h2]
    cases fs with
    | nil => exact absurd rfl hd.1
    | cons a l => simp

private theorem expDigits_sound {cs rest : List Char} {v : Nat} (h : expDigits cs = some (v, rest)) :
    ∃ ds, cs = ds ++ rest ∧ Digits ds ∧ v = digitsVal ds := by
  unfold expDigits at h
  split at h
  next => cases h
  next hne =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨cs.takeWhile Char.isDigit, by simp [List.takeWhile_append_dropWhile], ⟨?_, mem_takeWhile cs⟩, rfl⟩
    intro h0; simp [h0] at hne

private theorem expDigits_complete {ds rest : List Char} (h : Digits ds) (hr : ∀ c, rest.head? = some c → c.isDigit = false) :
    expDigits (ds ++ rest) = some (digitsVal ds, rest) := by
  obtain ⟨h1, h2⟩ := takeWhile_append_stop h.2 hr
  simp only [expDigits, h1, h2]
  cases ds with
  | nil => exact absurd rfl h.1
  | cons a l => simp

private theorem expo_sound {cs rest : List Char} {e : Int} (h : expo cs = some (e, rest)) :
    ∃ et, cs = et ++ rest ∧ ExpText et e := by
  unfold expo at h
  split at h
  next m r =>
    split at h
    next hm =>
      split at h
      next r' =>
        rcases Option.map_eq_some_iff.mp h with ⟨⟨v, rest'⟩, hd, heq⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨ds, rfl, hds, rfl⟩ := expDigits_sound hd
        exact ⟨m :: '+' :: ds, rfl, .plus m ds hm hds⟩
      next r' =>
        rcases Option.map_eq_some_iff.mp h with ⟨⟨v, rest'⟩, hd, heq⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨ds, rfl, hds, rfl⟩ := expDigits_sound hd
        exact ⟨m :: '-' :: ds, rfl, .minus m ds hm hds⟩
      next =>
        rcases Option.map_eq_some_iff.mp h with ⟨⟨v, rest'⟩, hd, heq⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨ds, rfl, hds, rfl⟩ := expDigits_sound hd
        exact ⟨m :: ds, rfl, .bare m ds hm hds⟩
    next hm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, .none⟩
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, .none⟩

private theorem expo_complete {et rest : List Char} {e : Int} (h : ExpText et e)
    (hr : ∀ c, rest.head? = some c → c.isDigit = false ∧ c ≠ 'e' ∧ c ≠ 'E') : expo (et ++ rest) = some (e, rest) := by
  cases h with
  | none =>
    show expo rest = _
    unfold expo
    split
    next m r =>
      have := hr m rfl
      have hm : ¬ (m = 'e' ∨ m = 'E') := by rintro (h | h); exact this.2.1 h; exact this.2.2 h
      simp only [hm, ite_false]
    next => rfl
  | bare m ds hm hd =>
    have hc := expDigits_complete hd (fun c hc => (hr c hc).1)
    obtain ⟨a, l, rfl, ha⟩ := digits_head hd
    show expo (m :: (a :: l ++ rest)) = _
    simp only [expo, hm, ite_true]
    split
    next r' heq =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rw [heq.1] at ha; exact absurd ha (by decide)
    next r' heq =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rw [heq.1] at ha; exact absurd ha (by decide)
    next => rw [hc]; rfl
  | plus m ds hm hd =>
    have hc := expDigits_complete hd (fun c hc => (hr c hc).1)
    show expo (m :: '+' :: (ds ++ rest)) = _
    simp only [expo, hm, ite_true, hc]; rfl
  | minus m ds hm hd =>
    have hc := expDigits_complete hd (fun c hc => (hr c hc).1)
    show expo (m :: '-' :: (ds ++ rest)) = _
    simp only [expo, hm, ite_true, hc]; rfl

private theorem unsigned_sound {neg : Bool} {cs rest : List Char} {n : JsonNumber} (h : unsigned neg cs = some (n, rest)) :
    ∃ t, cs = t ++ rest ∧ NumText ((if neg then ['-'] else []) ++ t) n := by
  unfold unsigned at h
  split at h
  next => cases h
  next is cs2 hi =>
    split at h
    next => cases h
    next fs cs3 hf =>
      split at h
      next => cases h
      next e rest' he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, hit⟩ := ints_sound hi
        obtain ⟨ft, rfl, hft⟩ := frac_sound hf
        obtain ⟨et, rfl, het⟩ := expo_sound he
        refine ⟨is ++ ft ++ et, by simp, ?_⟩
        have := NumText.mk neg is ft fs et e hit hft het
        simpa [List.append_assoc] using this

private theorem expText_head {et : List Char} {e : Int} (h : ExpText et e) (rest : List Char) (hr : NumStop rest) :
    ∀ c, (et ++ rest).head? = some c → c.isDigit = false ∧ c ≠ '.' := by
  intro c hc
  cases h with
  | none => exact ⟨(hr c hc).1, (hr c hc).2.1⟩
  | bare m ds hm hd =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
    subst hc
    rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩
  | plus m ds hm hd =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
    subst hc
    rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩
  | minus m ds hm hd =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
    subst hc
    rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem fracText_head {ft fs : List Char} (h : FracText ft fs) (rest : List Char)
    (hr : ∀ c, rest.head? = some c → c.isDigit = false ∧ c ≠ '.') :
    ∀ c, (ft ++ rest).head? = some c → c.isDigit = false := by
  intro c hc
  cases h with
  | none => exact (hr c hc).1
  | some ds hd =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
    subst hc; decide

private theorem unsigned_complete (neg : Bool) {is ft fs et rest : List Char} {e : Int} (hi : IntText is)
    (hf : FracText ft fs) (he : ExpText et e) (hr : NumStop rest) :
    unsigned neg (is ++ ft ++ et ++ rest) =
      some (⟨(if neg then -1 else 1) * (digitsVal (is ++ fs) : Int), e - fs.length⟩, rest) := by
  have h3 := expo_complete he (rest := rest) (fun c hc => ⟨(hr c hc).1, (hr c hc).2.2⟩)
  have h2 := frac_complete hf (rest := et ++ rest) (expText_head he rest hr)
  have h1 := ints_complete hi (rest := ft ++ (et ++ rest)) (fracText_head hf _ (expText_head he rest hr))
  simp only [unsigned, List.append_assoc, h1, h2, h3]

private theorem number_sound {cs rest : List Char} {n : JsonNumber} (h : number cs = some (n, rest)) :
    ∃ t, cs = t ++ rest ∧ NumText t n := by
  unfold number at h
  split at h
  next r =>
    obtain ⟨t, rfl, ht⟩ := unsigned_sound h
    exact ⟨'-' :: t, rfl, ht⟩
  next =>
    obtain ⟨t, rfl, ht⟩ := unsigned_sound h
    exact ⟨t, rfl, ht⟩

private theorem numText_head {t : List Char} {n : JsonNumber} (h : NumText t n) :
    ∃ a l, t = a :: l ∧ (a = '-' ∨ a.isDigit = true) := by
  cases h with
  | mk neg is ft fracs et e hi hf he =>
    obtain ⟨a, l, rfl, ha⟩ := digits_head hi.1
    cases neg
    · exact ⟨a, l ++ ft ++ et, by simp, .inr ha⟩
    · exact ⟨'-', a :: l ++ ft ++ et, by simp, .inl rfl⟩

private theorem number_complete {t rest : List Char} {n : JsonNumber} (h : NumText t n) (hr : NumStop rest) :
    number (t ++ rest) = some (n, rest) := by
  cases h with
  | mk neg is ft fracs et e hi hf he =>
    have hu := unsigned_complete neg hi hf he hr
    cases neg
    · obtain ⟨a, l, rfl, ha⟩ := digits_head hi.1
      simp only [Bool.false_eq_true, ite_false, List.nil_append] at hu ⊢
      unfold number
      split
      next r heq =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rw [heq.1] at ha; exact absurd ha (by decide)
      next => exact hu
    · simp only [ite_true] at hu ⊢
      show number ('-' :: (is ++ ft ++ et ++ rest)) = _
      exact hu

/-- What may follow a value with its trailing whitespace: nothing, or `,` `]` `}`. -/
private def ElemStop (rest : List Char) : Prop := ∀ c, rest.head? = some c → c = ',' ∨ c = ']' ∨ c = '}'

/-- The reader `pv` returns only what the grammar allows at depth `d`. -/
private def PvSound (pv : List Char → Option (Json × List Char)) (d : Nat) : Prop :=
  ∀ cs j rest, pv cs = some (j, rest) → ∃ t, cs = t ++ rest ∧ Grammar d t (.val j)

/-- The reader `pv` reads every text of the grammar at depth `d`, from an input of at most `bound` characters. -/
private def PvComplete (pv : List Char → Option (Json × List Char)) (d bound : Nat) : Prop :=
  ∀ t j rest, Grammar d t (.val j) → NumStop rest → (t ++ rest).length ≤ bound → pv (t ++ rest) = some (j, rest)

private theorem ws_split (cs : List Char) :
    cs = cs.takeWhile isWs ++ cs.dropWhile isWs ∧ ∀ c ∈ cs.takeWhile isWs, isWs c = true :=
  ⟨List.takeWhile_append_dropWhile.symm, mem_takeWhile cs⟩

private theorem val_head {d : Nat} {t : List Char} {j : Json} (h : Grammar d t (.val j)) :
    ∃ a l, t = a :: l ∧ isWs a = false ∧ a ≠ ']' ∧ a ≠ '}' := by
  cases h with
  | null | true | false => exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | num _ h =>
    obtain ⟨a, l, rfl, ha⟩ := numText_head h
    refine ⟨a, l, rfl, ?_⟩
    rcases ha with rfl | ha
    · exact ⟨by decide, by decide, by decide⟩
    · refine ⟨?_, ?_, ?_⟩
      · cases hw : isWs a
        · rfl
        · simp only [isWs, Bool.or_eq_true, beq_iff_eq] at hw
          rcases hw with ((rfl | rfl) | rfl) | rfl <;> exact absurd ha (by decide)
      · rintro rfl; exact absurd ha (by decide)
      · rintro rfl; exact absurd ha (by decide)
  | str _ h => exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | arrEmpty _ w hw => exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | arr h => exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | objEmpty _ w hw => exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | obj h hk => exact ⟨_, _, rfl, by decide, by decide, by decide⟩

private theorem ws_numStop {w rest : List Char} (hw : ∀ c ∈ w, isWs c = true) (hr : ElemStop rest) : NumStop (w ++ rest) := by
  intro c hc
  have : isWs c = true ∨ c = ',' ∨ c = ']' ∨ c = '}' := by
    cases w with
    | nil => exact .inr (hr c hc)
    | cons a l =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
      subst hc; exact .inl (hw _ (by simp))
  rcases this with hw | rfl | rfl | rfl
  · simp only [isWs, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩
  all_goals exact ⟨by decide, by decide, by decide, by decide⟩

private theorem elemStop_notWs {rest : List Char} (hr : ElemStop rest) : ∀ c, rest.head? = some c → isWs c = false := by
  intro c hc
  rcases hr c hc with rfl | rfl | rfl <;> decide

private theorem elem_sound {pv : List Char → Option (Json × List Char)} {d : Nat} (hpv : PvSound pv d)
    {cs rest : List Char} {j : Json} (h : elem pv cs = some (j, rest)) :
    ∃ t, cs = t ++ rest ∧ Grammar d t (.elem j) := by
  unfold elem at h
  split at h
  next j' r hp =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t, ht, hg⟩ := hpv _ _ _ hp
    obtain ⟨h1, hw1⟩ := ws_split cs
    obtain ⟨h2, hw2⟩ := ws_split r
    refine ⟨cs.takeWhile isWs ++ t ++ r.takeWhile isWs, ?_, .elem _ _ hw1 hw2 hg⟩
    rw [List.append_assoc, List.append_assoc, ← h2, ← ht]
    exact h1
  next => cases h

private theorem elem_complete {pv : List Char → Option (Json × List Char)} {d bound : Nat}
    (hpv : PvComplete pv d bound) {t rest : List Char} {j : Json} (h : Grammar d t (.elem j)) (hr : ElemStop rest)
    (hlen : (t ++ rest).length ≤ bound) : elem pv (t ++ rest) = some (j, rest) := by
  cases h with
  | elem w1 w2 h1 h2 h =>
    obtain ⟨a, l, rfl, ha, -, -⟩ := val_head h
    have hd1 : (w1 ++ (a :: l ++ (w2 ++ rest))).dropWhile isWs = a :: l ++ (w2 ++ rest) :=
      (takeWhile_append_stop h1 (by intro c hc; simp at hc; subst hc; exact ha)).2
    have hd2 : (w2 ++ rest).dropWhile isWs = rest := (takeWhile_append_stop h2 (elemStop_notWs hr)).2
    have hp := hpv _ _ (w2 ++ rest) h (ws_numStop h2 hr)
      (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
    simp only [elem, List.append_assoc, hd1, hp, hd2]

private theorem arrLoop_sound {pv : List Char → Option (Json × List Char)} {d : Nat} (hpv : PvSound pv d) :
    ∀ (fuel : Nat) (cs : List Char) (acc out : Array Json) (rest : List Char),
      arrLoop pv fuel cs acc = some (out, rest) →
      ∃ t xs, cs = t ++ ']' :: rest ∧ out = acc ++ xs.toArray ∧ Grammar d t (.elems xs) := by
  intro fuel
  induction fuel with
  | zero => intro cs acc out rest h; simp [arrLoop] at h
  | succ fuel ih =>
    intro cs acc out rest h
    rw [arrLoop] at h
    split at h
    next j r he =>
      obtain ⟨t0, rfl, hg⟩ := elem_sound hpv he
      obtain ⟨t, xs, rfl, rfl, hgs⟩ := ih _ _ _ _ h
      exact ⟨t0 ++ ',' :: t, j :: xs, by simp, by simp, .elemsCons hg hgs⟩
    next j r he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨t0, rfl, hg⟩ := elem_sound hpv he
      exact ⟨t0, [j], rfl, by simp, .elemsOne hg⟩
    next => cases h

private theorem arrLoop_complete {pv : List Char → Option (Json × List Char)} {d bound : Nat}
    (hpv : PvComplete pv d bound) :
    ∀ (xs : List Json) (t : List Char), Grammar d t (.elems xs) → ∀ (fuel : Nat) (acc : Array Json) (rest : List Char),
      xs.length ≤ fuel → (t ++ ']' :: rest).length ≤ bound →
      arrLoop pv fuel (t ++ ']' :: rest) acc = some (acc ++ xs.toArray, rest) := by
  intro xs
  induction xs with
  | nil => intro t h; cases h
  | cons x xs ih =>
    intro t h fuel acc rest hf hlen
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [arrLoop]
      cases h with
      | elemsOne h =>
        have := elem_complete hpv h (rest := ']' :: rest) (by intro c hc; simp at hc; subst hc; simp) hlen
        simp [this]
      | elemsCons h hs =>
        rename_i t0 ts
        have := elem_complete hpv h (rest := ',' :: (ts ++ ']' :: rest)) (by intro c hc; simp at hc; subst hc; simp)
          (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
        simp only [List.append_assoc, List.cons_append, this]
        rw [ih ts hs fuel _ rest (by simpa using hf)
          (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)]
        simp

private theorem elems_length {d : Nat} : ∀ (xs : List Json) (t : List Char), Grammar d t (.elems xs) → xs.length ≤ t.length + 1 := by
  intro xs
  induction xs with
  | nil => intro t h; cases h
  | cons x xs ih =>
    intro t h
    cases h with
    | elemsOne h => simp
    | elemsCons h hs => have := ih _ hs; simp; omega

private theorem elem_head {d : Nat} {t : List Char} {j : Json} (h : Grammar d t (.elem j)) (rest : List Char) :
    ∃ a l, (t ++ rest).dropWhile isWs = a :: l ∧ a ≠ ']' ∧ a ≠ '}' := by
  cases h with
  | elem w1 w2 h1 h2 h =>
    obtain ⟨a, l, rfl, ha, hb, hc⟩ := val_head h
    refine ⟨a, l ++ w2 ++ rest, ?_, hb, hc⟩
    have := (takeWhile_append_stop (r := a :: (l ++ w2 ++ rest)) h1
      (by intro c hc; simp at hc; subst hc; exact ha)).2
    simpa [List.append_assoc] using this

private theorem elems_head {d : Nat} {t : List Char} {xs : List Json} (h : Grammar d t (.elems xs)) (rest : List Char) :
    ∃ a l, (t ++ rest).dropWhile isWs = a :: l ∧ a ≠ ']' := by
  cases h with
  | elemsOne h => obtain ⟨a, l, h1, h2, _⟩ := elem_head h rest; exact ⟨a, l, h1, h2⟩
  | @elemsCons _ t0 ts _ _ h hs =>
    obtain ⟨a, l, h1, h2, _⟩ := elem_head h (',' :: ts ++ rest)
    exact ⟨a, l, by simpa [List.append_assoc] using h1, h2⟩

private theorem member_sound {pv : List Char → Option (Json × List Char)} {d : Nat} (hpv : PvSound pv d)
    {cs rest : List Char} {kv : String × Json} (h : member pv cs = some (kv, rest)) :
    ∃ t, cs = t ++ rest ∧ Grammar d t (.member kv) := by
  unfold member at h
  split at h
  next r hq =>
    split at h
    next k r2 hs =>
      split at h
      next r3 hc =>
        split at h
        next j rest' he =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨t, rfl, hg⟩ := elem_sound hpv he
          obtain ⟨tk, s', rfl, hk, hb⟩ := strLoop_sound _ _ _ _ _ (Nat.le_refl _) hs
          simp only [List.reverse_nil, List.nil_append] at hk
          subst hk
          obtain ⟨h1, hw1⟩ := ws_split cs
          obtain ⟨h2, hw2⟩ := ws_split r2
          refine ⟨cs.takeWhile isWs ++ '"' :: tk ++ '"' :: r2.takeWhile isWs ++ ':' :: t, ?_,
            .member _ _ hw1 hw2 hb hg⟩
          have e1 : cs = cs.takeWhile isWs ++ '"' :: (tk ++ '"' :: r2) := by rw [← hq]; exact h1
          have e2 : r2 = r2.takeWhile isWs ++ ':' :: (t ++ rest') := by rw [← hc]; exact h2
          rw [e2] at e1
          simpa [List.append_assoc] using e1
        next => cases h
      next => cases h
    next => cases h
  next => cases h

private theorem member_complete {pv : List Char → Option (Json × List Char)} {d bound : Nat}
    (hpv : PvComplete pv d bound) {t rest : List Char} {kv : String × Json} (h : Grammar d t (.member kv))
    (hr : ElemStop rest) (hlen : (t ++ rest).length ≤ bound) : member pv (t ++ rest) = some (kv, rest) := by
  cases h with
  | @member _ t' k ks j w1 w2 h1 h2 hk h =>
    have hd1 : (w1 ++ ('"' :: (k ++ ('"' :: (w2 ++ (':' :: (t' ++ rest))))))).dropWhile isWs =
        '"' :: (k ++ ('"' :: (w2 ++ (':' :: (t' ++ rest))))) :=
      (takeWhile_append_stop h1 (by intro c hc; simp at hc; subst hc; decide)).2
    have hd2 : (w2 ++ (':' :: (t' ++ rest))).dropWhile isWs = ':' :: (t' ++ rest) :=
      (takeWhile_append_stop h2 (by intro c hc; simp at hc; subst hc; decide)).2
    have hs := strLoop_complete hk (w2 ++ (':' :: (t' ++ rest))) []
    have he := elem_complete hpv h hr (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
    simp only [member, List.append_assoc, List.cons_append, hd1, hs, hd2, he, List.reverse_nil, List.nil_append]

private theorem member_head {d : Nat} {t : List Char} {kv : String × Json} (h : Grammar d t (.member kv)) (rest : List Char) :
    ∃ l, (t ++ rest).dropWhile isWs = '"' :: l := by
  cases h with
  | @member _ t' k ks j w1 w2 h1 h2 hk h =>
    refine ⟨k ++ '"' :: w2 ++ ':' :: t' ++ rest, ?_⟩
    have := (takeWhile_append_stop (r := '"' :: (k ++ '"' :: w2 ++ ':' :: t' ++ rest)) h1
      (by intro c hc; simp at hc; subst hc; decide)).2
    simpa [List.append_assoc] using this

private theorem members_head {d : Nat} {t : List Char} {kvs : List (String × Json)} (h : Grammar d t (.members kvs))
    (rest : List Char) : ∃ l, (t ++ rest).dropWhile isWs = '"' :: l := by
  cases h with
  | membersOne h => exact member_head h rest
  | @membersCons _ t0 ts _ _ h hs =>
    obtain ⟨l, h1⟩ := member_head h (',' :: ts ++ rest)
    exact ⟨l, by simpa [List.append_assoc] using h1⟩

private theorem members_length {d : Nat} :
    ∀ (kvs : List (String × Json)) (t : List Char), Grammar d t (.members kvs) → kvs.length ≤ t.length + 1 := by
  intro kvs
  induction kvs with
  | nil => intro t h; cases h
  | cons x xs ih =>
    intro t h
    cases h with
    | membersOne h => simp
    | membersCons h hs => have := ih _ hs; simp; omega

/-- `seen` holds exactly the keys of `acc`. -/
private def SeenOk (seen : Std.TreeSet String) (acc : Array (String × Json)) : Prop :=
  ∀ k, seen.contains k = true ↔ k ∈ acc.toList.map (·.1)

private theorem seenOk_empty : SeenOk ∅ #[] := by
  intro k; simp [Std.TreeSet.contains_emptyc]

private theorem seenOk_push {seen : Std.TreeSet String} {acc : Array (String × Json)} (h : SeenOk seen acc)
    (kv : String × Json) : SeenOk (seen.insert kv.1) (acc.push kv) := by
  intro k
  rw [Std.TreeSet.contains_insert]
  simp only [Bool.or_eq_true, beq_iff_eq, Std.compare_eq_iff_eq, h k, Array.toList_push, List.map_append,
    List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
  constructor
  · rintro (rfl | h) <;> simp [*]
  · rintro (h | rfl) <;> simp [*]

private theorem objLoop_sound {pv : List Char → Option (Json × List Char)} {d : Nat} (hpv : PvSound pv d) :
    ∀ (fuel : Nat) (cs : List Char) (seen : Std.TreeSet String) (acc : Array (String × Json))
      (out : List (String × Json)) (rest : List Char), SeenOk seen acc → (acc.toList.map (·.1)).Nodup →
      objLoop pv fuel cs seen acc = some (out, rest) →
      ∃ t kvs, cs = t ++ '}' :: rest ∧ out = acc.toList ++ kvs ∧ Grammar d t (.members kvs) ∧
        (out.map (·.1)).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro cs seen acc out rest _ _ h; simp [objLoop] at h
  | succ fuel ih =>
    intro cs seen acc out rest hseen hnd h
    rw [objLoop] at h
    split at h
    next kv r hm =>
      split at h
      next => cases h
      next hc =>
        obtain ⟨t0, rfl, hg⟩ := member_sound hpv hm
        have hnot : kv.1 ∉ acc.toList.map (·.1) := fun hin => hc ((hseen kv.1).mpr hin)
        have hnd' : ((acc.push kv).toList.map (·.1)).Nodup := by
          simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
          exact List.nodup_append.mpr ⟨hnd, by simp, by
            intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hnot ha⟩
        obtain ⟨t, kvs, rfl, rfl, hgs, hout⟩ := ih _ _ _ _ _ (seenOk_push hseen kv) hnd' h
        exact ⟨t0 ++ ',' :: t, kv :: kvs, by simp, by simp, .membersCons hg hgs, hout⟩
    next kv r hm =>
      split at h
      next => cases h
      next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t0, rfl, hg⟩ := member_sound hpv hm
        have hnot : kv.1 ∉ acc.toList.map (·.1) := fun hin => hc ((hseen kv.1).mpr hin)
        refine ⟨t0, [kv], rfl, by simp, .membersOne hg, ?_⟩
        simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.mpr ⟨hnd, by simp, by
          intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hnot ha⟩
    next => cases h

private theorem objLoop_complete {pv : List Char → Option (Json × List Char)} {d bound : Nat}
    (hpv : PvComplete pv d bound) :
    ∀ (kvs : List (String × Json)) (t : List Char), Grammar d t (.members kvs) →
      ∀ (fuel : Nat) (seen : Std.TreeSet String) (acc : Array (String × Json)) (rest : List Char),
      kvs.length ≤ fuel → SeenOk seen acc → ((acc.toList ++ kvs).map (·.1)).Nodup →
      (t ++ '}' :: rest).length ≤ bound →
      objLoop pv fuel (t ++ '}' :: rest) seen acc = some (acc.toList ++ kvs, rest) := by
  intro kvs
  induction kvs with
  | nil => intro t h; cases h
  | cons kv kvs ih =>
    intro t h fuel seen acc rest hf hseen hnd hlen
    have hnot : seen.contains kv.1 = false := by
      cases hc : seen.contains kv.1
      · rfl
      · have hin := (hseen kv.1).mp hc
        simp only [List.map_append, List.map_cons] at hnd
        have := (List.nodup_append.mp hnd).2.2 _ hin kv.1 (by simp)
        exact absurd rfl this
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [objLoop]
      cases h with
      | membersOne h =>
        have := member_complete hpv h (rest := '}' :: rest) (by intro c hc; simp at hc; subst hc; simp) hlen
        simp [this, hnot]
      | @membersCons _ t0 ts _ _ h hs =>
        have := member_complete hpv h (rest := ',' :: (ts ++ '}' :: rest))
          (by intro c hc; simp at hc; subst hc; simp)
          (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
        simp only [List.append_assoc, List.cons_append, this, hnot]
        rw [ih ts hs fuel _ _ rest (by simpa using hf) (seenOk_push hseen kv) (by simpa using hnd)
          (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)]
        simp

private theorem value_sound (fuel : Nat) : ∀ d, PvSound (value fuel d) d := by
  intro d
  induction d with
  | zero =>
    intro cs j rest h
    unfold value at h
    split at h
    next r => cases h; exact ⟨_, rfl, .null _⟩
    next r => cases h; exact ⟨_, rfl, .true _⟩
    next r => cases h; exact ⟨_, rfl, .false _⟩
    next r =>
      split at h
      next s r' hs =>
        cases h
        obtain ⟨t, s', rfl, hk, hb⟩ := strLoop_sound _ _ _ _ _ (Nat.le_refl _) hs
        simp only [List.reverse_nil, List.nil_append] at hk
        subst hk
        exact ⟨'"' :: t ++ ['"'], by simp, .str _ hb⟩
      next => cases h
    next r => cases h
    next r => cases h
    next =>
      split at h
      next n r hn =>
        cases h
        obtain ⟨t, rfl, ht⟩ := number_sound hn
        exact ⟨t, rfl, .num _ ht⟩
      next => cases h
  | succ d ih =>
    intro cs j rest h
    unfold value at h
    split at h
    next r => cases h; exact ⟨_, rfl, .null _⟩
    next r => cases h; exact ⟨_, rfl, .true _⟩
    next r => cases h; exact ⟨_, rfl, .false _⟩
    next r =>
      split at h
      next s r' hs =>
        cases h
        obtain ⟨t, s', rfl, hk, hb⟩ := strLoop_sound _ _ _ _ _ (Nat.le_refl _) hs
        simp only [List.reverse_nil, List.nil_append] at hk
        subst hk
        exact ⟨'"' :: t ++ ['"'], by simp, .str _ hb⟩
      next => cases h
    next r =>
      simp only at h
      split at h
      next r' hd =>
        cases h
        obtain ⟨h1, hw⟩ := ws_split r
        refine ⟨'[' :: r.takeWhile isWs ++ [']'], ?_, .arrEmpty _ _ hw⟩
        rw [hd] at h1
        simpa using h1
      next =>
        split at h
        next xs r' ha =>
          cases h
          obtain ⟨t, ys, rfl, hx, hg⟩ := arrLoop_sound ih _ _ _ _ _ ha
          subst hx
          exact ⟨'[' :: t ++ [']'], by simp, by simpa using Grammar.arr hg⟩
        next => cases h
    next r =>
      simp only at h
      split at h
      next r' hd =>
        cases h
        obtain ⟨h1, hw⟩ := ws_split r
        refine ⟨'{' :: r.takeWhile isWs ++ ['}'], ?_, .objEmpty _ _ hw⟩
        rw [hd] at h1
        simpa using h1
      next =>
        split at h
        next kvs r' ho =>
          cases h
          obtain ⟨t, ys, rfl, hx, hg, hnd⟩ := objLoop_sound ih _ _ _ _ _ _ seenOk_empty (by simp) ho
          simp only [List.nil_append] at hx
          subst hx
          exact ⟨'{' :: t ++ ['}'], by simp, .obj hg hnd⟩
        next => cases h
    next =>
      split at h
      next n r hn =>
        cases h
        obtain ⟨t, rfl, ht⟩ := number_sound hn
        exact ⟨t, rfl, .num _ ht⟩
      next => cases h

private theorem value_num {fuel d : Nat} {a : Char} {l : List Char} (ha : a = '-' ∨ a.isDigit = true) :
    value fuel d (a :: l) = match number (a :: l) with
      | some (n, rest) => some (.num n, rest)
      | none => none := by
  have hn : a ≠ 'n' := by rintro rfl; rcases ha with h | h <;> exact absurd h (by decide)
  have ht : a ≠ 't' := by rintro rfl; rcases ha with h | h <;> exact absurd h (by decide)
  have hf : a ≠ 'f' := by rintro rfl; rcases ha with h | h <;> exact absurd h (by decide)
  have hq : a ≠ '"' := by rintro rfl; rcases ha with h | h <;> exact absurd h (by decide)
  have hb : a ≠ '[' := by rintro rfl; rcases ha with h | h <;> exact absurd h (by decide)
  have hc : a ≠ '{' := by rintro rfl; rcases ha with h | h <;> exact absurd h (by decide)
  unfold value
  split
  next heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 hn
  next heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 ht
  next heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 hf
  next heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 hq
  next heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 hb
  next heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 hc
  next => rfl

private theorem value_complete (fuel : Nat) : ∀ d, PvComplete (value fuel d) d fuel := by
  intro d
  induction d with
  | zero =>
    intro t j rest h hr hlen
    cases h with
    | null => simp [value]
    | true => simp [value]
    | false => simp [value]
    | num _ h =>
      obtain ⟨a, l, rfl, ha⟩ := numText_head h
      rw [List.cons_append, value_num ha, ← List.cons_append, number_complete h hr]
    | str _ h =>
      have := strLoop_complete h rest []
      simp [value, this]
  | succ d ih =>
    intro t j rest h hr hlen
    cases h with
    | null => simp [value]
    | true => simp [value]
    | false => simp [value]
    | num _ h =>
      obtain ⟨a, l, rfl, ha⟩ := numText_head h
      rw [List.cons_append, value_num ha, ← List.cons_append, number_complete h hr]
    | str _ h =>
      have := strLoop_complete h rest []
      simp [value, this]
    | arrEmpty _ w hw =>
      have := (takeWhile_append_stop (r := ']' :: rest) hw (by intro c hc; simp at hc; subst hc; decide)).2
      simp [value, this]
    | @arr _ t' xs h =>
      obtain ⟨a, l, hd, ha⟩ := elems_head h (']' :: rest)
      have hl := elems_length xs t' h
      have := arrLoop_complete ih xs t' h fuel #[] rest
        (by simp only [List.length_append, List.length_cons] at hlen; omega)
        (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
      simp only [value, List.cons_append, List.append_assoc, List.nil_append]
      rw [hd]
      split
      next heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 ha
      next => simp [this]
    | objEmpty _ w hw =>
      have := (takeWhile_append_stop (r := '}' :: rest) hw (by intro c hc; simp at hc; subst hc; decide)).2
      simp [value, this]
    | @obj _ t' kvs h hk =>
      obtain ⟨l, hd⟩ := members_head h ('}' :: rest)
      have hl := members_length kvs t' h
      have := objLoop_complete ih kvs t' h fuel ∅ #[] rest
        (by simp only [List.length_append, List.length_cons] at hlen; omega) seenOk_empty (by simpa using hk)
        (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
      simp only [value, List.cons_append, List.append_assoc, List.nil_append]
      rw [hd]
      simp [this]

/-- `parse` returns a value for a text exactly when the grammar relates the text, with whitespace allowed around the
    value, to that value. -/
theorem parse_ok_iff (s : String) (j : Json) : parse s = .ok j ↔ Grammar maxDepth s.toList (.elem j) := by
  unfold parse
  constructor
  · intro h
    split at h
    next j' he =>
      cases h
      obtain ⟨t, ht, hg⟩ := elem_sound (value_sound _ maxDepth) he
      rw [List.append_nil] at ht
      rw [ht]; exact hg
    next => cases h
  · intro h
    have := elem_complete (value_complete s.toList.length maxDepth) h (rest := []) (by intro c hc; simp at hc)
      (by simp)
    rw [List.append_nil] at this
    rw [this]

/-- A text denotes at most one value. -/
theorem grammar_unique (s : String) (j j' : Json) (h : Grammar maxDepth s.toList (.elem j))
    (h' : Grammar maxDepth s.toList (.elem j')) : j = j' := by
  have h1 := (parse_ok_iff s j).mpr h
  have h2 := (parse_ok_iff s j').mpr h'
  rw [h1] at h2
  cases h2; rfl

/-- Every failure of `parse` is the same fixed text: nothing of the input reaches the error. -/
theorem parse_error (s e : String) (h : parse s = .error e) : e = "invalid JSON" := by
  unfold parse at h
  split at h <;> cases h
  rfl

/-! ## The writer's text is in the grammar -/

private theorem digitsVal_append (l : List Char) (c : Char) : digitsVal (l ++ [c]) = 10 * digitsVal l + (c.toNat - 48) := by
  simp [digitsVal, List.foldl_append]

private theorem digitChar_facts : ∀ k : Fin 10, (Char.ofNat (48 + k.val)).toNat - 48 = k.val ∧
    (Char.ofNat (48 + k.val)).isDigit = true ∧ (k.val ≠ 0 → Char.ofNat (48 + k.val) ≠ '0') := by decide

private theorem natDigits_spec : ∀ (n : Nat), digitsVal (natDigits n) = n ∧ Digits (natDigits n) ∧
    (n ≠ 0 → (natDigits n).head? ≠ some '0') := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natDigits]
    split
    next h =>
      have := digitChar_facts ⟨n, h⟩
      refine ⟨by simpa [digitsVal] using this.1, ⟨by simp, by simpa using this.2.1⟩, ?_⟩
      intro hn; simpa using this.2.2 hn
    next h =>
      obtain ⟨h1, h2, h3⟩ := ih (n / 10) (by omega)
      have := digitChar_facts ⟨n % 10, by omega⟩
      refine ⟨?_, ⟨by simp, ?_⟩, ?_⟩
      · rw [digitsVal_append, h1, this.1]; exact Nat.div_add_mod n 10
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact h2.2 c hc
        · simp at hc; subst hc; exact this.2.1
      · intro _
        obtain ⟨a, l, hal, _⟩ := digits_head h2
        have := h3 (by omega)
        rw [hal] at this ⊢
        simpa using this

private theorem natDigits_zero : natDigits 0 = ['0'] := by rw [natDigits]; rfl

private theorem natDigits_intText (n : Nat) : IntText (natDigits n) := by
  refine ⟨(natDigits_spec n).2.1, ?_⟩
  by_cases h : n = 0
  · subst h; exact .inl natDigits_zero
  · exact .inr ((natDigits_spec n).2.2 h)

private theorem numText_grammar (n : JsonNumber) : NumText (numText n) n := by
  obtain ⟨m, e⟩ := n
  have hm : (if m < 0 then (-1 : Int) else 1) * (digitsVal (natDigits m.natAbs ++ []) : Int) = m := by
    rw [List.append_nil, (natDigits_spec _).1]
    split <;> omega
  have key : ∀ (et : List Char), ExpText et e →
      NumText ((if decide (m < 0) then ['-'] else []) ++ natDigits m.natAbs ++ [] ++ et) ⟨m, e⟩ := by
    intro et het
    have := NumText.mk (decide (m < 0)) (natDigits m.natAbs) [] [] et e (natDigits_intText _) .none het
    simp only [decide_eq_true_eq, hm, List.length_nil, Int.natCast_zero, Int.sub_zero] at this
    simpa using this
  have hi : intText m = (if decide (m < 0) then ['-'] else []) ++ natDigits m.natAbs ++ [] := by
    unfold intText; split <;> simp [*]
  unfold numText
  rw [hi]
  have het : ExpText (if e = 0 then [] else 'e' :: intText e) e := by
    split
    next he => subst he; exact .none
    next he =>
      unfold intText
      split
      next hneg =>
        have := ExpText.minus 'e' (natDigits e.natAbs) (.inl rfl) (natDigits_spec _).2.1
        rw [(natDigits_spec _).1] at this
        have he' : -(e.natAbs : Int) = e := by omega
        rw [he'] at this; exact this
      next hneg =>
        have := ExpText.bare 'e' (natDigits e.natAbs) (.inl rfl) (natDigits_spec _).2.1
        rw [(natDigits_spec _).1] at this
        have he' : (e.natAbs : Int) = e := by omega
        rw [he'] at this; exact this
  exact key _ het

private theorem hexDigit_facts : ∀ k : Fin 32, hex4 '0' '0' (hexDigit (k.val / 16)) (hexDigit (k.val % 16)) = some k.val := by
  decide

private theorem escapeChar_item (c : Char) : StrItem (escapeChar c) c := by
  unfold escapeChar
  split
  next h => subst h; exact .esc '"' '"' (by decide)
  next =>
    split
    next h => subst h; exact .esc '\\' '\\' (by decide)
    next =>
      split
      next h => subst h; exact .esc 'n' '\n' (by decide)
      next =>
        split
        next h => subst h; exact .esc 'r' '\r' (by decide)
        next =>
          split
          next h => exact .raw c ‹_› ‹_› h
          next h =>
            have := StrItem.uni '0' '0' (hexDigit (c.toNat / 16)) (hexDigit (c.toNat % 16)) c.toNat
              (hexDigit_facts ⟨c.toNat, by omega⟩) (.inl (by omega))
            rwa [Char.ofNat_toNat] at this

private theorem escape_body (l : List Char) : StrBody (l.flatMap escapeChar) l := by
  induction l with
  | nil => exact .nil
  | cons c l ih => exact .cons (escapeChar_item c) ih

private theorem strText_grammar (d : Nat) (s : String) : Grammar d (strText s) (.val (.str s)) := by
  have := Grammar.str d (escape_body s.toList)
  rwa [String.ofList_toList] at this

mutual

theorem text_grammar : ∀ (j : Json) (d : Nat), Valid d j → Grammar d (text j) (.val j)
  | .null, d, _ => by rw [text]; exact .null d
  | .bool true, d, _ => by rw [text]; exact .true d
  | .bool false, d, _ => by rw [text]; exact .false d
  | .num n, d, _ => by rw [text]; exact .num d (numText_grammar n)
  | .str s, d, _ => by rw [text]; exact strText_grammar d s
  | .arr ⟨xs⟩, 0, h => by simp [Valid] at h
  | .arr ⟨[]⟩, d + 1, _ => by
    rw [text, elemsText]
    exact .arrEmpty d [] (by simp)
  | .arr ⟨x :: xs⟩, d + 1, h => by
    rw [text]
    rw [Valid] at h
    exact .arr (elemsText_grammar (x :: xs) d h (by simp))
  | .obj kvs, 0, h => by simp [Valid] at h
  | .obj [], d + 1, _ => by
    rw [text, membersText]
    exact .objEmpty d [] (by simp)
  | .obj (kv :: kvs), d + 1, h => by
    rw [text]
    rw [Valid] at h
    exact .obj (membersText_grammar (kv :: kvs) d h.2 (by simp)) h.1

theorem elemsText_grammar : ∀ (xs : List Json) (d : Nat), ValidElems d xs → xs ≠ [] →
    Grammar d (elemsText xs) (.elems xs)
  | [], _, _, h => absurd rfl h
  | [x], d, h, _ => by
    rw [elemsText]
    rw [ValidElems] at h
    have := Grammar.elem [] [] (by simp) (by simp) (text_grammar x d h.1)
    simp only [List.nil_append, List.append_nil] at this
    exact .elemsOne this
  | x :: y :: xs, d, h, _ => by
    rw [elemsText]
    rw [ValidElems] at h
    have := Grammar.elem [] [] (by simp) (by simp) (text_grammar x d h.1)
    simp only [List.nil_append, List.append_nil] at this
    exact .elemsCons this (elemsText_grammar (y :: xs) d h.2 (by simp))

theorem membersText_grammar : ∀ (kvs : List (String × Json)) (d : Nat), ValidMembers d kvs → kvs ≠ [] →
    Grammar d (membersText kvs) (.members kvs)
  | [], _, _, h => absurd rfl h
  | [(k, v)], d, h, _ => by
    rw [membersText]
    rw [ValidMembers] at h
    have he := Grammar.elem [] [] (by simp) (by simp) (text_grammar v d h.1)
    simp only [List.nil_append, List.append_nil] at he
    have := Grammar.member [] [] (by simp) (by simp) (escape_body k.toList) he
    simp only [List.nil_append, String.ofList_toList] at this
    have hs := Grammar.membersOne this
    simpa only [strText, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using hs
  | (k, v) :: kv :: kvs, d, h, _ => by
    rw [membersText]
    rw [ValidMembers] at h
    have he := Grammar.elem [] [] (by simp) (by simp) (text_grammar v d h.1)
    simp only [List.nil_append, List.append_nil] at he
    have := Grammar.member [] [] (by simp) (by simp) (escape_body k.toList) he
    simp only [List.nil_append, String.ofList_toList] at this
    have hs := Grammar.membersCons this (membersText_grammar (kv :: kvs) d h.2 (by simp))
    simpa only [strText, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using hs

end

mutual

private theorem emit_eq : ∀ (j : Json) (acc : List Char), emit j acc = (text j).reverse ++ acc
  | .null, acc => by rw [emit, text]; rfl
  | .bool true, acc => by rw [emit, text]; rfl
  | .bool false, acc => by rw [emit, text]; rfl
  | .num n, acc => by rw [emit, text, List.reverseAux_eq]
  | .str s, acc => by rw [emit, text, List.reverseAux_eq]
  | .arr ⟨xs⟩, acc => by
    rw [emit, text, emitElems_eq xs]
    simp
  | .obj kvs, acc => by
    rw [emit, text, emitMembers_eq kvs]
    simp

private theorem emitElems_eq : ∀ (xs : List Json) (acc : List Char), emitElems xs acc = (elemsText xs).reverse ++ acc
  | [], acc => by rw [emitElems, elemsText]; rfl
  | [x], acc => by rw [emitElems, elemsText, emit_eq x]
  | x :: y :: xs, acc => by
    rw [emitElems, elemsText, emitElems_eq (y :: xs), emit_eq x]
    simp

private theorem emitMembers_eq : ∀ (kvs : List (String × Json)) (acc : List Char),
    emitMembers kvs acc = (membersText kvs).reverse ++ acc
  | [], acc => by rw [emitMembers, membersText]; rfl
  | [(k, v)], acc => by
    rw [emitMembers, membersText, emit_eq v, List.reverseAux_eq]
    simp
  | (k, v) :: kv :: kvs, acc => by
    rw [emitMembers, membersText, emitMembers_eq (kv :: kvs), emit_eq v, List.reverseAux_eq]
    simp

end

/-- The text `compress` writes is the text `text` gives: the accumulator of `emit` changes how the text is computed,
    not the text. -/
theorem compress_eq (j : Json) : compress j = String.ofList (text j) := by
  rw [compress, emit_eq]
  simp

/-- The text `compress` writes of an array is `[`, the elements' texts separated by commas, and `]`. -/
theorem compress_arr (xs : Array Json) : (compress (.arr xs)).toList = '[' :: elemsText xs.toList ++ [']'] := by
  obtain ⟨xs⟩ := xs
  rw [compress_eq, String.toList_ofList, text]

/-- `parse` reads the text `compress` writes back as the same value, for every value whose objects hold no key twice
    and whose arrays and objects are nested at most `maxDepth` deep. -/
theorem parse_compress (j : Json) (h : Valid maxDepth j) : parse (compress j) = .ok j := by
  rw [parse_ok_iff, compress_eq, String.toList_ofList]
  have := Grammar.elem [] [] (by simp) (by simp) (text_grammar j maxDepth h)
  simpa only [List.nil_append, List.append_nil] using this

/-! ## Objects built from fields, and numbers read as integers -/

private theorem insertField_find (k : String) (v : Json) (k' : String) : ∀ l : List (String × Json),
    (insertField k v l).find? (fun p => p.1 == k') = if k = k' then some (k, v) else l.find? (fun p => p.1 == k') := by
  intro l
  induction l with
  | nil => by_cases h : k = k' <;> simp [insertField, h]
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    rw [insertField]
    split
    next hc => by_cases h : k = k' <;> simp [List.find?_cons, h]
    next hc =>
      have hk : k = a1 := Std.compare_eq_iff_eq.mp hc
      subst hk
      by_cases h : k = k' <;> simp [h]
    next hc =>
      have hk : a1 ≠ k := by
        rintro rfl
        have := Std.ReflCmp.compare_self (cmp := (compare : String → String → Ordering)) (a := a1)
        rw [this] at hc; cases hc
      simp only [List.find?_cons, ih]
      by_cases h1 : a1 = k'
      · have h2 : ¬ k = k' := fun h => hk (h1.trans h.symm)
        have hb : (a1 == k') = true := by simpa using h1
        simp [hb, h2]
      · have hb : (a1 == k') = false := by simpa using h1
        simp [hb]

theorem fieldsOf_find (fields : List (String × Json)) (k : String) :
    (fieldsOf fields).find? (fun p => p.1 == k) = fields.reverse.find? (fun p => p.1 == k) := by
  suffices h : ∀ acc : List (String × Json),
      (fields.foldl (fun acc p => insertField p.1 p.2 acc) acc).find? (fun p => p.1 == k) =
        (fields.reverse.find? (fun p => p.1 == k)).or (acc.find? (fun p => p.1 == k)) by
    simpa [fieldsOf] using h []
  induction fields with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    obtain ⟨a1, a2⟩ := a
    rw [List.foldl_cons, ih, insertField_find, List.reverse_cons, List.find?_append]
    by_cases h : a1 = k
    · subst h; cases List.find? (fun p => p.1 == a1) l.reverse <;> simp
    · cases List.find? (fun p => p.1 == k) l.reverse <;> simp [h]

/-- Which value `mkObj` holds under a key, for any list of fields: the value of the last field with that key, and
    nothing if no field has it. So a repeated key keeps its last value, and no field changes what is held under
    another key. -/
theorem mkObj_get (fields : List (String × Json)) (k : String) :
    (mkObj fields).get? k = (fields.reverse.find? fun p => p.1 == k).map (·.2) := by
  simp only [mkObj, get?, fieldsOf_find]

private theorem insertField_mem (k : String) (v : Json) : ∀ (l : List (String × Json)) (p : String × Json),
    p ∈ insertField k v l → p = (k, v) ∨ p ∈ l := by
  intro l
  induction l with
  | nil => intro p hp; simpa [insertField] using hp
  | cons a l ih =>
    intro p hp
    rw [insertField] at hp
    split at hp
    next => simpa using hp
    next =>
      rcases List.mem_cons.mp hp with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    next =>
      rcases List.mem_cons.mp hp with h | h
      · exact .inr (by simp [h])
      · rcases ih p h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

private theorem insertField_sorted (k : String) (v : Json) : ∀ (l : List (String × Json)),
    l.Pairwise (fun a b => compare a.1 b.1 = .lt) → (insertField k v l).Pairwise (fun a b => compare a.1 b.1 = .lt) := by
  intro l
  induction l with
  | nil => intro _; simp [insertField]
  | cons a l ih =>
    intro h
    obtain ⟨hal, hl⟩ := List.pairwise_cons.mp h
    rw [insertField]
    split
    next hc =>
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hc
      · exact Std.TransCmp.lt_trans hc (hal b hb)
    next hc =>
      have hk : k = a.1 := Std.compare_eq_iff_eq.mp hc
      exact List.pairwise_cons.mpr ⟨fun b hb => by simpa [hk] using hal b hb, hl⟩
    next hc =>
      refine List.pairwise_cons.mpr ⟨?_, ih hl⟩
      intro b hb
      rcases insertField_mem k v l b hb with rfl | hb
      · exact Std.OrientedCmp.gt_iff_lt.mp hc
      · exact hal b hb

/-- The members of the object `mkObj` builds are in strictly ascending order of keys. -/
theorem fieldsOf_sorted (fields : List (String × Json)) :
    (fieldsOf fields).Pairwise fun a b => compare a.1 b.1 = .lt := by
  suffices h : ∀ acc : List (String × Json), acc.Pairwise (fun a b => compare a.1 b.1 = .lt) →
      (fields.foldl (fun acc p => insertField p.1 p.2 acc) acc).Pairwise (fun a b => compare a.1 b.1 = .lt) from
    h [] List.Pairwise.nil
  induction fields with
  | nil => intro acc h; exact h
  | cons a l ih => intro acc h; exact ih _ (insertField_sorted _ _ _ h)

/-- So no key occurs twice among them. -/
theorem fieldsOf_nodup (fields : List (String × Json)) : ((fieldsOf fields).map (·.1)).Nodup := by
  have h := fieldsOf_sorted fields
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine h.imp ?_
  intro a b hc heq
  have := Std.ReflCmp.compare_self (cmp := (compare : String → String → Ordering)) (a := b.1)
  rw [heq, this] at hc; cases hc

/-- Every member of the object `mkObj` builds is one of the fields. -/
theorem fieldsOf_mem (fields : List (String × Json)) (p : String × Json) (h : p ∈ fieldsOf fields) : p ∈ fields := by
  have key : ∀ (fields acc : List (String × Json)),
      p ∈ fields.foldl (fun acc p => insertField p.1 p.2 acc) acc → p ∈ fields ∨ p ∈ acc := by
    intro fields
    induction fields with
    | nil => intro acc h; exact .inr h
    | cons a l ih =>
      intro acc h
      rcases ih _ h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases insertField_mem _ _ _ _ h with h | h
        · exact .inl (by simp [h])
        · exact .inr h
  simpa using key fields [] h

private theorem validElems_iff (d : Nat) : ∀ xs : List Json, ValidElems d xs ↔ ∀ x ∈ xs, Valid d x := by
  intro xs
  induction xs with
  | nil => simp [ValidElems]
  | cons x xs ih => rw [ValidElems, ih]; simp

private theorem validMembers_iff (d : Nat) : ∀ kvs : List (String × Json), ValidMembers d kvs ↔ ∀ kv ∈ kvs, Valid d kv.2 := by
  intro kvs
  induction kvs with
  | nil => simp [ValidMembers]
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; rw [ValidMembers, ih]; simp

/-- An array is valid at depth `d + 1` exactly when its elements are valid at depth `d`. -/
theorem valid_arr (d : Nat) (xs : Array Json) : Valid (d + 1) (.arr xs) ↔ ∀ x ∈ xs.toList, Valid d x := by
  obtain ⟨xs⟩ := xs
  rw [Valid, validElems_iff]

/-- An object is valid at depth `d + 1` exactly when no key occurs twice and its values are valid at depth `d`. -/
theorem valid_obj (d : Nat) (kvs : List (String × Json)) :
    Valid (d + 1) (.obj kvs) ↔ (kvs.map (·.1)).Nodup ∧ ∀ kv ∈ kvs, Valid d kv.2 := by
  rw [Valid, validMembers_iff]

/-- The object `mkObj` builds is valid when the fields' values are. -/
theorem valid_mkObj (d : Nat) (fields : List (String × Json)) (h : ∀ kv ∈ fields, Valid d kv.2) :
    Valid (d + 1) (mkObj fields) :=
  (valid_obj d _).mpr ⟨fieldsOf_nodup fields, fun kv hkv => h kv (fieldsOf_mem fields kv hkv)⟩

/-- What `toInt?` returns: `i` exactly when the number denotes the integer `i` (for an exponent that is not negative,
    the mantissa times that power of ten; for a negative exponent, the integer whose product with that power of ten
    is the mantissa) and `i` has at most `maxIntDigits` decimal digits. So the result depends on the number denoted
    and not on how it is written: `1`, `1.0` and `10e-1` are all read as 1. -/
theorem _root_.Nyxis.Internal.JsonNumber.toInt?_eq_some (n : JsonNumber) (i : Int) :
    n.toInt? = some i ↔
      i.natAbs < 10 ^ maxIntDigits ∧
      ((0 ≤ n.exponent ∧ i = n.mantissa * (10 : Int) ^ n.exponent.toNat) ∨
       (n.exponent < 0 ∧ i * (10 : Int) ^ (-n.exponent).toNat = n.mantissa)) := by
  have hbig : (0 : Nat) < 10 ^ maxIntDigits := Nat.pow_pos (by decide)
  unfold JsonNumber.toInt?
  split
  next hm =>
    constructor
    · intro h; cases h
      refine ⟨hbig, ?_⟩
      by_cases he : 0 ≤ n.exponent
      · exact .inl ⟨he, by simp [hm]⟩
      · exact .inr ⟨by omega, by simp [hm]⟩
    · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · rw [h, hm]; simp
      · rw [hm] at h
        have hpos : (0 : Int) < (10 : Int) ^ (-n.exponent).toNat := Int.pow_pos (by decide)
        rcases Int.mul_eq_zero.mp h with h | h
        · rw [h]
        · omega
  next hm =>
    split
    next he =>
      split
      next hb =>
        constructor
        · intro h; cases h; exact ⟨hb.2, .inl ⟨he, rfl⟩⟩
        · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
          · rw [h]
          · omega
      next hb =>
        constructor
        · intro h; cases h
        · rintro ⟨hi, ⟨_, h⟩ | ⟨h, _⟩⟩
          · exfalso
            apply hb
            rw [h] at hi
            refine ⟨?_, hi⟩
            by_cases hlt : n.exponent.toNat < maxIntDigits
            · exact hlt
            · exfalso
              have h1 : 10 ^ maxIntDigits ≤ 10 ^ n.exponent.toNat := Nat.pow_le_pow_right (by decide) (by omega)
              have h2 : 1 ≤ n.mantissa.natAbs := Int.natAbs_pos.mpr hm
              rw [Int.natAbs_mul, Int.natAbs_pow] at hi
              have h3 : 10 ^ n.exponent.toNat ≤ n.mantissa.natAbs * 10 ^ n.exponent.toNat :=
                Nat.le_mul_of_pos_left _ h2
              have h4 : (10 : Int).natAbs = 10 := rfl
              rw [h4] at hi
              omega
          · omega
    next he =>
      generalize (-n.exponent).toNat = k
      have hpos : (0 : Int) < (10 : Int) ^ k := Int.pow_pos (by decide)
      have hdiv : ∀ i : Int, i * (10 : Int) ^ k = n.mantissa →
          n.mantissa % (10 : Int) ^ k = 0 ∧ n.mantissa / (10 : Int) ^ k = i := by
        intro i hi
        rw [← hi]
        exact ⟨Int.mul_emod_left _ _, Int.mul_ediv_cancel _ (Int.ne_of_gt hpos)⟩
      have hbound : ∀ i : Int, i * (10 : Int) ^ k = n.mantissa → ¬ (Nat.log2 n.mantissa.natAbs + 1 < k) := by
        intro i hi hlt
        have hi0 : i ≠ 0 := by rintro rfl; simp at hi; exact hm hi.symm
        have h1 : n.mantissa.natAbs = i.natAbs * 10 ^ k := by
          rw [← hi, Int.natAbs_mul, Int.natAbs_pow]; rfl
        have h2 : 10 ^ k ≤ n.mantissa.natAbs := by
          rw [h1]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hi0)
        have h3 : 2 ^ k ≤ 10 ^ k := Nat.pow_le_pow_left (by decide) k
        have h4 : n.mantissa.natAbs < 2 ^ (Nat.log2 n.mantissa.natAbs + 1) := Nat.lt_log2_self
        have h5 : 2 ^ (Nat.log2 n.mantissa.natAbs + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      split
      next hlt =>
        constructor
        · intro h; cases h
        · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
          · exact absurd h he
          · exact absurd hlt (hbound i h)
      next hlt =>
        split
        next hmod =>
          constructor
          · intro h; cases h
            exact ⟨hmod.2, .inr ⟨by omega, Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod.1)⟩⟩
          · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact absurd h he
            · rw [(hdiv i h).2]
        next hmod =>
          constructor
          · intro h; cases h
          · rintro ⟨hi, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact absurd h he
            · exact absurd ⟨(hdiv i h).1, by rw [(hdiv i h).2]; exact hi⟩ hmod

/-- In a list of members with no repeated key, a member is in the list exactly when the lookup of its key finds it. -/
theorem mem_iff_find (k : String) (v : Json) : ∀ (l : List (String × Json)), (l.map (·.1)).Nodup →
    ((k, v) ∈ l ↔ l.find? (fun p => p.1 == k) = some (k, v)) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    obtain ⟨a1, a2⟩ := a
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hk : a1 = k
    · subst hk
      rw [List.find?_cons_of_pos (by simp)]
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with hm | hm
        · rw [hm]
        · exact absurd (List.mem_map.mpr ⟨(a1, v), hm, rfl⟩) h.1
      · intro he; cases he; exact List.mem_cons_self
    · rw [List.find?_cons_of_neg (by simpa using hk), ← ih h.2]
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm; exact absurd rfl hk
        · exact hm
      · intro hm; exact List.mem_cons_of_mem _ hm

/-- The object `mkObj` builds of fields whose keys are pairwise different holds each field's own value under its
    key. -/
theorem mkObj_field (fields : List (String × Json)) (k : String) (v : Json)
    (distinct : fields.Pairwise fun a b => a.1 ≠ b.1) (mem : (k, v) ∈ fields) : (mkObj fields).get? k = some v := by
  rw [mkObj_get]
  have hnd : ((fields.reverse).map (·.1)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_reverse]
    exact distinct.imp fun h => fun he => h he.symm
  rw [(mem_iff_find k v fields.reverse hnd).mp (List.mem_reverse.mpr mem)]
  rfl

/-! ## The order of an object's members -/

private theorem sortKeysElems_eq : ∀ xs : List Json, sortKeysElems xs = xs.map sortKeys := by
  intro xs
  induction xs with
  | nil => rw [sortKeysElems]; rfl
  | cons x xs ih => rw [sortKeysElems, ih]; rfl

private theorem sortKeysMembers_eq : ∀ kvs : List (String × Json),
    sortKeysMembers kvs = kvs.map fun kv => (kv.1, sortKeys kv.2) := by
  intro kvs
  induction kvs with
  | nil => rw [sortKeysMembers]; rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; rw [sortKeysMembers, ih]; rfl

/-- `sortKeys` of an array is the array of its elements' `sortKeys`. -/
theorem sortKeys_arr (xs : Array Json) : sortKeys (.arr xs) = .arr (xs.toList.map sortKeys).toArray := by
  obtain ⟨xs⟩ := xs
  rw [sortKeys, sortKeysElems_eq]

/-- `sortKeys` of an object is the object `fieldsOf` builds of its members with their values' `sortKeys`. -/
theorem sortKeys_obj (kvs : List (String × Json)) :
    sortKeys (.obj kvs) = .obj (fieldsOf (kvs.map fun kv => (kv.1, sortKeys kv.2))) := by
  rw [sortKeys, sortKeysMembers_eq]

private theorem insertField_append (k : String) (v : Json) : ∀ l : List (String × Json),
    (∀ p ∈ l, compare p.1 k = .lt) → insertField k v l = l ++ [(k, v)] := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have ha : compare k a.1 = .gt := Std.OrientedCmp.gt_iff_lt.mpr (h a List.mem_cons_self)
    rw [insertField]
    simp only [ha]
    rw [ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    rfl

/-- Members already in strictly ascending order of keys are what `fieldsOf` builds of them. -/
theorem fieldsOf_of_sorted (l : List (String × Json)) (h : l.Pairwise fun a b => compare a.1 b.1 = .lt) :
    fieldsOf l = l := by
  suffices key : ∀ (l acc : List (String × Json)), (acc ++ l).Pairwise (fun a b => compare a.1 b.1 = .lt) →
      l.foldl (fun acc p => insertField p.1 p.2 acc) acc = acc ++ l by
    simpa [fieldsOf] using key l [] (by simpa using h)
  intro l
  induction l with
  | nil => intro acc _; simp
  | cons a l ih =>
    intro acc h
    have hacc : ∀ p ∈ acc, compare p.1 a.1 = .lt := by
      intro p hp
      exact (List.pairwise_append.mp h).2.2 p hp a List.mem_cons_self
    rw [List.foldl_cons, insertField_append _ _ _ hacc, ih _ (by simpa using h)]
    simp

/-- So building twice is building once. -/
theorem fieldsOf_idem (l : List (String × Json)) : fieldsOf (fieldsOf l) = fieldsOf l :=
  fieldsOf_of_sorted _ (fieldsOf_sorted l)

private theorem insertField_map (g : Json → Json) (k : String) (v : Json) : ∀ l : List (String × Json),
    insertField k (g v) (l.map fun kv => (kv.1, g kv.2)) = (insertField k v l).map fun kv => (kv.1, g kv.2) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, insertField, insertField]
    cases hc : compare k a.1 with
    | lt => rfl
    | eq => rfl
    | gt => simp only [List.map_cons, ih]

/-- `fieldsOf` does not look at the values: changing every value by one function commutes with it. -/
theorem fieldsOf_map (g : Json → Json) (l : List (String × Json)) :
    fieldsOf (l.map fun kv => (kv.1, g kv.2)) = (fieldsOf l).map fun kv => (kv.1, g kv.2) := by
  suffices key : ∀ (l acc : List (String × Json)),
      (l.map fun kv => (kv.1, g kv.2)).foldl (fun acc p => insertField p.1 p.2 acc)
          (acc.map fun kv => (kv.1, g kv.2)) =
        (l.foldl (fun acc p => insertField p.1 p.2 acc) acc).map fun kv => (kv.1, g kv.2) by
    simpa [fieldsOf] using key l []
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, insertField_map, ih]

end Json
end Nyxis.Internal
