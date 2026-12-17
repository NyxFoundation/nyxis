import Std.Time
import Nyxis.Authz
import Nyxis.Internal.IOTrace

/-! Implementation of the server-generated values (corresponding to the clock and randomness of Assumption 2; the code that reads them
is connection code, Assumption 1; outside the theorem). Determines the current time and a new random ID per request
and
per scheduled job turn (`Jobs.tick`, `Jobs.tick_result`). For a request, the connection code (`PostgresHttp.dispatch`)
calls it exactly once right after authentication and passes the values to the handler and the authorization layer as
`Runtime.AuthenticatedRequest.generated`. The values are not derived from any field of the request. The pure model and
the theorem hold for arbitrary values and make no claim about uniqueness or clock correctness. -/
namespace Nyxis.Internal.Generated

/-- Formats one byte as two lowercase hex digits. -/
def hex2 (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList [digits.getD (b / 16).toNat '0', digits.getD (b % 16).toNat '0']

/-- Builds a UUID string (RFC 9562 version 4, variant 1) from 16 random bytes. Missing bytes are filled with 0 (`fresh`
    requires 16 bytes). -/
def uuidOf (bytes : ByteArray) : String :=
  let at_ := fun (i : Nat) => bytes.data.getD i 0
  let byte := fun (i : Nat) =>
    if i == 6 then (at_ 6 &&& 0x0f) ||| 0x40
    else if i == 8 then (at_ 8 &&& 0x3f) ||| 0x80
    else at_ i
  let hex := fun (is : List Nat) => String.join (is.map fun i => hex2 (byte i))
  s!"{hex [0, 1, 2, 3]}-{hex [4, 5]}-{hex [6, 7]}-{hex [8, 9]}-{hex [10, 11, 12, 13, 14, 15]}"

/-- The current time (milliseconds; fails if outside Cedar's `datetime` range) and a UUID from 16 bytes of runtime
    randomness. -/
def fresh : IO Authz.Generated := do
  let now ← Std.Time.Timestamp.now
  let some dt := Cedar.Spec.Ext.Datetime.datetime? now.toMillisecondsSinceUnixEpoch.toInt
    | throw (IO.userError "clock out of datetime range")
  let bytes ← IO.getRandomBytes 16
  unless bytes.size == 16 do throw (IO.userError "random source failure")
  return { now := dt, id := uuidOf bytes }

/-- Specification of a lowercase hex digit by code point: `0`–`9` for 0–9 and `a`–`f` for 10–15. The implementation
    (`hex2`) does not call it. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Specification of the i-th byte of a version-4 UUID built from `bytes`, as a number: byte 6 has its high half
    replaced by 4 (the version), byte 8 has its top two bits replaced by `10` (the variant), every other byte is the
    input byte (0 when missing). The implementation (`uuidOf`) does not call it. -/
def uuidByte (bytes : ByteArray) (i : Nat) : Nat :=
  let b := (bytes.data.getD i 0).toNat
  if i = 6 then b % 16 + 64 else if i = 8 then b % 64 + 128 else b

private theorem digit_eq : ∀ n : Fin 16,
    (['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'][n.val]?.getD '0') =
      hexDigit n.val := by decide

private theorem digit_eq' (n : Nat) (h : n < 16) :
    (['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'][n]?.getD '0') = hexDigit n :=
  digit_eq ⟨n, h⟩

set_option maxRecDepth 100000 in
private theorem version_bits : ∀ n : Fin 256, (n.val &&& 15 ||| 64) = n.val % 16 + 64 := by decide
set_option maxRecDepth 100000 in
private theorem variant_bits : ∀ n : Fin 256, (n.val &&& 63 ||| 128) = n.val % 64 + 128 := by decide

/-- `hex2` writes the high half and the low half of the byte as two lowercase hex digits. -/
theorem hex2_toList (b : UInt8) : (hex2 b).toList = [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)] := by
  have h1 : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have h2 : b.toNat % 16 < 16 := by omega
  simp [hex2, digit_eq' _ h1, digit_eq' _ h2]

/-- The two hex digits of the i-th byte of the UUID. -/
def uuidPair (bytes : ByteArray) (i : Nat) : List Char :=
  [hexDigit (uuidByte bytes i / 16), hexDigit (uuidByte bytes i % 16)]

/-- The characters of `uuidOf`: the 16 bytes of `uuidByte` as lowercase hex digit pairs in the groups 4-2-2-2-6,
    separated by `-`. -/
theorem uuidOf_toList (bytes : ByteArray) :
    (uuidOf bytes).toList =
      uuidPair bytes 0 ++ uuidPair bytes 1 ++ uuidPair bytes 2 ++ uuidPair bytes 3 ++ ['-'] ++
      uuidPair bytes 4 ++ uuidPair bytes 5 ++ ['-'] ++ uuidPair bytes 6 ++ uuidPair bytes 7 ++ ['-'] ++
      uuidPair bytes 8 ++ uuidPair bytes 9 ++ ['-'] ++
      uuidPair bytes 10 ++ uuidPair bytes 11 ++ uuidPair bytes 12 ++ uuidPair bytes 13 ++ uuidPair bytes 14 ++
      uuidPair bytes 15 := by
  have h6 := version_bits ⟨(bytes.data.getD 6 0).toNat, (bytes.data.getD 6 0).toNat_lt⟩
  have h8 := variant_bits ⟨(bytes.data.getD 8 0).toNat, (bytes.data.getD 8 0).toNat_lt⟩
  simp only [Array.getD_eq_getD_getElem?] at h6 h8
  simp [uuidOf, hex2_toList, uuidPair, uuidByte, String.toList_append, toString, h6, h8]

/-- `uuidOf` has 36 characters. -/
theorem uuidOf_length (bytes : ByteArray) : (uuidOf bytes).length = 36 := by
  rw [← String.length_toList, uuidOf_toList]
  simp [uuidPair]

private theorem hexDigit_range (n : Nat) (h : n < 16) :
    (48 ≤ (hexDigit n).toNat ∧ (hexDigit n).toNat ≤ 57) ∨
      (97 ≤ (hexDigit n).toNat ∧ (hexDigit n).toNat ≤ 102) := by
  have := (by decide : ∀ m : Fin 16,
    (48 ≤ (hexDigit m.val).toNat ∧ (hexDigit m.val).toNat ≤ 57) ∨
      (97 ≤ (hexDigit m.val).toNat ∧ (hexDigit m.val).toNat ≤ 102))
  exact this ⟨n, h⟩

private theorem uuidByte_lt (bytes : ByteArray) (i : Nat) : uuidByte bytes i < 256 := by
  have := (bytes.data.getD i 0).toNat_lt
  unfold uuidByte
  dsimp only
  split
  · omega
  · split <;> omega

/-- Every character of `uuidOf` is `-` (code point 45), a digit `0`–`9` (48–57) or a letter `a`–`f` (97–102). In
    particular it contains no control character, space, quote or backslash. -/
theorem uuidOf_chars (bytes : ByteArray) : ∀ c ∈ (uuidOf bytes).toList,
    c.toNat = 45 ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) := by
  have pair : ∀ i, ∀ c ∈ uuidPair bytes i,
      c.toNat = 45 ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) := by
    intro i c hc
    have hb := uuidByte_lt bytes i
    simp only [uuidPair, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Or.inr (hexDigit_range _ (by omega))
    · exact Or.inr (hexDigit_range _ (by omega))
  have dash : ∀ c ∈ ['-'],
      c.toNat = 45 ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) := by
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact Or.inl rfl
  intro c hc
  rw [uuidOf_toList] at hc
  simp only [List.mem_append] at hc
  revert hc
  repeat' (first | exact pair _ c | exact dash c | (refine fun h => Or.elim h ?_ ?_))

/-- The 13th hex digit of `uuidOf` (position 14 of the text) is `4`, the version. -/
theorem uuidOf_version (bytes : ByteArray) : (uuidOf bytes).toList[14]? = some '4' := by
  rw [uuidOf_toList]
  have : uuidByte bytes 6 / 16 = 4 := by simp [uuidByte]; omega
  simp [uuidPair, this, hexDigit]

/-- The 17th hex digit of `uuidOf` (position 19 of the text) is one of `8`, `9`, `a`, `b`: the top two bits of that
    byte are `10`, the variant. -/
theorem uuidOf_variant (bytes : ByteArray) :
    ∃ c, (uuidOf bytes).toList[19]? = some c ∧ (c = '8' ∨ c = '9' ∨ c = 'a' ∨ c = 'b') := by
  rw [uuidOf_toList]
  have h : uuidByte bytes 8 / 16 = 8 ∨ uuidByte bytes 8 / 16 = 9 ∨ uuidByte bytes 8 / 16 = 10 ∨
      uuidByte bytes 8 / 16 = 11 := by simp [uuidByte]; omega
  refine ⟨hexDigit (uuidByte bytes 8 / 16), by simp [uuidPair], ?_⟩
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- A successful `fresh` read the clock once and then the random source once, in this order, and nothing else: the
    time is the `datetime` of the clock's milliseconds, the 16 bytes are what the random source returned, and the ID
    is `uuidOf` of those bytes. -/
theorem fresh_success (w w' : Void IO.RealWorld) (g : Authz.Generated) (h : fresh w = .ok g w') :
    ∃ now w1 bytes,
      (Std.Time.Timestamp.now : IO _) w = .ok now w1 ∧
      Cedar.Spec.Ext.Datetime.datetime? now.toMillisecondsSinceUnixEpoch.toInt = some g.now ∧
      IO.getRandomBytes 16 w1 = .ok bytes w' ∧ bytes.size = 16 ∧ g.id = uuidOf bytes := by
  unfold fresh at h
  obtain ⟨now, w1, hnow, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  rcases hd : Cedar.Spec.Ext.Datetime.datetime? now.toMillisecondsSinceUnixEpoch.toInt with _ | dt
  · simp only [hd] at h; cases h
  · simp only [hd] at h
    obtain ⟨bytes, w2, hbytes, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    split at h
    case isFalse => exact (IOTrace.throw_bind h).elim
    case isTrue hc =>
    try dsimp only at h
    change EST.Out.ok _ w2 = EST.Out.ok g w' at h
    cases h
    exact ⟨now, w1, bytes, hnow, hd, hbytes, by simpa using hc, rfl⟩

/-- A `fresh` that ended with an error stopped at one of these places: the read of the clock failed (the error is that
    read's, and nothing else was read); the clock was read but its milliseconds are outside Cedar's `datetime` range
    (the fixed error, with no read of the random source); the read of the random source failed (the error is that
    read's); or the random source returned something other than 16 bytes (the fixed error). In every case nothing was
    read after the place where it stopped. Says nothing about why the clock or the random source failed. -/
theorem fresh_error (w w' : Void IO.RealWorld) (e : IO.Error) (h : fresh w = .error e w') :
    (Std.Time.Timestamp.now : IO _) w = .error e w' ∨
    ∃ now w1, (Std.Time.Timestamp.now : IO _) w = .ok now w1 ∧
      ((Cedar.Spec.Ext.Datetime.datetime? now.toMillisecondsSinceUnixEpoch.toInt = none ∧
          e = IO.userError "clock out of datetime range" ∧ w' = w1) ∨
        ∃ dt, Cedar.Spec.Ext.Datetime.datetime? now.toMillisecondsSinceUnixEpoch.toInt = some dt ∧
          (IO.getRandomBytes 16 w1 = .error e w' ∨
            ∃ bytes, IO.getRandomBytes 16 w1 = .ok bytes w' ∧ bytes.size ≠ 16 ∧
              e = IO.userError "random source failure")) := by
  unfold fresh at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hnow | ⟨now, w1, hnow, h⟩
  · exact .inl hnow
  refine .inr ⟨now, w1, hnow, ?_⟩
  rcases hd : Cedar.Spec.Ext.Datetime.datetime? now.toMillisecondsSinceUnixEpoch.toInt with _ | dt
  · simp only [hd] at h
    cases h
    exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [hd] at h
    refine .inr ⟨dt, rfl, ?_⟩
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hb | ⟨bytes, w2, hb, h⟩
    · exact .inl hb
    · split at h
      case isFalse hc =>
        rcases (IOTrace.bind_error _ _ _ _ _).mp h with ht | ⟨_, _, ht, _⟩
        · cases ht
          exact .inr ⟨bytes, hb, by simpa using hc, rfl⟩
        · cases ht
      case isTrue hc =>
        try dsimp only at h
        change EST.Out.ok _ w2 = EST.Out.error e w' at h
        cases h

/-! ### The converses: when the actual functions return and when they fail -/

/-- `fresh_success` with its converse: the actual `fresh` returns `g` at the state `w'` exactly when the clock was
    read, its milliseconds are the `datetime` `g.now`, the random source then returned 16 bytes at `w'`, and `g.id`
    is `uuidOf` of those bytes. Says nothing about what the clock and the random source return. -/
theorem fresh_ok_iff (w w' : Void IO.RealWorld) (g : Authz.Generated) :
    fresh w = .ok g w' ↔
      ∃ now w1 bytes,
        (Std.Time.Timestamp.now : IO _) w = .ok now w1 ∧
        Cedar.Spec.Ext.Datetime.datetime? now.toMillisecondsSinceUnixEpoch.toInt = some g.now ∧
        IO.getRandomBytes 16 w1 = .ok bytes w' ∧ bytes.size = 16 ∧ g.id = uuidOf bytes := by
  refine ⟨fresh_success w w' g, ?_⟩
  rintro ⟨now, w1, bytes, hnow, hd, hbytes, hsize, hid⟩
  unfold fresh
  rw [IOTrace.bind_of_ok hnow]
  simp only [hd]
  rw [IOTrace.bind_of_ok hbytes]
  have hc : (bytes.size == 16) = true := by rw [hsize]; rfl
  simp only [hc, ↓reduceIte]
  obtain ⟨n, i⟩ := g
  simp only at hid
  subst hid
  rfl

/-- `fresh_error` with its converse: the actual `fresh` ends with the error `e` at the state `w'` exactly in the four
    cases of `fresh_error` (the read of the clock failed; its milliseconds are outside the `datetime` range; the read
    of the random source failed; it returned something other than 16 bytes). -/
theorem fresh_error_iff (w w' : Void IO.RealWorld) (e : IO.Error) :
    fresh w = .error e w' ↔
      (Std.Time.Timestamp.now : IO _) w = .error e w' ∨
      ∃ now w1, (Std.Time.Timestamp.now : IO _) w = .ok now w1 ∧
        ((Cedar.Spec.Ext.Datetime.datetime? now.toMillisecondsSinceUnixEpoch.toInt = none ∧
            e = IO.userError "clock out of datetime range" ∧ w' = w1) ∨
          ∃ dt, Cedar.Spec.Ext.Datetime.datetime? now.toMillisecondsSinceUnixEpoch.toInt = some dt ∧
            (IO.getRandomBytes 16 w1 = .error e w' ∨
              ∃ bytes, IO.getRandomBytes 16 w1 = .ok bytes w' ∧ bytes.size ≠ 16 ∧
                e = IO.userError "random source failure")) := by
  refine ⟨fresh_error w w' e, ?_⟩
  rintro (hnow | ⟨now, w1, hnow, ⟨hd, rfl, rfl⟩ | ⟨dt, hd, hb | ⟨bytes, hb, hsize, rfl⟩⟩⟩)
  · unfold fresh
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hnow)
  · unfold fresh
    rw [IOTrace.bind_of_ok hnow]
    simp only [hd]
    rfl
  · unfold fresh
    rw [IOTrace.bind_of_ok hnow]
    simp only [hd]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hb)
  · unfold fresh
    rw [IOTrace.bind_of_ok hnow]
    simp only [hd]
    rw [IOTrace.bind_of_ok hb]
    have hc : (bytes.size == 16) = false := by simpa using hsize
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rfl

end Nyxis.Internal.Generated
