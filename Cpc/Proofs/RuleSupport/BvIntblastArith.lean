module

public import Cpc.SmtEval
import all Cpc.SmtEval
public import Cpc.SmtModel
import all Cpc.SmtModel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Integer facts for `bv_intblast_step`

Each bit-vector operator is int-blasted into an integer formula. The lemmas
here say that, on values in `[0, 2^w)`, each formula computes the integer
value of the bit-vector operator, as the SMT semantics of Logos defines it.
-/

public section

open SmtEval
open Smtm

set_option linter.unusedVariables false

namespace BvIntblastArith

/-! ## Powers of two -/

theorem pow2_nat (w : Nat) : native_int_pow2 (w : Int) = (2 ^ w : Int) := by
  have h : ¬ (w : Int) < 0 := by omega
  simp [native_int_pow2, native_zexp_total, h]

theorem pow2_neg {i : Int} (h : i < 0) : native_int_pow2 i = 0 := by
  simp [native_int_pow2, native_zexp_total, h]

theorem pow2_pos (w : Nat) : (0 : Int) < 2 ^ w := by
  exact_mod_cast Nat.two_pow_pos w

/-! ## The sum for `bvand`

`$bv_intblast_and_sum` adds `2^i` for each bit `i` that is set in both
arguments. -/

/-- The summand for bit `i`. -/
def andTerm (x y : Int) (i : Nat) : Int :=
  2 ^ i * (if (x / 2 ^ i) % 2 = 1 ∧ (y / 2 ^ i) % 2 = 1 then 1 else 0)

/-- The sum over the bits `0, …, w-1`, added to `ac` from bit `0` up. -/
def andSum (x y : Int) (w : Nat) (ac : Int) : Int :=
  (List.range w).foldl (fun a i => a + andTerm x y i) ac

theorem andSum_succ (x y : Int) (w : Nat) (ac : Int) :
    andSum x y (w + 1) ac = andSum x y w ac + andTerm x y w := by
  simp [andSum, List.range_succ, List.foldl_append]

theorem andSum_add (x y : Int) (w : Nat) (ac : Int) :
    andSum x y w ac = ac + andSum x y w 0 := by
  induction w with
  | zero => simp [andSum]
  | succ w ih => rw [andSum_succ, andSum_succ, ih]; ring

theorem nat_div_mod_two (n : Nat) (i : Nat) :
    n / 2 ^ i % 2 = if n.testBit i then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

theorem andTerm_nat (x y : Nat) (i : Nat) :
    andTerm x y i = ((2 ^ i * ((x &&& y) / 2 ^ i % 2) : Nat) : Int) := by
  have hx : ((x : Int) / 2 ^ i) % 2 = ((x / 2 ^ i % 2 : Nat) : Int) := by
    push_cast; rfl
  have hy : ((y : Int) / 2 ^ i) % 2 = ((y / 2 ^ i % 2 : Nat) : Int) := by
    push_cast; rfl
  simp only [andTerm, hx, hy, nat_div_mod_two, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> simp

/-- The sum is the bitwise and of the two values, modulo `2^w`. -/
theorem andSum_eq (x y : Nat) (w : Nat) :
    andSum x y w 0 = (((x &&& y) % 2 ^ w : Nat) : Int) := by
  induction w with
  | zero => simp [andSum, Nat.mod_one]
  | succ w ih =>
      rw [andSum_succ, ih, andTerm_nat, Nat.mod_pow_succ]
      push_cast; ring

/-! ## Values as sums of bits -/

/-- Bit `i` of `x`. -/
abbrev dig (x i : Nat) : Nat := x / 2 ^ i % 2

theorem dig_le (x i : Nat) : dig x i ≤ 1 := by
  have := Nat.mod_lt (x / 2 ^ i) (show 2 > 0 by omega); unfold dig; omega

theorem mod_eq_sum (x : Nat) (w : Nat) :
    x % 2 ^ w = ∑ i ∈ Finset.range w, 2 ^ i * dig x i := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ]

theorem dig_or_add_and (x y i : Nat) :
    dig x i + dig y i = dig (x ||| y) i + dig (x &&& y) i := by
  simp only [dig, nat_div_mod_two, Nat.testBit_or, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> simp

theorem dig_xor_add_and (x y i : Nat) :
    dig (x ^^^ y) i + dig (x &&& y) i = dig (x ||| y) i := by
  simp only [dig, nat_div_mod_two, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> simp

theorem mod_add_mod (x y w : Nat) :
    x % 2 ^ w + y % 2 ^ w = (x ||| y) % 2 ^ w + (x &&& y) % 2 ^ w := by
  rw [mod_eq_sum x, mod_eq_sum y, mod_eq_sum (x ||| y), mod_eq_sum (x &&& y),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Nat.mul_add, ← Nat.mul_add, dig_or_add_and]

theorem xor_mod_add (x y w : Nat) :
    (x ^^^ y) % 2 ^ w + (x &&& y) % 2 ^ w = (x ||| y) % 2 ^ w := by
  rw [mod_eq_sum (x ^^^ y), mod_eq_sum (x &&& y), mod_eq_sum (x ||| y),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Nat.mul_add, dig_xor_add_and]

/-- For `x, y < 2^w`, `x + y = (x ||| y) + (x &&& y)`. -/
theorem add_eq_or_add_and {x y w : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    x + y = (x ||| y) + (x &&& y) := by
  have h := mod_add_mod x y w
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow hx hy),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)] at h

/-- For `x, y < 2^w`, `x ^^^ y = (x ||| y) - (x &&& y)`. -/
theorem xor_add_and {x y w : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (x ^^^ y) + (x &&& y) = x ||| y := by
  have h := xor_mod_add x y w
  rwa [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy),
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow hx hy),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)] at h

/-! ## The bitwise operators -/

/-- `x` is the value of a bit-vector of width `w`. -/
def Canon (w : Nat) (x : Int) : Prop := 0 ≤ x ∧ x < 2 ^ w

theorem canon_toNat {w : Nat} {x : Int} (h : Canon w x) : x.toNat < 2 ^ w := by
  have h2 : (x.toNat : Int) < ((2 ^ w : Nat) : Int) := by
    rw [Int.toNat_of_nonneg h.1]; push_cast; exact h.2
  exact_mod_cast h2

theorem canon_cast {w : Nat} {x : Int} (h : Canon w x) : ((x.toNat : Nat) : Int) = x :=
  Int.toNat_of_nonneg h.1

theorem bitvec_toInt_emod_pow (w : Nat) (x : BitVec w) :
    x.toInt % (2 ^ w : Int) = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp [h]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast x.isLt)
  · simp [h]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast x.isLt)

theorem ofInt_toNat {w : Nat} {x : Int} (h : Canon w x) :
    (BitVec.ofInt w x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt]
  congr 1
  exact Int.emod_eq_of_lt h.1 (by exact_mod_cast h.2)

/-- `andSum` computes the semantics of `bvand`. -/
theorem sem_and {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    native_mod_total (native_binary_and w x y) (native_int_pow2 w) = andSum x y w 0 := by
  have hs : andSum x y w 0 = ((x.toNat &&& y.toNat : Nat) : Int) := by
    have := andSum_eq x.toNat y.toNat w
    rw [canon_cast hx, canon_cast hy] at this
    rw [this, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (canon_toNat hx))]
  rw [hs]
  cases w with
  | zero =>
      have h0 : x.toNat = 0 := by have := canon_toNat hx; simp at this; omega
      simp [native_binary_and, native_mod_total, native_ite, native_zeq, h0]
  | succ w =>
      simp only [native_binary_and, native_piand, native_mod_total, native_ite, native_zeq,
        pow2_nat]
      have hne : ((w + 1 : Nat) : Int) ≠ 0 := by omega
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]
      rw [bitvec_toInt_emod_pow, BitVec.toNat_and, ofInt_toNat hx, ofInt_toNat hy]

/-- The `bvor` formula: `((x + y) mod 2^w - and) mod 2^w`. -/
def orF (x y : Int) (w : Nat) : Int := ((x + y) % 2 ^ w - andSum x y w 0) % 2 ^ w

theorem orF_eq {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    orF x y w = ((x.toNat ||| y.toNat : Nat) : Int) := by
  have hs : andSum x y w 0 = ((x.toNat &&& y.toNat : Nat) : Int) := by
    have := andSum_eq x.toNat y.toNat w
    rw [canon_cast hx, canon_cast hy] at this
    rw [this, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (canon_toNat hx))]
  have hadd := add_eq_or_add_and (canon_toNat hx) (canon_toNat hy)
  have hor := Nat.or_lt_two_pow (canon_toNat hx) (canon_toNat hy)
  have hxy : x + y = ((x.toNat ||| y.toNat : Nat) : Int) + ((x.toNat &&& y.toNat : Nat) : Int) := by
    rw [← canon_cast hx, ← canon_cast hy]; exact_mod_cast hadd
  unfold orF
  rw [hs, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod, hxy,
    add_sub_cancel_right]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hor)

/-- `orF` computes the semantics of `bvor`. -/
theorem sem_or {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    native_mod_total (native_binary_or w x y) (native_int_pow2 w) = orF x y w := by
  rw [orF_eq hx hy]
  cases w with
  | zero =>
      have h0 : x.toNat = 0 := by have := canon_toNat hx; simp at this; omega
      have h1 : y.toNat = 0 := by have := canon_toNat hy; simp at this; omega
      simp [native_binary_or, native_mod_total, native_ite, native_zeq, h0, h1]
  | succ w =>
      simp only [native_binary_or, impl_native_pior, native_mod_total, native_ite, native_zeq,
        pow2_nat]
      have hne : ((w + 1 : Nat) : Int) ≠ 0 := by omega
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]
      rw [bitvec_toInt_emod_pow, BitVec.toNat_or, ofInt_toNat hx, ofInt_toNat hy]

/-- The `bvxor` formula: `(or - and) mod 2^w`. -/
def xorF (x y : Int) (w : Nat) : Int := (orF x y w - andSum x y w 0) % 2 ^ w

/-- `xorF` computes the semantics of `bvxor`. -/
theorem sem_xor {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    native_mod_total (native_binary_xor w x y) (native_int_pow2 w) = xorF x y w := by
  have hs : andSum x y w 0 = ((x.toNat &&& y.toNat : Nat) : Int) := by
    have := andSum_eq x.toNat y.toNat w
    rw [canon_cast hx, canon_cast hy] at this
    rw [this, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (canon_toNat hx))]
  have hxa := xor_add_and (canon_toNat hx) (canon_toNat hy)
  have hxl := Nat.xor_lt_two_pow (canon_toNat hx) (canon_toNat hy)
  have hval : xorF x y w = ((x.toNat ^^^ y.toNat : Nat) : Int) := by
    unfold xorF
    rw [orF_eq hx hy, hs, ← hxa]
    push_cast
    rw [add_sub_cancel_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hxl)
  rw [hval]
  cases w with
  | zero =>
      have h0 : x.toNat = 0 := by have := canon_toNat hx; simp at this; omega
      have h1 : y.toNat = 0 := by have := canon_toNat hy; simp at this; omega
      simp [native_binary_xor, native_mod_total, native_ite, native_zeq, h0, h1]
  | succ w =>
      simp only [native_binary_xor, impl_native_pixor, native_mod_total, native_ite, native_zeq,
        pow2_nat]
      have hne : ((w + 1 : Nat) : Int) ≠ 0 := by omega
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]
      rw [bitvec_toInt_emod_pow, BitVec.toNat_xor, ofInt_toNat hx, ofInt_toNat hy]

/-! ## Shifts

`$bv_intblast_shift_rec` builds `(ite (= y i) (f i) ac)` for `i = 0, …, w-1`. -/

/-- The shifted value for a shift amount `i` below the width. -/
def shiftF (isLeft : Bool) (x : Int) (w i : Nat) : Int :=
  if isLeft then (x * (2 ^ i * 1)) % 2 ^ w else x / 2 ^ i

/-- The `ite` chain over the shift amounts `0, …, n-1`, starting from `ac`. -/
def shiftSum (isLeft : Bool) (x y : Int) (w n : Nat) (ac : Int) : Int :=
  (List.range n).foldl (fun a (i : Nat) => if y = (i : Int) then shiftF isLeft x w i else a) ac

theorem shiftSum_eq (isLeft : Bool) (x y : Int) (w n : Nat) (ac : Int) :
    shiftSum isLeft x y w n ac =
      if 0 ≤ y ∧ y < n then shiftF isLeft x w y.toNat else ac := by
  induction n with
  | zero => simp [shiftSum] <;> omega
  | succ n ih =>
      unfold shiftSum at ih ⊢
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases hy : y = n
      · subst hy; simp
      · simp only [hy, ↓reduceIte]
        by_cases h : 0 ≤ y ∧ y < n
        · have h' : 0 ≤ y ∧ y < (n + 1 : Nat) := by omega
          simp only [h, h', and_self, ↓reduceIte]
        · have h' : ¬ (0 ≤ y ∧ y < (n + 1 : Nat)) := by omega
          simp only [h, h', ↓reduceIte]

/-- The formula for `bvshl` computes its semantics. -/
theorem sem_shl {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    native_mod_total (native_zmult x (native_int_pow2 y)) (native_int_pow2 w) =
      shiftSum true x y w w 0 := by
  rw [shiftSum_eq, pow2_nat]
  obtain ⟨n, rfl⟩ : ∃ n : Nat, y = n := ⟨y.toNat, (Int.toNat_of_nonneg hy.1).symm⟩
  simp only [native_mod_total, native_zmult, pow2_nat, Int.toNat_natCast, shiftF,
    Int.natCast_nonneg, true_and, ↓reduceIte, mul_one]
  by_cases h : (n : Int) < w
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hle : w ≤ n := by omega
    have hd : (2 : Int) ^ w ∣ x * 2 ^ n :=
      Dvd.dvd.mul_left (pow_dvd_pow 2 hle) x
    exact Int.emod_eq_zero_of_dvd hd

/-- The formula for `bvlshr` computes its semantics. -/
theorem sem_lshr {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    native_mod_total (native_div_total x (native_int_pow2 y)) (native_int_pow2 w) =
      shiftSum false x y w w 0 := by
  rw [shiftSum_eq, pow2_nat]
  obtain ⟨n, rfl⟩ : ∃ n : Nat, y = n := ⟨y.toNat, (Int.toNat_of_nonneg hy.1).symm⟩
  simp only [native_mod_total, native_div_total, pow2_nat, Int.toNat_natCast, shiftF,
    Int.natCast_nonneg, true_and, Bool.false_eq_true, ↓reduceIte]
  have hq0 : 0 ≤ x / 2 ^ n := Int.ediv_nonneg hx.1 (le_of_lt (pow2_pos n))
  have hqle : x / 2 ^ n ≤ x := Int.ediv_le_self _ hx.1
  by_cases h : (n : Int) < w
  · simp only [h, ↓reduceIte]
    exact Int.emod_eq_of_lt hq0 (lt_of_le_of_lt hqle hx.2)
  · simp only [h, ↓reduceIte]
    have hle : w ≤ n := by omega
    have hlt : x < 2 ^ n := lt_of_lt_of_le hx.2 (pow_le_pow_right₀ (by norm_num) hle)
    rw [Int.ediv_eq_zero_of_lt hx.1 hlt]
    simp

/-! ## Signed values -/

theorem pow_succ_half (w : Nat) : (2 : Int) ^ (w + 1) = 2 * 2 ^ w := by ring

theorem emod_of_ge {P x : Int} (hP : 0 < P) (h1 : P ≤ x) (h2 : x < 2 * P) :
    x % P = x - P := by
  have h : x % P = (x - P) % P := by
    rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl P)]
  rw [h, Int.emod_eq_of_lt (by omega) (by omega)]

theorem ediv_of_ge {P x : Int} (hP : 0 < P) (h1 : P ≤ x) (h2 : x < 2 * P) :
    x / P = 1 := by
  have h : x = (x - P) + 1 * P := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  rfl

theorem emod_of_neg {M a : Int} (hM : 0 < M) (h1 : -M ≤ a) (h2 : a < 0) :
    a % M = a + M := by
  have h : a % M = (a + M * 1) % M := (Int.add_mul_emod_self_left a M 1).symm
  rw [h, mul_one, Int.emod_eq_of_lt (by omega) (by omega)]

/-- The signed value, as the program computes it (`$bv_intblast_uts`). -/
def utsF (x : Int) (w : Nat) : Int :=
  x - (if x < native_int_pow2 ((w : Int) - 1) then 0 else 2 ^ w)

theorem pow2_pred (w : Nat) : native_int_pow2 (((w + 1 : Nat) : Int) - 1) = 2 ^ w := by
  rw [show ((w + 1 : Nat) : Int) - 1 = (w : Int) by omega, pow2_nat]

/-- For a positive width, the program's signed value is the semantics' one. -/
theorem utsF_eq {w : Nat} {x : Int} (hx : Canon (w + 1) x) :
    utsF x (w + 1) = native_binary_uts ((w + 1 : Nat) : Int) x := by
  have hp' : native_int_pow2 (((w + 1 : Nat) : Int) + -1) = 2 ^ w := by
    rw [show ((w + 1 : Nat) : Int) + -1 = (w : Int) by omega, pow2_nat]
  simp only [utsF, native_binary_uts, pow2_pred]
  simp only [native_zplus, native_zmult, native_zneg, native_mod_total, hp']
  have h2 := pow2_pos w
  have hx2 : x < 2 * 2 ^ w := by have := hx.2; rwa [pow_succ_half] at this
  by_cases h : x < 2 ^ w
  · simp only [h, ↓reduceIte, Int.emod_eq_of_lt hx.1 h]; ring
  · simp only [h, ↓reduceIte, emod_of_ge h2 (by omega) hx2, pow_succ_half]; ring

/-- At width 0 the only value is 0. The program's signed value is then `-1`,
and the semantics' is 0. -/
theorem utsF_zero : utsF 0 0 = -1 := by
  have h : native_int_pow2 (((0 : Nat) : Int) - 1) = 0 := pow2_neg (by omega)
  simp only [utsF, h]; norm_num

theorem uts_zero : native_binary_uts 0 0 = 0 := by
  simp [native_binary_uts, native_zplus, native_zmult, native_zneg, native_mod_total]

/-- The sign bit of a value of positive width. -/
theorem sign_bit {w : Nat} {x : Int} (hx : Canon (w + 1) x) :
    (x / 2 ^ w) % 2 = if x < 2 ^ w then 0 else 1 := by
  have h2 := pow2_pos w
  have hx2 : x < 2 * 2 ^ w := by have := hx.2; rwa [pow_succ_half] at this
  by_cases h : x < 2 ^ w
  · simp only [h, ↓reduceIte, Int.ediv_eq_zero_of_lt hx.1 h]; rfl
  · simp only [h, ↓reduceIte, ediv_of_ge h2 (by omega) hx2]; rfl

/-- `sign_extend` by `k` of a value of positive width `w + 1`. -/
theorem sem_sign_extend {w k : Nat} {x : Int} (hx : Canon (w + 1) x) :
    native_mod_total (native_binary_uts ((w + 1 : Nat) : Int) x)
        (native_int_pow2 ((k + (w + 1) : Nat) : Int)) =
      if x < 2 ^ w then x else (2 ^ k - 1) * 2 ^ (w + 1) + x := by
  rw [← utsF_eq hx, pow2_nat]
  have h2 := pow2_pos w
  have hk := pow2_pos k
  have hx2 : x < 2 * 2 ^ w := by have := hx.2; rwa [pow_succ_half] at this
  simp only [utsF, pow2_pred, native_mod_total]
  have e1 : (2 : Int) ^ (k + (w + 1)) = 2 ^ k * (2 * 2 ^ w) := by ring
  have e2 : (2 : Int) ^ (w + 1) = 2 * 2 ^ w := by ring
  rw [e1, e2]
  have hk1 : (1 : Int) ≤ 2 ^ k := by omega
  have hKP : 2 * 2 ^ w ≤ (2 : Int) ^ k * (2 * 2 ^ w) := by nlinarith
  by_cases h : x < 2 ^ w
  · simp only [h, ↓reduceIte, sub_zero]
    exact Int.emod_eq_of_lt hx.1 (by omega)
  · simp only [h, ↓reduceIte]
    rw [emod_of_neg (by positivity) (by omega) (by omega)]
    ring

/-! ## `bvnot`, `bvneg` and `bvashr` -/

theorem canon_not {w : Nat} {x : Int} (hx : Canon w x) : Canon w (2 ^ w - 1 - x) := by
  have h1 := hx.1
  have h2 := hx.2
  exact ⟨by omega, by omega⟩

/-- The formula for `bvnot` computes its semantics. -/
theorem sem_not {w : Nat} {x : Int} (hx : Canon w x) :
    native_mod_total (native_binary_not w x) (native_int_pow2 w) = 2 ^ w - 1 - x := by
  have hc := canon_not hx
  simp only [native_mod_total, native_binary_not, native_zplus, native_zneg, pow2_nat]
  rw [show (2 : Int) ^ w + -(x + 1) = 2 ^ w - 1 - x by ring]
  exact Int.emod_eq_of_lt hc.1 hc.2

/-- The formula for `bvneg` computes its semantics. -/
theorem sem_neg (w : Nat) (x : Int) :
    native_mod_total (native_zneg x) (native_int_pow2 w) = (2 ^ w - 1 - x + 1) % 2 ^ w := by
  simp only [native_mod_total, native_zneg, pow2_nat]
  rw [show (2 : Int) ^ w - 1 - x + 1 = -x + 2 ^ w * 1 by ring, Int.add_mul_emod_self_left]

/-- The formula for `bvashr`. -/
def ashrF (x y : Int) (w : Nat) : Int :=
  if x < native_int_pow2 ((w : Int) - 1) then shiftSum false x y w w 0
  else 2 ^ w - 1 - shiftSum false (2 ^ w - 1 - x) y w w 0

/-! ## Signed comparisons and overflow -/

theorem utsF_succ (w : Nat) (x : Int) :
    utsF x (w + 1) = x - (if x < 2 ^ w then 0 else 2 * 2 ^ w) := by
  simp only [utsF, pow2_pred, pow_succ_half]

theorem utsF_range {w : Nat} {x : Int} (hx : Canon (w + 1) x) :
    -2 ^ w ≤ utsF x (w + 1) ∧ utsF x (w + 1) < 2 ^ w := by
  have h1 := hx.1
  have h2 := hx.2
  rw [pow_succ_half] at h2
  rw [utsF_succ]
  split <;> constructor <;> omega

/-- The program's signed comparison agrees with the one on sign bits. -/
theorem utsF_lt {w : Nat} {x y : Int} (hx : Canon (w + 1) x) (hy : Canon (w + 1) y) :
    utsF x (w + 1) < utsF y (w + 1) ↔
      (y < 2 ^ w ∧ ¬ x < 2 ^ w) ∨ ((y < 2 ^ w ↔ x < 2 ^ w) ∧ x < y) := by
  have hx1 := hx.1
  have hx2 := hx.2
  have hy1 := hy.1
  have hy2 := hy.2
  rw [pow_succ_half] at hx2 hy2
  rw [utsF_succ, utsF_succ]
  by_cases h1 : x < 2 ^ w <;> by_cases h2 : y < 2 ^ w <;>
    simp only [h1, h2, ↓reduceIte, true_and, false_and, and_true, and_false, not_true_eq_false,
      not_false_eq_true, iff_self, iff_true, iff_false, false_or, or_false] <;>
    omega

/-- The signed value of the least element. -/
theorem utsF_min (w : Nat) : utsF (2 ^ w) (w + 1) = -2 ^ w := by
  rw [utsF_succ]; simp only [lt_self_iff_false, ↓reduceIte]; ring

/-- Negation negates the signed value, except for the least element. -/
theorem utsF_neg {w : Nat} {y : Int} (hy : Canon (w + 1) y) (hne : y ≠ 2 ^ w) :
    utsF ((-y) % 2 ^ (w + 1)) (w + 1) = -utsF y (w + 1) := by
  have h1 := hy.1
  have h2 := hy.2
  have hp := pow2_pos w
  rw [pow_succ_half] at h2 ⊢
  rw [utsF_succ, utsF_succ]
  by_cases h0 : y = 0
  · subst h0; simp [hp]
  · rw [emod_of_neg (by omega) (by omega) (by omega)]
    by_cases h : y < 2 ^ w
    · have h' : ¬ (-y + 2 * 2 ^ w < (2 : Int) ^ w) := by omega
      simp only [h, h', ↓reduceIte]; ring
    · have h' : -y + 2 * 2 ^ w < (2 : Int) ^ w := by omega
      simp only [h, h', ↓reduceIte]; ring

/-- The overflow check `$bv_intblast_signed_overflow` on a value `s`. -/
def ovfF (s : Int) (w : Nat) : Prop := 2 ^ w ≤ s ∨ s < -2 ^ w

/-- Subtracting the least element overflows iff the other value is not negative. -/
theorem ovfF_sub_min {w : Nat} {x : Int} (hx : Canon (w + 1) x) :
    ovfF (utsF x (w + 1) - utsF (2 ^ w) (w + 1)) w ↔ x < 2 ^ w := by
  have h1 := hx.1
  have h2 := hx.2
  rw [pow_succ_half] at h2
  rw [utsF_min, utsF_succ]
  unfold ovfF
  by_cases h : x < 2 ^ w <;> simp only [h, ↓reduceIte, iff_true, iff_false] <;> omega

/-- Otherwise, subtracting is adding the negation. -/
theorem ovfF_sub {w : Nat} {x y : Int} (hy : Canon (w + 1) y) (hne : y ≠ 2 ^ w) :
    ovfF (utsF x (w + 1) - utsF y (w + 1)) w ↔
      ovfF (utsF x (w + 1) + utsF ((-y) % 2 ^ (w + 1)) (w + 1)) w := by
  rw [utsF_neg hy hne, Int.sub_eq_add_neg]

/-! ## The bitwise operators as operations on naturals -/

theorem andSum_nat {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    andSum x y w 0 = ((x.toNat &&& y.toNat : Nat) : Int) := by
  have := andSum_eq x.toNat y.toNat w
  rw [canon_cast hx, canon_cast hy] at this
  rw [this, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (canon_toNat hx))]

theorem xorF_nat {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    xorF x y w = ((x.toNat ^^^ y.toNat : Nat) : Int) := by
  have hxa := xor_add_and (canon_toNat hx) (canon_toNat hy)
  have hxl := Nat.xor_lt_two_pow (canon_toNat hx) (canon_toNat hy)
  unfold xorF
  rw [orF_eq hx hy, andSum_nat hx hy, ← hxa]
  push_cast
  rw [add_sub_cancel_right]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hxl)

theorem canon_nat {w n : Nat} (h : n < 2 ^ w) : Canon w (n : Int) :=
  ⟨Int.natCast_nonneg _, by exact_mod_cast h⟩

theorem canon_and {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    Canon w (andSum x y w 0) := by
  rw [andSum_nat hx hy]
  exact canon_nat (Nat.lt_of_le_of_lt Nat.and_le_left (canon_toNat hx))

theorem canon_or {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    Canon w (orF x y w) := by
  rw [orF_eq hx hy]
  exact canon_nat (Nat.or_lt_two_pow (canon_toNat hx) (canon_toNat hy))

theorem canon_xor {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    Canon w (xorF x y w) := by
  rw [xorF_nat hx hy]
  exact canon_nat (Nat.xor_lt_two_pow (canon_toNat hx) (canon_toNat hy))

theorem andSum_assoc {w : Nat} {x y z : Int} (hx : Canon w x) (hy : Canon w y) (hz : Canon w z) :
    andSum (andSum x y w 0) z w 0 = andSum x (andSum y z w 0) w 0 := by
  rw [andSum_nat (canon_and hx hy) hz, andSum_nat hx (canon_and hy hz), andSum_nat hx hy,
    andSum_nat hy hz]
  simp only [Int.toNat_natCast, Nat.and_assoc]

theorem orF_assoc {w : Nat} {x y z : Int} (hx : Canon w x) (hy : Canon w y) (hz : Canon w z) :
    orF (orF x y w) z w = orF x (orF y z w) w := by
  rw [orF_eq (canon_or hx hy) hz, orF_eq hx (canon_or hy hz), orF_eq hx hy, orF_eq hy hz]
  simp only [Int.toNat_natCast, Nat.or_assoc]

theorem xorF_assoc {w : Nat} {x y z : Int} (hx : Canon w x) (hy : Canon w y) (hz : Canon w z) :
    xorF (xorF x y w) z w = xorF x (xorF y z w) w := by
  rw [xorF_nat (canon_xor hx hy) hz, xorF_nat hx (canon_xor hy hz), xorF_nat hx hy,
    xorF_nat hy hz]
  simp only [Int.toNat_natCast, Nat.xor_assoc]

theorem canon_zero (w : Nat) : Canon w 0 := ⟨le_refl _, pow2_pos w⟩

theorem canon_ones (w : Nat) : Canon w (2 ^ w - 1) := by
  have := pow2_pos w
  exact ⟨by omega, by omega⟩

theorem andSum_ones {w : Nat} {x : Int} (hx : Canon w x) : andSum x (2 ^ w - 1) w 0 = x := by
  have h : ((2 : Int) ^ w - 1).toNat = 2 ^ w - 1 := by
    have h1 : ((2 : Int) ^ w - 1) = ((2 ^ w - 1 : Nat) : Int) := by
      have := Nat.two_pow_pos w
      push_cast [Nat.cast_sub this]; ring
    rw [h1, Int.toNat_natCast]
  rw [andSum_nat hx (canon_ones w), h, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (canon_toNat hx), canon_cast hx]

theorem orF_zero {w : Nat} {x : Int} (hx : Canon w x) : orF x 0 w = x := by
  rw [orF_eq hx (canon_zero w)]; simp [canon_cast hx]

theorem xorF_zero {w : Nat} {x : Int} (hx : Canon w x) : xorF x 0 w = x := by
  rw [xorF_nat hx (canon_zero w)]; simp [canon_cast hx]

/-- The value of a concatenation. -/
theorem canon_concat {m n : Nat} {x y : Int} (hx : Canon m x) (hy : Canon n y) :
    Canon (m + n) (x * 2 ^ n + y) := by
  have hp := pow2_pos n
  have h1 := hx.1
  have h2 := hx.2
  have h3 := hy.1
  have h4 := hy.2
  refine ⟨by positivity, ?_⟩
  rw [pow_add]
  have : (x + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := by
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  nlinarith

end BvIntblastArith
