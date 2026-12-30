module

public import Cpc.Proofs.RuleSupport.BvToBoolSupport
import all Cpc.Proofs.RuleSupport.BvToBoolSupport
public import Cpc.Proofs.RuleSupport.BvIntblastArms
public import Cpc.Proofs.RuleSupport.BvIntblastArith
import all Cpc.Proofs.RuleSupport.BvIntblastArith

/-!
# Evaluating the terms built by `$bv_mk_intblast_step`

`IntT t v` says that `t` is an integer term whose value in each well-formed
model `M` is `v M`. The lemmas here build `IntT` (and `BoolT`) facts for the
terms that the int-blasting programs build, and invert them: if such a term
has a translation, its arguments have the expected types.
-/

public section

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

namespace BvIntblastSupport

open BvToBoolSupport
open BvIntblastArith

/-- `t` is an integer term whose value in a well-formed model `M` is `v M`. -/
def IntT (t : Term) (v : SmtModel → Int) : Prop :=
  __smtx_typeof (__eo_to_smt t) = SmtType.Int ∧
    ∀ M, model_wf M → __smtx_model_eval M (__eo_to_smt t) = SmtValue.Numeral (v M)

/-- `t` is a Boolean term whose value in a well-formed model `M` is `v M`. -/
def BoolT (t : Term) (v : SmtModel → Bool) : Prop :=
  __smtx_typeof (__eo_to_smt t) = SmtType.Bool ∧
    ∀ M, model_wf M → __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean (v M)

theorem ne_stuck_of_type {t : Term} {T : SmtType} (h : __smtx_typeof (__eo_to_smt t) = T)
    (hT : T ≠ SmtType.None) : t ≠ Term.Stuck := by
  rintro rfl; rw [typeof_stuck_none] at h; exact hT h.symm

theorem IntT.ne {t : Term} {v : SmtModel → Int} (h : IntT t v) : t ≠ Term.Stuck :=
  ne_stuck_of_type h.1 (by simp)

theorem BoolT.ne {t : Term} {v : SmtModel → Bool} (h : BoolT t v) : t ≠ Term.Stuck :=
  ne_stuck_of_type h.1 (by simp)

theorem mk_apply_of {f x : Term} (hf : f ≠ Term.Stuck) (hx : x ≠ Term.Stuck) :
    __eo_mk_apply f x = Term.Apply f x := by
  simp only [__eo_mk_apply]

theorem mk_apply_right_ne {f x : Term} (h : __eo_mk_apply f x ≠ Term.Stuck) :
    x ≠ Term.Stuck := by
  rintro rfl; apply h; cases f <;> rfl

/-! ## Numerals -/

theorem intT_num (n : Int) : IntT (Term.Numeral n) (fun _ => n) :=
  ⟨rfl, fun _ _ => rfl⟩

/-! ## `+` -/

theorem intT_plus {a b : Term} {f g : SmtModel → Int} (ha : IntT a f) (hb : IntT b g) :
    IntT (Term.Apply (Term.Apply (Term.UOp UserOp.plus) a) b) (fun M => f M + g M) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.plus _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, __smtx_typeof_arith_overload_op_2]
  · change __smtx_model_eval M (SmtTerm.plus _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval_plus, native_zplus]

theorem intT_neg {a b : Term} {f g : SmtModel → Int} (ha : IntT a f) (hb : IntT b g) :
    IntT (Term.Apply (Term.Apply (Term.UOp UserOp.neg) a) b) (fun M => f M - g M) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.neg _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, __smtx_typeof_arith_overload_op_2]
  · change __smtx_model_eval M (SmtTerm.neg _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval__, native_zplus,
      native_zneg, Int.sub_eq_add_neg]

theorem intT_mult {a b : Term} {f g : SmtModel → Int} (ha : IntT a f) (hb : IntT b g) :
    IntT (Term.Apply (Term.Apply (Term.UOp UserOp.mult) a) b) (fun M => f M * g M) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.mult _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, __smtx_typeof_arith_overload_op_2]
  · change __smtx_model_eval M (SmtTerm.mult _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval_mult, native_zmult]

theorem intT_mod {a b : Term} {f g : SmtModel → Int} (ha : IntT a f) (hb : IntT b g) :
    IntT (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) a) b) (fun M => f M % g M) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.mod_total _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, native_ite, native_Teq]
  · change __smtx_model_eval M (SmtTerm.mod_total _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval_mod_total,
      native_mod_total]

theorem intT_div {a b : Term} {f g : SmtModel → Int} (ha : IntT a f) (hb : IntT b g) :
    IntT (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) a) b) (fun M => f M / g M) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.div_total _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, native_ite, native_Teq]
  · change __smtx_model_eval M (SmtTerm.div_total _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval_div_total,
      native_div_total]

theorem intT_ite {c a b : Term} {p : SmtModel → Bool} {f g : SmtModel → Int}
    (hc : BoolT c p) (ha : IntT a f) (hb : IntT b g) :
    IntT (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) a) b)
      (fun M => if p M then f M else g M) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.ite _ _ _) = _
    simp [__smtx_typeof, hc.1, ha.1, hb.1, __smtx_typeof_ite, native_ite, native_Teq]
  · change __smtx_model_eval M (SmtTerm.ite _ _ _) = _
    simp only [__smtx_model_eval, hc.2 M hM, ha.2 M hM, hb.2 M hM]
    cases p M <;> rfl

theorem intT_purify_ubv {a : Term} {w : Nat}
    (ha : __smtx_typeof (__eo_to_smt a) = SmtType.BitVec w) :
    IntT (Term.Apply (Term.UOp UserOp._at_purify) (Term.Apply (Term.UOp UserOp.ubv_to_int) a))
      (fun M => match __smtx_model_eval M (__eo_to_smt a) with
        | SmtValue.Binary _ x => x
        | _ => 0) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm._at_purify (SmtTerm.ubv_to_int _)) = _
    simp [__smtx_typeof, ha, __smtx_typeof_bv_op_1_ret]
  · change __smtx_model_eval M (SmtTerm._at_purify (SmtTerm.ubv_to_int _)) = _
    rcases smt_eval_binary_of_smt_type_bitvec M hM _ w ha with ⟨n, hEval, _⟩
    simp [__smtx_model_eval, __smtx_model_eval__at_purify, hEval, __smtx_model_eval_ubv_to_int]

/-! ## Boolean terms -/

theorem boolT_lt {a b : Term} {f g : SmtModel → Int} (ha : IntT a f) (hb : IntT b g) :
    BoolT (Term.Apply (Term.Apply (Term.UOp UserOp.lt) a) b) (fun M => decide (f M < g M)) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.lt _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, __smtx_typeof_arith_overload_op_2_ret]
  · change __smtx_model_eval M (SmtTerm.lt _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval_lt, native_zlt]

theorem boolT_geq {a b : Term} {f g : SmtModel → Int} (ha : IntT a f) (hb : IntT b g) :
    BoolT (Term.Apply (Term.Apply (Term.UOp UserOp.geq) a) b) (fun M => decide (g M ≤ f M)) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.geq _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, __smtx_typeof_arith_overload_op_2_ret]
  · change __smtx_model_eval M (SmtTerm.geq _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval_geq,
      __smtx_model_eval_leq, native_zleq]

theorem boolT_eq_int {a b : Term} {f g : SmtModel → Int} (ha : IntT a f) (hb : IntT b g) :
    BoolT (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b) (fun M => decide (f M = g M)) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.eq _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, __smtx_typeof_eq, __smtx_typeof_guard, native_ite,
      native_Teq]
  · change __smtx_model_eval M (SmtTerm.eq _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval_eq, native_veq]

theorem boolT_and {a b : Term} {p q : SmtModel → Bool} (ha : BoolT a p) (hb : BoolT b q) :
    BoolT (Term.Apply (Term.Apply (Term.UOp UserOp.and) a) b) (fun M => p M && q M) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.and _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, native_ite, native_Teq]
  · change __smtx_model_eval M (SmtTerm.and _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval_and, native_and]

theorem boolT_or {a b : Term} {p q : SmtModel → Bool} (ha : BoolT a p) (hb : BoolT b q) :
    BoolT (Term.Apply (Term.Apply (Term.UOp UserOp.or) a) b) (fun M => p M || q M) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.or _ _) = _
    simp [__smtx_typeof, ha.1, hb.1, native_ite, native_Teq]
  · change __smtx_model_eval M (SmtTerm.or _ _) = _
    simp [__smtx_model_eval, ha.2 M hM, hb.2 M hM, __smtx_model_eval_or, native_or]

theorem boolT_true : BoolT (Term.Boolean true) (fun _ => true) :=
  ⟨rfl, fun _ _ => rfl⟩

/-! ## Inversions

If one of these terms has a translation, its arguments have the types the
operator expects. -/

/-- The SMT type of the translation of `t`. -/
abbrev ty (t : Term) : SmtType := __smtx_typeof (__eo_to_smt t)

theorem arith2_inv {T U : SmtType} (h : __smtx_typeof_arith_overload_op_2 T U ≠ SmtType.None) :
    (T = SmtType.Int ∧ U = SmtType.Int) ∨ (T = SmtType.Real ∧ U = SmtType.Real) := by
  cases T <;> cases U <;> simp_all [__smtx_typeof_arith_overload_op_2]

theorem arith2_ret_inv {T U V : SmtType}
    (h : __smtx_typeof_arith_overload_op_2_ret T U V ≠ SmtType.None) :
    (T = SmtType.Int ∧ U = SmtType.Int) ∨ (T = SmtType.Real ∧ U = SmtType.Real) := by
  cases T <;> cases U <;> simp_all [__smtx_typeof_arith_overload_op_2_ret]

theorem inv_plus {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.plus) a) b)) :
    (ty a = SmtType.Int ∧ ty b = SmtType.Int) ∨ (ty a = SmtType.Real ∧ ty b = SmtType.Real) := by
  have h' : __smtx_typeof (SmtTerm.plus (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof] at h'
  exact arith2_inv h'

theorem inv_neg {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.neg) a) b)) :
    (ty a = SmtType.Int ∧ ty b = SmtType.Int) ∨ (ty a = SmtType.Real ∧ ty b = SmtType.Real) := by
  have h' : __smtx_typeof (SmtTerm.neg (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof] at h'
  exact arith2_inv h'

theorem inv_mult {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.mult) a) b)) :
    (ty a = SmtType.Int ∧ ty b = SmtType.Int) ∨ (ty a = SmtType.Real ∧ ty b = SmtType.Real) := by
  have h' : __smtx_typeof (SmtTerm.mult (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof] at h'
  exact arith2_inv h'

theorem inv_lt {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.lt) a) b)) :
    (ty a = SmtType.Int ∧ ty b = SmtType.Int) ∨ (ty a = SmtType.Real ∧ ty b = SmtType.Real) := by
  have h' : __smtx_typeof (SmtTerm.lt (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof] at h'
  exact arith2_ret_inv h'

theorem inv_geq {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.geq) a) b)) :
    (ty a = SmtType.Int ∧ ty b = SmtType.Int) ∨ (ty a = SmtType.Real ∧ ty b = SmtType.Real) := by
  have h' : __smtx_typeof (SmtTerm.geq (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof] at h'
  exact arith2_ret_inv h'

theorem inv_mod {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) a) b)) :
    ty a = SmtType.Int ∧ ty b = SmtType.Int := by
  have h' : __smtx_typeof (SmtTerm.mod_total (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof, native_ite, native_Teq] at h'
  split_ifs at h' <;> simp_all

theorem inv_div {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) a) b)) :
    ty a = SmtType.Int ∧ ty b = SmtType.Int := by
  have h' : __smtx_typeof (SmtTerm.div_total (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof, native_ite, native_Teq] at h'
  split_ifs at h' <;> simp_all

theorem ite_inv {C A B : SmtType} (h : __smtx_typeof_ite C A B ≠ SmtType.None) :
    C = SmtType.Bool ∧ A = B ∧ A ≠ SmtType.None := by
  cases C <;> simp [__smtx_typeof_ite, native_ite, native_Teq] at h ⊢
  by_cases hAB : A = B <;> simp_all

theorem inv_ite {c a b : Term}
    (h : Tr (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) a) b)) :
    ty c = SmtType.Bool ∧ ty a = ty b ∧ ty a ≠ SmtType.None := by
  have h' : __smtx_typeof (SmtTerm.ite (__eo_to_smt c) (__eo_to_smt a) (__eo_to_smt b)) ≠
      SmtType.None := h
  simp only [__smtx_typeof] at h'
  exact ite_inv h'

theorem inv_eq {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b)) :
    ty a = ty b ∧ ty a ≠ SmtType.None := by
  have h' : __smtx_typeof (SmtTerm.eq (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq] at h'
  split_ifs at h' <;> simp_all

theorem inv_and {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.and) a) b)) :
    ty a = SmtType.Bool ∧ ty b = SmtType.Bool := by
  have h' : __smtx_typeof (SmtTerm.and (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof, native_ite, native_Teq] at h'
  split_ifs at h' <;> simp_all

theorem inv_or {a b : Term} (h : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.or) a) b)) :
    ty a = SmtType.Bool ∧ ty b = SmtType.Bool := by
  have h' : __smtx_typeof (SmtTerm.or (__eo_to_smt a) (__eo_to_smt b)) ≠ SmtType.None := h
  simp only [__smtx_typeof, native_ite, native_Teq] at h'
  split_ifs at h' <;> simp_all

/-- Peels the `__eo_mk_apply` of a translatable application. -/
theorem tr_mk {f x : Term} (h : Tr (__eo_mk_apply f x)) :
    __eo_mk_apply f x = Term.Apply f x :=
  mk_apply_eq (ne_stuck_of_translation h)

theorem IntT.congr {t : Term} {f g : SmtModel → Int} (h : IntT t f) (e : ∀ M, f M = g M) :
    IntT t g := by
  have : f = g := funext e
  exact this ▸ h

theorem BoolT.congr {t : Term} {f g : SmtModel → Bool} (h : BoolT t f) (e : ∀ M, f M = g M) :
    BoolT t g := by
  have : f = g := funext e
  exact this ▸ h

/-! ## `$arith_eval_int_pow_2` and `$iota` -/

theorem pow2T_num (n : Int) (X : Term) (h : n < 4294967296) :
    __eo_ite (__eo_is_z (Term.Numeral n))
        (__eo_ite (__eo_is_neg (Term.Numeral n)) (Term.Numeral 0)
          (__eo_pow (Term.Numeral 2) (Term.Numeral n))) X =
      Term.Numeral (native_int_pow2 n) := by
  by_cases hn : n < 0
  · simp [__eo_ite, __eo_is_z, __eo_is_z_internal, __eo_is_neg, native_ite, native_teq,
      native_and, native_not, native_zlt, hn, pow2_neg hn]
  · have h0 : 0 ≤ n := by omega
    simp [__eo_ite, __eo_is_z, __eo_is_z_internal, __eo_is_neg, __eo_pow, native_ite,
      native_teq, native_and, native_not, native_zlt, native_zleq, hn, h0, h,
      native_int_pow2]

/-- The list `[start, start + 1, …, start + n - 1]` of integers. -/
def rangeT : Int → Nat → Term
  | _, 0 => Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) (Term.UOp UserOp.Int)
  | start, n + 1 =>
      Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) (Term.Numeral start))
        (rangeT (start + 1) n)

/-- The list of `n` zeros. -/
def zerosT : Nat → Term
  | 0 => Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) (Term.UOp UserOp.Int)
  | n + 1 =>
      Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) (Term.Numeral 0))
        (zerosT n)

theorem rangeT_ne (start : Int) (n : Nat) : rangeT start n ≠ Term.Stuck := by
  cases n <;> simp [rangeT]

theorem zerosT_ne (n : Nat) : zerosT n ≠ Term.Stuck := by
  cases n <;> simp [zerosT]

theorem list_repeat_rec_zeros : ∀ n,
    __eo_list_repeat_rec (Term.UOp UserOp._at__at_TypedList_cons) (Term.Numeral 0) n =
      zerosT n
  | 0 => by rfl
  | n + 1 => by
      simp [__eo_list_repeat_rec, zerosT, list_repeat_rec_zeros n, __eo_mk_apply, zerosT_ne]

theorem iota_rec_zeros : ∀ (n : Nat) (start : Int),
    __iota_rec (zerosT n) (Term.Numeral start) = rangeT start n
  | 0, _ => by rfl
  | n + 1, start => by
      simp only [zerosT, rangeT, __iota_rec, __eo_add, native_zplus]
      rw [iota_rec_zeros n (start + 1)]
      simp [__eo_mk_apply, rangeT_ne]

/-- `($iota n)` is the list `[0, …, n-1]`. -/
theorem iotaT_eq (n : Nat) (hn : n < 4294967296) :
    __eo_requires (__eo_is_neg (Term.Numeral n)) (Term.Boolean false)
        (__iota_rec (__eo_list_repeat (Term.UOp UserOp._at__at_TypedList_cons)
          (Term.Numeral 0) (Term.Numeral n)) (Term.Numeral 0)) =
      rangeT 0 n := by
  have hnot : ¬ 4294967296 ≤ n := by omega
  have hrep : __eo_list_repeat (Term.UOp UserOp._at__at_TypedList_cons) (Term.Numeral 0)
      (Term.Numeral n) = zerosT n := by
    simp [__eo_list_repeat, native_ite, native_and, native_zleq, native_zlt_eq,
      native_int_to_nat, hnot, list_repeat_rec_zeros]
  rw [hrep, iota_rec_zeros]
  simp [__eo_requires, __eo_is_neg, native_ite, native_teq, native_not, native_zlt_eq]

/-! ## The sum for `bvand` -/

/-- The summand that `$bv_intblast_and_sum` adds for bit `k`, with its
accumulator `ac`. -/
def andAccT (x y ac : Term) (k : Int) : Term :=
  let p := Term.Numeral (native_int_pow2 k)
  let bit := fun z => Term.Apply (Term.Apply (Term.UOp UserOp.eq)
    (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total)
      (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) z) p)) (Term.Numeral 2)))
    (Term.Numeral 1)
  Term.Apply (Term.Apply (Term.UOp UserOp.plus) ac)
    (Term.Apply (Term.Apply (Term.UOp UserOp.plus)
      (Term.Apply (Term.Apply (Term.UOp UserOp.mult) p)
        (Term.Apply (Term.Apply (Term.UOp UserOp.mult)
          (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite)
            (Term.Apply (Term.Apply (Term.UOp UserOp.and) (bit x))
              (Term.Apply (Term.Apply (Term.UOp UserOp.and) (bit y)) (Term.Boolean true))))
            (Term.Numeral 1)) (Term.Numeral 0)))
          (Term.Numeral 1))))
      (Term.Numeral 0))

theorem intT_andAcc {x y ac : Term} {X Y A : SmtModel → Int} (hx : IntT x X) (hy : IntT y Y)
    (hac : IntT ac A) (k : Nat) :
    IntT (andAccT x y ac k) (fun M => A M + andTerm (X M) (Y M) k) := by
  have hp := intT_num (native_int_pow2 k)
  have hb : ∀ {z Z}, IntT z Z → BoolT (Term.Apply (Term.Apply (Term.UOp UserOp.eq)
      (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total)
        (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) z)
          (Term.Numeral (native_int_pow2 k)))) (Term.Numeral 2))) (Term.Numeral 1))
      (fun M => decide ((Z M / native_int_pow2 k) % 2 = 1)) := fun hz =>
    boolT_eq_int (intT_mod (intT_div hz hp) (intT_num 2)) (intT_num 1)
  have h := intT_plus hac (intT_plus (intT_mult hp (intT_mult
    (intT_ite (boolT_and (hb hx) (boolT_and (hb hy) boolT_true)) (intT_num 1) (intT_num 0))
    (intT_num 1))) (intT_num 0))
  refine h.congr (fun M => ?_)
  simp only [andTerm, pow2_nat]
  by_cases h1 : X M / 2 ^ k % 2 = 1 <;> by_cases h2 : Y M / 2 ^ k % 2 = 1 <;> simp [h1, h2]

theorem andAccT_ne (x y ac : Term) (k : Int) : andAccT x y ac k ≠ Term.Stuck := by
  simp [andAccT]

theorem intT_and_sum {x y : Term} {X Y : SmtModel → Int} (hx : IntT x X) (hy : IntT y Y) :
    ∀ (n : Nat) (k : Nat) (ac : Term) (A : SmtModel → Int), IntT ac A →
      k + n < 4294967296 →
      IntT (__bv_intblast_and_sum x y (rangeT k n) ac)
        (fun M => (List.range' k n).foldl (fun a i => a + andTerm (X M) (Y M) i) (A M))
  | 0, k, ac, A, hac, _ => by
      rw [rangeT, bv_intblast_and_sum_nil_eq _ _ _ hx.ne hy.ne hac.ne]
      simpa using hac
  | n + 1, k, ac, A, hac, hk => by
      rw [rangeT, bv_intblast_and_sum_cons_eq _ _ _ _ _ hx.ne hy.ne hac.ne,
        pow2T_num (k : Int) _ (by omega)]
      simp only [mk_apply_of, ne_eq, reduceCtorEq, not_false_eq_true]
      change IntT (__bv_intblast_and_sum x y (rangeT ((k : Int) + 1) n) (andAccT x y ac k)) _
      have ih := intT_and_sum hx hy n (k + 1) _ _ (intT_andAcc hx hy hac k) (by omega)
      push_cast at ih
      refine ih.congr (fun M => ?_)
      simp [List.range'_succ]

theorem pow2T_ne (w : Nat) : Term.Numeral (w : Int) ≠ Term.Stuck := by simp

/-- `$bv_intblast_and` computes the bitwise and. -/
theorem intT_and {x y : Term} {X Y : SmtModel → Int} (hx : IntT x X) (hy : IntT y Y)
    (w : Nat) (hw : w < 4294967296) :
    IntT (__bv_intblast_and x y (Term.Numeral w)) (fun M => andSum (X M) (Y M) w 0) := by
  rw [bv_intblast_and_main_eq _ _ _ hx.ne hy.ne (pow2T_ne w), iotaT_eq w hw]
  have h := intT_and_sum hx hy w 0 _ _ (intT_num 0) (by omega)
  refine h.congr (fun M => ?_)
  simp [andSum, List.range_eq_range']

/-- `$bv_intblast_or` computes the formula for `bvor`. -/
theorem intT_or {x y : Term} {X Y : SmtModel → Int} (hx : IntT x X) (hy : IntT y Y)
    (w : Nat) (hw : w < 4294967296) :
    IntT (__bv_intblast_or x y (Term.Numeral w)) (fun M => orF (X M) (Y M) w) := by
  have ha := intT_and hx hy w hw
  rw [bv_intblast_or_main_eq _ _ _ hx.ne hy.ne (pow2T_ne w), pow2T_num (w : Int) _ (by omega)]
  simp only [mk_apply_of, ne_eq, reduceCtorEq, not_false_eq_true, ha.ne]
  have hp := intT_num (native_int_pow2 w)
  refine (intT_mod (intT_neg (intT_mod (intT_plus hx (intT_plus hy (intT_num 0))) hp) ha)
    hp).congr (fun M => ?_)
  simp [orF, pow2_nat]

theorem intT_apply_and {x y : Term} {X Y : SmtModel → Int} (hx : IntT x X) (hy : IntT y Y)
    (w : Nat) (hw : w < 4294967296) :
    IntT (__bv_intblast_apply_binary (Term.UOp UserOp.bvand) x y (Term.Numeral w))
      (fun M => andSum (X M) (Y M) w 0) := by
  rw [bv_intblast_apply_binary_bvand_eq _ _ _ hx.ne hy.ne (pow2T_ne w)]
  exact intT_and hx hy w hw

theorem intT_apply_or {x y : Term} {X Y : SmtModel → Int} (hx : IntT x X) (hy : IntT y Y)
    (w : Nat) (hw : w < 4294967296) :
    IntT (__bv_intblast_apply_binary (Term.UOp UserOp.bvor) x y (Term.Numeral w))
      (fun M => orF (X M) (Y M) w) := by
  rw [bv_intblast_apply_binary_bvor_eq _ _ _ hx.ne hy.ne (pow2T_ne w)]
  exact intT_or hx hy w hw

theorem intT_apply_xor {x y : Term} {X Y : SmtModel → Int} (hx : IntT x X) (hy : IntT y Y)
    (w : Nat) (hw : w < 4294967296) :
    IntT (__bv_intblast_apply_binary (Term.UOp UserOp.bvxor) x y (Term.Numeral w))
      (fun M => xorF (X M) (Y M) w) := by
  have ha := intT_and hx hy w hw
  have ho := intT_or hx hy w hw
  rw [bv_intblast_apply_binary_bvxor_eq _ _ _ hx.ne hy.ne (pow2T_ne w),
    pow2T_num (w : Int) _ (by omega)]
  simp only [mk_apply_of, ne_eq, reduceCtorEq, not_false_eq_true, ha.ne, ho.ne]
  refine (intT_mod (intT_neg ho ha) (intT_num (native_int_pow2 w))).congr (fun M => ?_)
  simp [xorF, pow2_nat]

/-! ## Shifts -/

theorem intT_shift_rec {x y : Term} {X Y : SmtModel → Int} (hx : IntT x X) (hy : IntT y Y)
    (isLeft : Bool) (w : Nat) (hw : w < 4294967296) :
    ∀ (n k : Nat) (ac : Term) (A : SmtModel → Int), IntT ac A → k + n < 4294967296 →
      IntT (__bv_intblast_shift_rec x y (Term.Boolean isLeft) (rangeT k n) (Term.Numeral w) ac)
        (fun M => (List.range' k n).foldl
          (fun a (i : Nat) => if Y M = (i : Int) then shiftF isLeft (X M) w i else a) (A M))
  | 0, k, ac, A, hac, _ => by
      rw [rangeT, bv_intblast_shift_rec_nil_eq _ _ _ _ _ hx.ne hy.ne (by simp) (pow2T_ne w)
        hac.ne]
      simpa using hac
  | n + 1, k, ac, A, hac, hk => by
      rw [rangeT, bv_intblast_shift_rec_cons_eq _ _ _ _ _ _ _ hx.ne hy.ne (by simp) (pow2T_ne w)
        hac.ne, pow2T_num (k : Int) _ (by omega), pow2T_num (w : Int) _ (by omega)]
      have hp := intT_num (native_int_pow2 k)
      have hc := boolT_eq_int hy (intT_num (k : Int))
      simp only [mk_apply_of, ne_eq, reduceCtorEq, not_false_eq_true]
      have hF : IntT (__eo_ite (Term.Boolean isLeft)
          (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total)
            (Term.Apply (Term.Apply (Term.UOp UserOp.mult) x)
              (Term.Apply (Term.Apply (Term.UOp UserOp.mult)
                (Term.Numeral (native_int_pow2 k))) (Term.Numeral 1))))
            (Term.Numeral (native_int_pow2 w)))
          (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) x)
            (Term.Numeral (native_int_pow2 k))))
          (fun M => shiftF isLeft (X M) w k) := by
        cases isLeft
        · simp only [__eo_ite, native_ite, native_teq, Term.Boolean.injEq, Bool.false_eq_true,
            decide_false, ↓reduceIte, decide_true]
          refine (intT_div hx hp).congr (fun M => ?_)
          simp [shiftF, pow2_nat]
        · simp only [__eo_ite, native_ite, native_teq, decide_true, ↓reduceIte]
          refine (intT_mod (intT_mult hx (intT_mult hp (intT_num 1)))
            (intT_num (native_int_pow2 w))).congr (fun M => ?_)
          simp [shiftF, pow2_nat]
      rw [mk_apply_of (by simp) hF.ne, mk_apply_of (by simp) hac.ne]
      have ih := intT_shift_rec hx hy isLeft w hw n (k + 1) _ _ (intT_ite hc hF hac) (by omega)
      push_cast at ih
      refine ih.congr (fun M => ?_)
      simp [List.range'_succ]

/-- `$bv_intblast_shift` computes the `ite` chain over the shift amounts. -/
theorem intT_shift {x y : Term} {X Y : SmtModel → Int} (hx : IntT x X) (hy : IntT y Y)
    (isLeft : Bool) (w : Nat) (hw : w < 4294967296) :
    IntT (__bv_intblast_shift x y (Term.Boolean isLeft) (Term.Numeral w))
      (fun M => shiftSum isLeft (X M) (Y M) w w 0) := by
  rw [bv_intblast_shift_main_eq _ _ _ _ hx.ne hy.ne (by simp) (pow2T_ne w), iotaT_eq w hw]
  have h := intT_shift_rec hx hy isLeft w hw w 0 _ _ (intT_num 0) (by omega)
  refine h.congr (fun M => ?_)
  simp [shiftSum, List.range_eq_range']

end BvIntblastSupport
