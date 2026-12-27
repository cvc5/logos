module

public import Cpc.Proofs.RuleSupport.ArithModOverModSupport
import all Cpc.Proofs.RuleSupport.ArithModOverModSupport
public import Cpc.Proofs.RuleSupport.TypeInversionSupport
import all Cpc.Proofs.RuleSupport.TypeInversionSupport

public section

open Eo
open SmtEval
open Smtm
open ArithModOverModSupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

/-!
Support for the `arith_mod_two_square` rules, which drop one copy of a repeated
factor `x` from a product taken modulo two, since `x * x` and `x` have the same
parity. `mod_two_square` is that fact; the rest of this file recovers the types
of the rules' arguments from the type of their conclusion.
-/

namespace ArithModTwoSquareSupport

abbrev modTwo (t : Term) : Term :=
  modTotalTerm t (Term.Numeral 2)

abbrev modTwoEq (lhs rhs : Term) : Term :=
  eqTerm (modTwo lhs) (modTwo rhs)

/-- `modTwoEq` as the rules' programs build it. -/
abbrev rawModTwoEq (lhs rhs : Term) : Term :=
  __eo_mk_apply
    (__eo_mk_apply (Term.UOp UserOp.eq)
      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mod_total) lhs)
        (Term.Numeral 2)))
    (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mod_total) rhs)
      (Term.Numeral 2))

theorem raw_mod_two_eq_of_ne_stuck (lhs rhs : Term)
    (h : rawModTwoEq lhs rhs ≠ Term.Stuck) :
    rawModTwoEq lhs rhs = modTwoEq lhs rhs := by
  have hEqFunNe := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ h
  have hRhsNe := eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ h
  have hLhsNe := eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hEqFunNe
  have hLhsFunNe := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hLhsNe
  have hRhsFunNe := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hRhsNe
  rw [rawModTwoEq, eo_mk_apply_eq_apply_of_ne_stuck _ _ h,
    eo_mk_apply_eq_apply_of_ne_stuck _ _ hEqFunNe,
    eo_mk_apply_eq_apply_of_ne_stuck _ _ hLhsNe,
    eo_mk_apply_eq_apply_of_ne_stuck _ _ hLhsFunNe,
    eo_mk_apply_eq_apply_of_ne_stuck _ _ hRhsNe,
    eo_mk_apply_eq_apply_of_ne_stuck _ _ hRhsFunNe]

/-! ## Types of the arguments -/

theorem lhs_type_int_of_mod_two_eq_bool (lhs rhs : Term)
    (h : __eo_typeof (modTwoEq lhs rhs) = Term.Bool) :
    __eo_typeof lhs = Term.Int := by
  change __eo_typeof_eq
      (__eo_typeof_div (__eo_typeof lhs) (__eo_typeof (Term.Numeral 2)))
      (__eo_typeof (modTwo rhs)) = Term.Bool at h
  have hNe := (RuleProofs.eo_typeof_eq_bool_operands_not_stuck _ _ h).1
  -- Only the `Int, Int` arm avoids `Stuck`.
  unfold __eo_typeof_div at hNe
  split at hNe
  next hLhs _ => exact hLhs
  next => contradiction

theorem typeof_plus_args_int (x y : Term)
    (h : __eo_typeof (plusTerm x y) = Term.Int) :
    __eo_typeof x = Term.Int ∧ __eo_typeof y = Term.Int :=
  RuleProofs.eo_typeof_plus_int_args _ _ h

theorem typeof_mult_args_int (x y : Term)
    (h : __eo_typeof (multTerm x y) = Term.Int) :
    __eo_typeof x = Term.Int ∧ __eo_typeof y = Term.Int :=
  RuleProofs.eo_typeof_plus_int_args _ _ h

theorem ne_stuck_of_typeof_int {t : Term}
    (h : __eo_typeof t = Term.Int) : t ≠ Term.Stuck := by
  rintro rfl
  have hStuck : __eo_typeof Term.Stuck = Term.Stuck := rfl
  rw [hStuck] at h
  cases h

/-- What a non-stuck list concatenation says about its arguments. -/
theorem list_concat_facts {f a b : Term}
    (h : __eo_list_concat f a b ≠ Term.Stuck) :
    __eo_is_list f a = Term.Boolean true ∧
      __eo_is_list f b = Term.Boolean true ∧
      __eo_get_nil_rec f a = __eo_get_nil_rec f b ∧
      __eo_list_concat f a b = __eo_list_concat_rec a b := by
  have hRec := eo_list_concat_eq_rec_of_ne_stuck f a b h
  rw [eo_list_concat_eq_guarded] at h
  have h2 := eo_requires_result_ne_stuck_of_ne_stuck _ _ _ h
  have h3 := eo_requires_result_ne_stuck_of_ne_stuck _ _ _ h2
  exact ⟨support_eo_requires_cond_eq_of_non_stuck h,
    support_eo_requires_cond_eq_of_non_stuck h2,
    (support_eq_of_eo_eq_true _ _
      (support_eo_requires_cond_eq_of_non_stuck h3)).symm, hRec⟩

/-- An integer sum or product of two lists has an integer second list. -/
theorem list_concat_rec_right_type_int (op a z : Term)
    (hOp : op = plusOp ∨ op = multOp)
    (hList : __eo_is_list op a = Term.Boolean true)
    (hTy : __eo_typeof (__eo_list_concat_rec a z) = Term.Int) :
    __eo_typeof z = Term.Int := by
  induction a, z using __eo_list_concat_rec.induct with
  | case1 z => rcases hOp with rfl | rfl <;> simp [__eo_is_list] at hList
  | case2 a ha =>
      have hStuck : __eo_list_concat_rec a Term.Stuck = Term.Stuck := by
        cases a <;> rfl
      exact absurd hStuck (ne_stuck_of_typeof_int hTy)
  | case3 f x xs z hz ih =>
      have hf := eo_is_list_cons_head_eq_of_true op f x xs hList
      subst f
      have hTailList := eo_is_list_tail_true_of_cons_self op x xs hList
      rw [eo_list_concat_rec_cons_eq op x xs z hz] at hTy
      rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ (ne_stuck_of_typeof_int hTy)]
        at hTy
      have hTailTy :
          __eo_typeof (__eo_list_concat_rec xs z) = Term.Int := by
        rcases hOp with rfl | rfl
        · exact (typeof_plus_args_int _ _ hTy).2
        · exact (typeof_mult_args_int _ _ hTy).2
      exact ih hTailList hTailTy
  | case4 nil z hNil hz hNot =>
      rwa [eo_list_concat_rec_nil_eq nil z hNil hNot] at hTy

/-- A translatable sum or product whose nil is an integer is an integer: its
elements have the type of its nil. -/
theorem list_type_int_of_nil_numeral (op a : Term) (n : native_Int)
    (hOp : op = plusOp ∨ op = multOp)
    (hList : __eo_is_list op a = Term.Boolean true)
    (hNilEq : __eo_get_nil_rec op a = Term.Numeral n)
    (hTrans : RuleProofs.eo_has_smt_translation a) :
    __smtx_typeof (__eo_to_smt a) = SmtType.Int := by
  induction op, a using __eo_get_nil_rec.induct with
  | case1 a => simp [__eo_is_list] at hList
  | case2 f hF => simp [__eo_is_list] at hList
  | case3 f g x xs hF ih =>
      have hg := eo_is_list_cons_head_eq_of_true f g x xs hList
      subst g
      have hTailList := eo_is_list_tail_true_of_cons_self f x xs hList
      rw [eo_get_nil_rec_cons_self_eq_of_tail_list f x xs hF hTailList]
        at hNilEq
      rcases hOp with rfl | rfl
      · have hArgs := arith_binop_args_of_non_none (op := SmtTerm.plus)
          (typeof_plus_eq (__eo_to_smt x) (__eo_to_smt xs)) hTrans
        have hTailTrans : RuleProofs.eo_has_smt_translation xs := by
          rcases hArgs with hArgs | hArgs <;>
            simp [RuleProofs.eo_has_smt_translation, hArgs.2]
        have hTailTy := ih (Or.inl rfl) hTailList hNilEq hTailTrans
        rcases hArgs with hArgs | hArgs
        · change __smtx_typeof
              (SmtTerm.plus (__eo_to_smt x) (__eo_to_smt xs)) = SmtType.Int
          rw [typeof_plus_eq]
          simp [__smtx_typeof_arith_overload_op_2, hArgs.1, hArgs.2]
        · rw [hArgs.2] at hTailTy
          cases hTailTy
      · have hArgs := arith_binop_args_of_non_none (op := SmtTerm.mult)
          (typeof_mult_eq (__eo_to_smt x) (__eo_to_smt xs)) hTrans
        have hTailTrans : RuleProofs.eo_has_smt_translation xs := by
          rcases hArgs with hArgs | hArgs <;>
            simp [RuleProofs.eo_has_smt_translation, hArgs.2]
        have hTailTy := ih (Or.inr rfl) hTailList hNilEq hTailTrans
        rcases hArgs with hArgs | hArgs
        · change __smtx_typeof
              (SmtTerm.mult (__eo_to_smt x) (__eo_to_smt xs)) = SmtType.Int
          rw [typeof_mult_eq]
          simp [__smtx_typeof_arith_overload_op_2, hArgs.1, hArgs.2]
        · rw [hArgs.2] at hTailTy
          cases hTailTy
  | case4 f nil hF hNil hNot =>
      have hGet : __eo_get_nil_rec f nil ≠ Term.Stuck := by
        rw [hNilEq]
        simp
      have hReq :
          __eo_requires (__eo_is_list_nil f nil) (Term.Boolean true) nil ≠
            Term.Stuck := by
        simpa [__eo_get_nil_rec] using hGet
      have hGetEq : __eo_get_nil_rec f nil = nil := by
        simpa [__eo_get_nil_rec] using
          eo_requires_result_eq
            (__eo_is_list_nil f nil) (Term.Boolean true) nil hReq
      rw [hGetEq] at hNilEq
      subst nil
      change __smtx_typeof (SmtTerm.Numeral n) = SmtType.Int
      rw [typeof_numeral_eq]

/-! ## Evaluation -/

/-- The list `xs * x * ys`, evaluated. -/
theorem mult_list_eval_of_args
    (M : SmtModel) (hM : model_wf M) (xs x ys : Term)
    (hXsTrans : RuleProofs.eo_has_smt_translation xs)
    (hXTrans : RuleProofs.eo_has_smt_translation x)
    (hYsTrans : RuleProofs.eo_has_smt_translation ys)
    (hTy :
      __eo_typeof
          (__eo_list_concat multOp xs (multTerm x (multTerm x ys))) =
        Term.Int) :
    ∃ a n b,
      MulListEval M
          (__eo_list_concat multOp xs (multTerm x (multTerm x ys)))
          (a * (n * (n * b))) ∧
        MulListEval M (__eo_list_concat multOp xs (multTerm x ys))
          (a * (n * b)) := by
  rcases list_concat_facts (ne_stuck_of_typeof_int hTy) with
    ⟨hXsList, hTailList, hNilEq, hRecEq⟩
  rw [hRecEq] at hTy
  have hTailTy := list_concat_rec_right_type_int multOp xs _ (Or.inr rfl)
    hXsList hTy
  have hXTy := (typeof_mult_args_int _ _ hTailTy).1
  have hYsTy :=
    (typeof_mult_args_int _ _ (typeof_mult_args_int _ _ hTailTy).2).2
  have hYsList := eo_is_list_tail_true_of_cons_self multOp x ys
    (eo_is_list_tail_true_of_cons_self multOp x (multTerm x ys) hTailList)
  have hXSmt := smtx_typeof_of_eo_int x hXTrans hXTy
  have hYsSmt := smtx_typeof_of_eo_int ys hYsTrans hYsTy
  rcases smt_eval_int_of_type M hM x hXSmt with ⟨n, hXEval⟩
  rcases MulListEval.of_type_and_list M hM hYsList hYsSmt with ⟨b, hYsEval⟩
  have hShort := MulListEval.cons hXSmt hXEval hYsEval
  have hLong := MulListEval.cons hXSmt hXEval hShort
  have hXsSmt := list_type_int_of_nil_numeral multOp xs 1 (Or.inr rfl) hXsList
    (hNilEq.trans (MulListEval.get_nil_eq hLong)) hXsTrans
  rcases MulListEval.of_type_and_list M hM hXsList hXsSmt with ⟨a, hXsEval⟩
  exact ⟨a, n, b, MulListEval.concat hXsEval hLong,
    MulListEval.concat hXsEval hShort⟩

theorem smtx_typeof_mod_two (t : Term)
    (hT : __smtx_typeof (__eo_to_smt t) = SmtType.Int) :
    __smtx_typeof (__eo_to_smt (modTwo t)) = SmtType.Int := by
  change __smtx_typeof
      (SmtTerm.mod_total (__eo_to_smt t) (SmtTerm.Numeral 2)) = SmtType.Int
  rw [typeof_mod_total_eq, typeof_numeral_eq]
  simp [native_ite, native_Teq, hT]

theorem smtx_eval_mod_two (M : SmtModel) (t : Term) (n : native_Int)
    (hT : __smtx_model_eval M (__eo_to_smt t) = SmtValue.Numeral n) :
    __smtx_model_eval M (__eo_to_smt (modTwo t)) =
      SmtValue.Numeral (native_mod_total n 2) := by
  change __smtx_model_eval M
      (SmtTerm.mod_total (__eo_to_smt t) (SmtTerm.Numeral 2)) = _
  rw [model_eval_mod_total_eq, hT, model_eval_numeral_eq]
  simp [__smtx_model_eval_mod_total]

/-- The rules' conclusion is well typed and true once both sides are integers
with the same parity. -/
theorem mod_two_eq_bool_and_true (M : SmtModel) (lhs rhs : Term)
    (m n : native_Int)
    (hLhsTy : __smtx_typeof (__eo_to_smt lhs) = SmtType.Int)
    (hLhsEval : __smtx_model_eval M (__eo_to_smt lhs) = SmtValue.Numeral m)
    (hRhsTy : __smtx_typeof (__eo_to_smt rhs) = SmtType.Int)
    (hRhsEval : __smtx_model_eval M (__eo_to_smt rhs) = SmtValue.Numeral n)
    (hMod : native_mod_total m 2 = native_mod_total n 2) :
    RuleProofs.eo_has_bool_type (modTwoEq lhs rhs) ∧
      eo_interprets M (modTwoEq lhs rhs) true := by
  have hLhsModTy := smtx_typeof_mod_two lhs hLhsTy
  have hRhsModTy := smtx_typeof_mod_two rhs hRhsTy
  exact RuleProofs.eo_eq_bool_type_and_interprets_of_eval_eq M _ _
    (hLhsModTy.trans hRhsModTy.symm) (by rw [hLhsModTy]; simp) (by
      rw [smtx_eval_mod_two M lhs m hLhsEval,
        smtx_eval_mod_two M rhs n hRhsEval, hMod])

/-! ## Arithmetic -/

/-- `n * n` and `n` have the same parity, also inside a product. -/
private theorem mul_square_eq_add_two_mul (a n b : Int) :
    ∃ k, a * (n * (n * b)) = a * (n * b) + 2 * k := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    exact ⟨a * b * (2 * m * m - m), by grind⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    exact ⟨a * b * (2 * m * m + m), by grind⟩

private theorem add_two_mul_emod_two (t p k s : Int) :
    (t + (p + 2 * k + s)) % 2 = (t + (p + s)) % 2 := by
  omega

theorem mod_two_square (a n b : native_Int) :
    native_mod_total (a * (n * (n * b))) 2 =
      native_mod_total (a * (n * b)) 2 := by
  rcases mul_square_eq_add_two_mul a n b with ⟨k, hk⟩
  unfold native_mod_total
  change (a * (n * (n * b))) % 2 = (a * (n * b)) % 2
  rw [hk]
  exact Int.add_mul_emod_self_left _ _ _

theorem mod_two_add_square (t a n b s : native_Int) :
    native_mod_total (t + (a * (n * (n * b)) + s)) 2 =
      native_mod_total (t + (a * (n * b) + s)) 2 := by
  rcases mul_square_eq_add_two_mul a n b with ⟨k, hk⟩
  unfold native_mod_total
  change (t + (a * (n * (n * b)) + s)) % 2 = (t + (a * (n * b) + s)) % 2
  rw [hk]
  exact add_two_mul_emod_two _ _ _ _

end ArithModTwoSquareSupport
