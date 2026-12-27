module

public import Cpc.Proofs.RuleSupport.StrLeqConcatNarySupport
import all Cpc.Proofs.RuleSupport.StrLeqConcatNarySupport

public section

open Eo
open SmtEval
open Smtm
open StrLeqConcatSupport
open StrLeqConcatNarySupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

/-!
Support for the `str_leq_concat_unify` rules and `str_leq_total`: the values of
string terms as native strings, and the facts about the lexicographic order on
native strings that those rules state.
-/

namespace StrLeqConcatUnifySupport

/-! ## The order on native strings -/

theorem native_str_leq_bool_eq_true_iff (s t : native_String) :
    native_str_leq_bool s t = true ↔ s = t ∨ s < t := by
  simp [native_str_leq_bool, native_str_lt, SmtEval.native_or]

theorem native_str_leq_bool_nil_left (s : native_String) :
    native_str_leq_bool [] s = true := by
  cases s <;> simp [native_str_leq_bool_eq_true_iff]

theorem native_str_leq_bool_nil_right (s : native_String) :
    native_str_leq_bool s [] = decide (s = []) := by
  cases s <;> simp [native_str_leq_bool, native_str_lt, SmtEval.native_or]

/-- A string is at most each of its extensions. -/
theorem native_str_leq_bool_append_self (s t : native_String) :
    native_str_leq_bool s (s ++ t) = true := by
  have h := native_str_leq_bool_append_common s [] t
  rw [List.append_nil] at h
  rw [h, native_str_leq_bool_nil_left]

/-- An extension of a string is at most that string only if it adds nothing. -/
theorem native_str_leq_bool_append_self_left (s t : native_String) :
    native_str_leq_bool (s ++ t) s = decide (t = []) := by
  have h := native_str_leq_bool_append_common s t []
  rw [List.append_nil] at h
  rw [h, native_str_leq_bool_nil_right]

/-- The order is total and antisymmetric. -/
theorem native_str_leq_bool_total (s t : native_String) :
    native_str_leq_bool s t =
      (decide (s = t) || !native_str_leq_bool t s) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, native_str_leq_bool_eq_true_iff]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · refine Or.inr ?_
      rintro (rfl | h')
      · exact List.lt_irrefl _ h
      · exact List.lt_asymm h h'
  · rintro (rfl | h)
    · exact Or.inl rfl
    · by_cases hEq : s = t
      · exact Or.inl hEq
      · refine Or.inr ?_
        have hNotLt : ¬ t < s := fun h' => h (Or.inr h')
        rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp hNotLt) with hLt | hEq'
        · exact hLt
        · exact absurd hEq' hEq

/-! ## Values of string terms -/

theorem eval_seq_char
    (M : SmtModel) (hM : model_wf M) (x : Term)
    (hxTy : __smtx_typeof (__eo_to_smt x) = SmtType.Seq SmtType.Char) :
    ∃ s : native_String,
      __smtx_model_eval M (__eo_to_smt x) =
        SmtValue.Seq (native_pack_string s) := by
  have hValTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt x)) =
        SmtType.Seq SmtType.Char := by
    simpa [hxTy] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt x) (by
        unfold term_has_non_none_type
        rw [hxTy]
        simp)
  rcases seq_value_canonical hValTy with ⟨sx, hEval⟩
  have hSxTy :
      __smtx_typeof_seq_value sx = SmtType.Seq SmtType.Char := by
    simpa [__smtx_typeof_value, hEval] using hValTy
  exact ⟨native_unpack_string sx, by
    rw [hEval, native_pack_string_unpack_string_of_typeof_seq_char sx hSxTy]⟩

theorem eval_concat
    (M : SmtModel) (x y : Term) (s t : native_String)
    (hx : __smtx_model_eval M (__eo_to_smt x) =
      SmtValue.Seq (native_pack_string s))
    (hy : __smtx_model_eval M (__eo_to_smt y) =
      SmtValue.Seq (native_pack_string t)) :
    __smtx_model_eval M (__eo_to_smt (mkConcat x y)) =
      SmtValue.Seq (native_pack_string (s ++ t)) := by
  change __smtx_model_eval M
      (SmtTerm.str_concat (__eo_to_smt x) (__eo_to_smt y)) = _
  rw [model_eval_str_concat_eq, hx, hy]
  change SmtValue.Seq
      (native_pack_seq (__smtx_elem_typeof_seq_value (native_pack_string s))
        (native_unpack_seq (native_pack_string s) ++
          native_unpack_seq (native_pack_string t))) = _
  simp only [native_pack_string, elem_typeof_pack_seq,
    Smtm.native_unpack_pack_seq, List.map_append]

theorem eval_str_leq
    (M : SmtModel) (x y : Term) (s t : native_String)
    (hx : __smtx_model_eval M (__eo_to_smt x) =
      SmtValue.Seq (native_pack_string s))
    (hy : __smtx_model_eval M (__eo_to_smt y) =
      SmtValue.Seq (native_pack_string t)) :
    __smtx_model_eval M (__eo_to_smt (mkStrLeq x y)) =
      SmtValue.Boolean (native_str_leq_bool s t) := by
  change __smtx_model_eval M
      (SmtTerm.str_leq (__eo_to_smt x) (__eo_to_smt y)) = _
  rw [smtx_eval_str_leq_term_eq, hx, hy, smtx_eval_str_leq_pack_string]

theorem eval_str_eq
    (M : SmtModel) (x y : Term) (s t : native_String)
    (hx : __smtx_model_eval M (__eo_to_smt x) =
      SmtValue.Seq (native_pack_string s))
    (hy : __smtx_model_eval M (__eo_to_smt y) =
      SmtValue.Seq (native_pack_string t)) :
    __smtx_model_eval M (__eo_to_smt (mkEq x y)) =
      SmtValue.Boolean (decide (s = t)) := by
  change __smtx_model_eval M
      (SmtTerm.eq (__eo_to_smt x) (__eo_to_smt y)) = _
  rw [smtx_eval_eq_term_eq, hx, hy]
  simp [__smtx_model_eval_eq, native_veq, native_pack_string_inj]

/-- `__str_nary_elim` does not change the value of a string. -/
theorem eval_str_nary_elim
    (M : SmtModel) (hM : model_wf M) (x : Term) (s : native_String)
    (hxTy : __smtx_typeof (__eo_to_smt x) = SmtType.Seq SmtType.Char)
    (hElim : __str_nary_elim x ≠ Term.Stuck)
    (hx : __smtx_model_eval M (__eo_to_smt x) =
      SmtValue.Seq (native_pack_string s)) :
    __smtx_model_eval M (__eo_to_smt (__str_nary_elim x)) =
      SmtValue.Seq (native_pack_string s) := by
  have hRel := smt_value_rel_str_nary_elim M hM x SmtType.Char hxTy hElim
  rw [hx] at hRel
  exact (RuleProofs.smt_value_rel_iff_eq _ _ (by
    rintro ⟨r1, r2, _, h⟩
    cases h)).1 hRel

/-! ## Types -/

theorem smtx_typeof_concat_char (x y : Term)
    (hx : __smtx_typeof (__eo_to_smt x) = SmtType.Seq SmtType.Char)
    (hy : __smtx_typeof (__eo_to_smt y) = SmtType.Seq SmtType.Char) :
    __smtx_typeof (__eo_to_smt (mkConcat x y)) =
      SmtType.Seq SmtType.Char :=
  smt_typeof_str_concat_of_seq x y SmtType.Char hx hy

theorem eo_has_bool_type_str_leq (x y : Term)
    (hx : __smtx_typeof (__eo_to_smt x) = SmtType.Seq SmtType.Char)
    (hy : __smtx_typeof (__eo_to_smt y) = SmtType.Seq SmtType.Char) :
    RuleProofs.eo_has_bool_type (mkStrLeq x y) := by
  change __smtx_typeof (SmtTerm.str_leq (__eo_to_smt x) (__eo_to_smt y)) =
    SmtType.Bool
  rw [typeof_str_leq_eq]
  simp [hx, hy, native_ite, native_Teq]

theorem eo_has_bool_type_str_eq (x y : Term)
    (hx : __smtx_typeof (__eo_to_smt x) = SmtType.Seq SmtType.Char)
    (hy : __smtx_typeof (__eo_to_smt y) = SmtType.Seq SmtType.Char) :
    RuleProofs.eo_has_bool_type (mkEq x y) :=
  RuleProofs.eo_has_bool_type_eq_of_same_smt_type x y (by rw [hx, hy])
    (by rw [hx]; simp)

/-- The operands of a well-typed `str.<=` are strings. -/
theorem eo_typeof_str_leq_args (x y : Term)
    (h : __eo_typeof (mkStrLeq x y) ≠ Term.Stuck) :
    __eo_typeof x = Term.Apply Term.Seq Term.Char ∧
      __eo_typeof y = Term.Apply Term.Seq Term.Char :=
  eo_typeof_str_leq_args_of_ne_stuck _ _ h

/-- The operands of a concatenation that is a string are strings. -/
theorem eo_typeof_concat_char_args (x y : Term)
    (h : __eo_typeof (mkConcat x y) = Term.Apply Term.Seq Term.Char) :
    __eo_typeof x = Term.Apply Term.Seq Term.Char ∧
      __eo_typeof y = Term.Apply Term.Seq Term.Char :=
  StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq x y
    Term.Char h

theorem eo_typeof_eq_args_ne_stuck (x y : Term)
    (h : __eo_typeof (mkEq x y) ≠ Term.Stuck) :
    __eo_typeof x ≠ Term.Stuck ∧ __eo_typeof y ≠ Term.Stuck :=
  RuleProofs.eo_typeof_eq_bool_operands_not_stuck _ _
    (RuleProofs.eo_typeof_eq_eq_bool_of_ne_stuck _ _ h)

theorem ne_stuck_of_typeof_ne_stuck {t : Term}
    (h : __eo_typeof t ≠ Term.Stuck) : t ≠ Term.Stuck := by
  rintro rfl
  exact h rfl

/-- The rules' conclusions equate two Boolean terms of the same value. -/
theorem eq_bool_and_true (M : SmtModel) (lhs rhs : Term)
    (hLhs : RuleProofs.eo_has_bool_type lhs)
    (hRhs : RuleProofs.eo_has_bool_type rhs)
    (hEval : __smtx_model_eval M (__eo_to_smt lhs) =
      __smtx_model_eval M (__eo_to_smt rhs)) :
    RuleProofs.eo_has_bool_type (mkEq lhs rhs) ∧
      eo_interprets M (mkEq lhs rhs) true :=
  RuleProofs.eo_eq_bool_type_and_interprets_of_eval_eq M lhs rhs
    (hLhs.trans hRhs.symm) (by rw [hLhs]; simp) hEval

end StrLeqConcatUnifySupport
