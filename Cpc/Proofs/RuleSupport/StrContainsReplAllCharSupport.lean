module

public import Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
import all Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
public import Cpc.Proofs.RuleSupport.StrReplaceAllSupport
import all Cpc.Proofs.RuleSupport.StrReplaceAllSupport

public section

open Eo
open SmtEval
open Smtm
open StrEqReplSupport
open StrContainsReplCharSupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

/-!
Support for the `str_contains_repl_all_char` rules. Replacing every occurrence
of a one-element pattern leaves only the occurrences that the replacement
brings in, so the result contains the pattern exactly when the source and the
replacement both do.
-/

namespace StrContainsReplAllCharSupport

/-! ## One-element patterns on native sequences -/

private theorem replace_all_singleton_cons_self
    (p : SmtValue) (repl xs : List SmtValue) :
    native_seq_replace_all (p :: xs) [p] repl =
      repl ++ native_seq_replace_all xs [p] repl := by
  have hBounds := StrReplaceAllSupport.native_seq_indexof_zero_le_of_prefix_at
    (p :: xs) [p] 0 (by simp) (by simp [native_seq_prefix_eq, native_veq])
  have hIdx : native_seq_indexof (p :: xs) [p] 0 = 0 :=
    Int.le_antisymm hBounds.2 hBounds.1
  rw [StrReplaceAllSupport.replace_all_step [p] repl (p :: xs) (by simp)
    hBounds.1, hIdx]
  simp

private theorem replace_all_singleton_cons_ne
    (p x : SmtValue) (repl xs : List SmtValue) (h : p ≠ x) :
    native_seq_replace_all (x :: xs) [p] repl =
      x :: native_seq_replace_all xs [p] repl :=
  StrReplaceAllSupport.replace_all_cons_of_not_prefix [p] repl x xs (by simp)
    (by simp [native_seq_prefix_eq, native_veq, h])

private theorem replace_all_singleton_nil
    (p : SmtValue) (repl : List SmtValue) :
    native_seq_replace_all [] [p] repl = [] :=
  StrReplaceAllSupport.replace_all_eq_self_of_indexof_neg [p] repl [] (by
    rw [native_seq_indexof_eq_rec]
    simp)

theorem mem_replace_all_singleton_iff
    (p : SmtValue) (repl xs : List SmtValue) :
    p ∈ native_seq_replace_all xs [p] repl ↔ p ∈ xs ∧ p ∈ repl := by
  induction xs with
  | nil => simp [replace_all_singleton_nil]
  | cons x xs ih =>
      by_cases h : p = x
      · subst x
        rw [replace_all_singleton_cons_self, List.mem_append, ih]
        simp only [List.mem_cons, true_or, true_and]
        exact ⟨fun h => h.elim id And.right, Or.inl⟩
      · rw [replace_all_singleton_cons_ne p x repl xs h]
        simp [h, ih]

theorem native_seq_contains_replace_all_char
    (xs pat repl : List SmtValue) (hLen : pat.length = 1) :
    native_seq_contains (native_seq_replace_all xs pat repl) pat =
      (native_seq_contains xs pat && native_seq_contains repl pat) := by
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hLen
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, native_seq_contains_singleton_iff_mem,
    native_seq_contains_singleton_iff_mem,
    native_seq_contains_singleton_iff_mem]
  exact mem_replace_all_singleton_iff p repl xs

/-! ## Terms of the rules -/

abbrev lengthPremise (y : Term) : Term :=
  Term.Apply (Term.Apply Term.eq (Term.Apply Term.str_len y)) (Term.Numeral 1)

abbrev containsTerm (x y : Term) : Term :=
  Term.Apply (Term.Apply Term.str_contains x) y

abbrev replaceAllTerm (x y z : Term) : Term :=
  Term.Apply (Term.Apply (Term.Apply Term.str_replace_all x) y) z

/-- The left side of both rules. -/
abbrev containsReplAllTerm (x y z : Term) : Term :=
  containsTerm (replaceAllTerm x y z) y

/-- If the left side has a type, then its arguments are sequences of the same
type. -/
theorem smt_types_of_contains_repl_all_type_ne_stuck (x y z : Term)
    (hXTrans : RuleProofs.eo_has_smt_translation x)
    (hYTrans : RuleProofs.eo_has_smt_translation y)
    (hZTrans : RuleProofs.eo_has_smt_translation z)
    (hNe : __eo_typeof (containsReplAllTerm x y z) ≠ Term.Stuck) :
    ∃ T,
      __smtx_typeof (__eo_to_smt x) = SmtType.Seq T ∧
      __smtx_typeof (__eo_to_smt y) = SmtType.Seq T ∧
      __smtx_typeof (__eo_to_smt z) = SmtType.Seq T := by
  rcases eo_typeof_str_contains_args_of_ne_stuck
      (__eo_typeof (replaceAllTerm x y z)) (__eo_typeof y) hNe with
    ⟨U, hValueTy, _⟩
  have hValueNe : __eo_typeof (replaceAllTerm x y z) ≠ Term.Stuck := by
    rw [hValueTy]
    simp
  rcases eo_typeof_str_replace_args_of_ne_stuck
      (__eo_typeof x) (__eo_typeof y) (__eo_typeof z) hValueNe with
    ⟨T, hXTy, hYTy, hZTy⟩
  exact ⟨__eo_to_smt_type T, smtx_typeof_of_eo_seq x T hXTrans hXTy,
    smtx_typeof_of_eo_seq y T hYTrans hYTy,
    smtx_typeof_of_eo_seq z T hZTrans hZTy⟩

theorem eo_has_bool_type_contains (x y : Term) (T : SmtType)
    (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hY : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T) :
    RuleProofs.eo_has_bool_type (containsTerm x y) := by
  change __smtx_typeof
      (SmtTerm.str_contains (__eo_to_smt x) (__eo_to_smt y)) = SmtType.Bool
  rw [typeof_str_contains_eq]
  simp [hX, hY, __smtx_typeof_seq_op_2_ret, native_ite, native_Teq]

theorem eo_has_bool_type_contains_repl_all (x y z : Term) (T : SmtType)
    (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hY : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hZ : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T) :
    RuleProofs.eo_has_bool_type (containsReplAllTerm x y z) := by
  refine eo_has_bool_type_contains (replaceAllTerm x y z) y T ?_ hY
  change __smtx_typeof
      (SmtTerm.str_replace_all (__eo_to_smt x) (__eo_to_smt y)
        (__eo_to_smt z)) = SmtType.Seq T
  rw [typeof_str_replace_all_eq]
  simp [hX, hY, hZ, __smtx_typeof_seq_op_3, native_ite, native_Teq]

private theorem eval_seq (M : SmtModel) (hM : model_wf M) (x : Term)
    (T : SmtType) (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T) :
    ∃ sx, __smtx_model_eval M (__eo_to_smt x) = SmtValue.Seq sx :=
  seq_value_canonical (by
    simpa [hX] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt x) (by
        unfold term_has_non_none_type
        rw [hX]
        simp))

theorem smtx_eval_contains (M : SmtModel) (x y : Term) (sx sy : SmtSeq)
    (hX : __smtx_model_eval M (__eo_to_smt x) = SmtValue.Seq sx)
    (hY : __smtx_model_eval M (__eo_to_smt y) = SmtValue.Seq sy) :
    __smtx_model_eval M (__eo_to_smt (containsTerm x y)) =
      SmtValue.Boolean
        (native_seq_contains (native_unpack_seq sx) (native_unpack_seq sy)) := by
  change __smtx_model_eval M
      (SmtTerm.str_contains (__eo_to_smt x) (__eo_to_smt y)) = _
  rw [smtx_eval_str_contains_term_eq, hX, hY]
  rfl

/-- If `y` has length one, then the left side is true exactly when `x` and `z`
both contain `y`. -/
theorem smtx_eval_contains_repl_all (M : SmtModel) (hM : model_wf M)
    (x y z : Term) (T : SmtType)
    (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hY : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hZ : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T)
    (hPrem : eo_interprets M (lengthPremise y) true) :
    ∃ bx bz,
      __smtx_model_eval M (__eo_to_smt (containsTerm x y)) =
          SmtValue.Boolean bx ∧
        __smtx_model_eval M (__eo_to_smt (containsTerm z y)) =
          SmtValue.Boolean bz ∧
        __smtx_model_eval M (__eo_to_smt (containsReplAllTerm x y z)) =
          SmtValue.Boolean (bx && bz) := by
  rcases eval_seq M hM x T hX with ⟨sx, hXEval⟩
  rcases eval_seq M hM y T hY with ⟨sy, hYEval⟩
  rcases eval_seq M hM z T hZ with ⟨sz, hZEval⟩
  have hLen : (native_unpack_seq sy).length = 1 := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hPrem
    cases hPrem with
    | intro_true _ hEval =>
        change __smtx_model_eval M
            (SmtTerm.eq (SmtTerm.str_len (__eo_to_smt y))
              (SmtTerm.Numeral 1)) =
          SmtValue.Boolean true at hEval
        rw [smtx_eval_eq_term_eq, smtx_eval_str_len_term_eq, hYEval,
          model_eval_numeral_eq] at hEval
        have hLenInt :
            (Int.ofNat (native_unpack_seq sy).length : Int) = 1 := by
          simpa [__smtx_model_eval_str_len, __smtx_model_eval_eq,
            native_veq, native_seq_len] using hEval
        change Int.ofNat (native_unpack_seq sy).length = Int.ofNat 1 at hLenInt
        exact Int.ofNat.inj hLenInt
  refine ⟨_, _, smtx_eval_contains M x y sx sy hXEval hYEval,
    smtx_eval_contains M z y sz sy hZEval hYEval, ?_⟩
  have hValueEval :
      __smtx_model_eval M (__eo_to_smt (replaceAllTerm x y z)) =
        SmtValue.Seq
          (native_pack_seq (__smtx_elem_typeof_seq_value sx)
            (native_seq_replace_all (native_unpack_seq sx)
              (native_unpack_seq sy) (native_unpack_seq sz))) := by
    change __smtx_model_eval M
        (SmtTerm.str_replace_all (__eo_to_smt x) (__eo_to_smt y)
          (__eo_to_smt z)) = _
    rw [__smtx_model_eval.eq_def]
    simp only [hXEval, hYEval, hZEval]
    rfl
  rw [smtx_eval_contains M _ y _ sy hValueEval hYEval,
    Smtm.native_unpack_pack_seq,
    native_seq_contains_replace_all_char _ _ _ hLen]

end StrContainsReplAllCharSupport
