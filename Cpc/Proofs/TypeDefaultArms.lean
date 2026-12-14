module

public import Cpc.SmtModel
import all Cpc.SmtModel

/-!
# Defaults of the types other than datatypes

What each type of the package says about `__smtx_type_default`: the generator
constructs a value exactly when the type is inhabited, and that value is typed
and canonical. Which types there are depends on the calculus, since the compiler
emits only the theories a calculus uses, so this file belongs to the package.
The recursion through datatypes does not depend on them and is in
`Proofs/StaticTyping.lean` and `Proofs/Canonical/TypeDefaultBasic.lean`, which
the packages share.

Each lemma is the step of an induction on the size of the type, so a type built
over others may use the claim for its components.
-/

public section

open SmtEval

-- A package whose types have no components uses neither induction hypothesis.
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Smtm

/-- The structural inhabitation check agrees with the default generator on a type that is
not a datatype, given that it does on smaller types. -/
theorem native_inhabited_type_iff_arm (T : SmtType)
    (hT : ∀ s dd, T ≠ SmtType.Datatype s dd)
    (ih : ∀ U : SmtType, sizeOf U < sizeOf T →
      (__smtx_inhabited_type U = true ↔ __smtx_type_default U ≠ SmtValue.NotValue)) :
    __smtx_inhabited_type T = true ↔ __smtx_type_default T ≠ SmtValue.NotValue := by
  cases T with
  | Datatype s dd => exact absurd rfl (hT s dd)
  | Map A B =>
      have hB := ih B (by simp +arith)
      clear ih hT
      by_cases h : __smtx_type_default B = SmtValue.NotValue <;>
        simp_all [__smtx_inhabited_type, __smtx_type_default, native_ite, native_veq]
  | _ => simp [__smtx_inhabited_type, __smtx_type_default]

/-- On a recursively well-formed type that is not a datatype, the default has the requested
type, given that it does on smaller types. -/
theorem type_default_typed_arm (T : SmtType)
    (hT : ∀ s dd, T ≠ SmtType.Datatype s dd)
    (ih : ∀ U : SmtType, sizeOf U < sizeOf T →
      __smtx_inhabited_type U = true → __smtx_type_wf_rec U = true →
      __smtx_typeof_value (__smtx_type_default U) = U)
    (hInh : __smtx_inhabited_type T = true)
    (hRec : __smtx_type_wf_rec T = true) :
    __smtx_typeof_value (__smtx_type_default T) = T := by
  cases T with
  | Datatype s dd => exact absurd rfl (hT s dd)
  | None => simp [__smtx_inhabited_type] at hInh
  | TypeRef s => simp [__smtx_inhabited_type] at hInh
  | DtcAppType A B => simp [__smtx_inhabited_type] at hInh
  | Char =>
      have hValid : native_char_valid native_nat_zero = true := by decide +kernel
      simp [__smtx_type_default, __smtx_typeof_value, native_ite, hValid]
  | Map A B =>
      have hB : __smtx_inhabited_type B = true ∧ __smtx_type_wf_rec B = true := by
        simp only [__smtx_type_wf_rec, native_and, Bool.and_eq_true] at hRec
        exact hRec.2
      have hBTy := ih B (by simp +arith) hB.1 hB.2
      have hne : __smtx_type_default B ≠ SmtValue.NotValue := by
        intro h
        rw [h] at hBTy
        simp only [__smtx_typeof_value] at hBTy
        subst hBTy
        simp [__smtx_inhabited_type] at hB
      simp [__smtx_type_default, native_ite, native_veq, hne, __smtx_typeof_value,
        __smtx_typeof_map_value, hBTy]
  | Set A =>
      simp [__smtx_type_default, __smtx_typeof_value, __smtx_typeof_map_value,
        __smtx_map_to_set_type]
  | _ =>
      simp [__smtx_type_default, __smtx_typeof_value, __smtx_typeof_seq_value,
        native_ite, native_and, native_nat_to_int, native_zleq, native_zeq,
        native_mod_total, native_int_to_nat]

/-- On a recursively well-formed type that is not a datatype, the default is canonical,
given that it is on smaller types and that defaults are typed. -/
theorem type_default_canonical_arm {uc : SmtUSortDom} (huc : usort_dom_wf uc) (T : SmtType)
    (hT : ∀ s dd, T ≠ SmtType.Datatype s dd)
    (hTyped : ∀ U : SmtType, __smtx_inhabited_type U = true → __smtx_type_wf_rec U = true →
      __smtx_typeof_value (__smtx_type_default U) = U)
    (ih : ∀ U : SmtType, sizeOf U < sizeOf T →
      __smtx_inhabited_type U = true → __smtx_type_wf_rec U = true →
      __smtx_value_canonical uc (__smtx_type_default U) = true)
    (hRec : __smtx_type_wf_rec T = true) :
    __smtx_value_canonical uc (__smtx_type_default T) = true := by
  cases T with
  | Datatype s dd => exact absurd rfl (hT s dd)
  | USort u =>
      simp [__smtx_type_default, __smtx_value_canonical, native_usort_mem, native_id_zero,
        (huc u).1]
  | Char =>
      have hValid : native_char_valid native_nat_zero = true := by decide +kernel
      simp [__smtx_type_default, __smtx_value_canonical, hValid]
  | RegLan =>
      simp [__smtx_type_default, __smtx_value_canonical, __smtx_re_canonical, native_re_none]
  | Map A B =>
      have hB : __smtx_inhabited_type B = true ∧ __smtx_type_wf_rec B = true := by
        simp only [__smtx_type_wf_rec, native_and, Bool.and_eq_true] at hRec
        exact hRec.2
      have hBCan := ih B (by simp +arith) hB.1 hB.2
      have hBTy := hTyped B hB.1 hB.2
      simp only [__smtx_type_default]
      by_cases hv : native_veq (__smtx_type_default B) SmtValue.NotValue = true
      · rw [native_ite, ite_eq_left hv]
        simp [__smtx_value_canonical]
      · rw [native_ite, ite_eq_right hv]
        simp [__smtx_value_canonical, __smtx_map_canonical, __smtx_map_default_canonical,
          hBTy, hBCan, native_ite, native_veq, native_and]
  | Set A =>
      simp [__smtx_type_default, __smtx_value_canonical, __smtx_map_canonical,
        __smtx_map_default_canonical, __smtx_map_get_default, native_and, native_veq,
        native_ite, __smtx_typeof_value]
  | _ =>
      simp [__smtx_type_default, __smtx_value_canonical, __smtx_seq_canonical,
        native_nat_to_int, native_and, native_zleq, native_zeq, native_mod_total,
        native_int_to_nat, native_ite]

end Smtm
