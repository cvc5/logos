module

public import CpcMini.SmtModel
import all CpcMini.SmtModel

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
  | _ =>
      simp [__smtx_type_default, __smtx_value_canonical, __smtx_seq_canonical,
        native_nat_to_int, native_and, native_zleq, native_zeq, native_mod_total,
        native_int_to_nat, native_ite]

end Smtm
