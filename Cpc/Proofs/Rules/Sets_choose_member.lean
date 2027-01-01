module

public import Cpc.Proofs.RuleSupport.Support
import all Cpc.Proofs.RuleSupport.Support

public import Cpc.Proofs.RuleSupport.SetsMemberSupport
import all Cpc.Proofs.RuleSupport.SetsMemberSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

private theorem choose_member_properties
    (M : SmtModel) (hM : model_wf M) (a : Term)
    (hTrans : RuleProofs.eo_has_smt_translation
      (Term.Apply (Term.UOp UserOp.set_choose) a)) :
    StepRuleProperties M []
      (__eo_prog_sets_choose_member (Term.Apply (Term.UOp UserOp.set_choose) a)) := by
  obtain ⟨A, hSetTy, hChooseTy⟩ :=
    TranslationProofs.set_choose_arg_of_non_none (s := __eo_to_smt a) hTrans
  have haTrans : RuleProofs.eo_has_smt_translation a := by
    simp [RuleProofs.eo_has_smt_translation, hSetTy]
  have hEmptyTy : __smtx_typeof (SmtTerm.set_empty A) = SmtType.Set A := by
    have hw := smt_term_set_type_wf_of_non_none _ haTrans hSetTy
    simp [smtx_typeof_set_empty_term_eq, __smtx_typeof_guard_wf, hw, native_ite]
  have hMatch : __eo_to_smt_type (__eo_typeof a) = SmtType.Set A :=
    (TranslationProofs.eo_to_smt_typeof_matches_translation a haTrans).symm.trans hSetTy
  -- logos builds the empty set of `a`'s type strictly (__eo_mk_uop1), which
  -- is the plain operator as that type is not stuck (simp's discharger uses
  -- this fact)
  have hTyNS : __eo_typeof a ≠ Term.Stuck := by
    intro h; rw [h] at hMatch; simp [__eo_to_smt_type] at hMatch
  let P := __eo_prog_sets_choose_member (Term.Apply (Term.UOp UserOp.set_choose) a)
  have hP : __eo_to_smt P =
      SmtTerm.or (SmtTerm.eq (__eo_to_smt a) (SmtTerm.set_empty A))
        (SmtTerm.or
          (SmtTerm.set_member
            (__eo_to_smt_set_choose (__eo_to_smt a)) (__eo_to_smt a))
          (SmtTerm.Boolean false)) := by
    simp [P, __eo_prog_sets_choose_member, __eo_mk_apply, __eo_mk_uop1,
      __eo_to_smt, hMatch, __eo_to_smt_set_empty]
  have hBool : RuleProofs.eo_has_bool_type P := by
    unfold RuleProofs.eo_has_bool_type
    rw [hP]
    have hMember : __smtx_typeof
        (SmtTerm.set_member
          (__eo_to_smt_set_choose (__eo_to_smt a)) (__eo_to_smt a)) =
        SmtType.Bool := by
      change __smtx_typeof_set_member
        (__smtx_typeof (__eo_to_smt_set_choose (__eo_to_smt a)))
        (__smtx_typeof (__eo_to_smt a)) = SmtType.Bool
      rw [hChooseTy, hSetTy]
      simp [__smtx_typeof_set_member, native_ite, native_Teq]
    simp only [typeof_or_eq, typeof_eq_eq, RuleProofs.typeof_boolean_eq, hSetTy, hEmptyTy, hMember]
    simp [__smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq]
  refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type P hBool⟩
  intro _
  apply smt_interprets.intro_true M _ hBool
  rw [hP]
  have hValTy : __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt a)) =
      SmtType.Set A := by
    simpa [hSetTy] using smt_model_eval_preserves_type_of_non_none M hM
      (__eo_to_smt a) haTrans
  rcases set_value_canonical hValTy with ⟨m, hm⟩
  rw [smtx_eval_or_term_eq, smtx_eval_eq_term_eq, smtx_eval_or_term_eq]
  simp only [__smtx_model_eval, hm, __smtx_model_eval_set_member, __smtx_map_select]
  by_cases hEmpty : m = SmtMap.default A (SmtValue.Boolean false)
  · simp [hEmpty, __smtx_map_lookup, __smtx_model_eval_eq, native_veq,
      __smtx_model_eval_or, native_or]
  · rw [SetsMemberSupport.set_choose_mem_of_ne_empty hM hSetTy hm hEmpty]
    simp [__smtx_model_eval_eq, native_veq, hEmpty, __smtx_model_eval_or, native_or]

public theorem cmd_step_sets_choose_member_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.sets_choose_member args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.sets_choose_member args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.sets_choose_member args premises) :=
by
  intro hCmdTrans _ hResultTy
  have hProg := term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons x args =>
    cases args with
    | cons _ _ => exact False.elim (hProg rfl)
    | nil =>
      cases premises with
      | cons _ _ => exact False.elim (hProg rfl)
      | nil =>
        have hTrans : RuleProofs.eo_has_smt_translation x := by
          simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans
        change __eo_prog_sets_choose_member x ≠ Term.Stuck at hProg
        -- The program is stuck unless `x` is `set_choose a`.
        unfold __eo_prog_sets_choose_member at hProg
        split at hProg
        · exact choose_member_properties M hM _ hTrans
        · exact absurd rfl hProg
