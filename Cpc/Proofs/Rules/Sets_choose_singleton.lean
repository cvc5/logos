module

public import Cpc.Proofs.RuleSupport.SetsBasicRewritesSupport
import all Cpc.Proofs.RuleSupport.SetsBasicRewritesSupport

open Eo
open SmtEval
open Smtm
open SetsBasicRewritesSupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

private theorem a1_trans_of_wfElem
    (a1 : Term)
    (hWf : __smtx_type_wf_component (__smtx_typeof (__eo_to_smt a1)) = true) :
    RuleProofs.eo_has_smt_translation a1 := by
  unfold RuleProofs.eo_has_smt_translation
  intro hNone
  rw [hNone] at hWf
  simp [__smtx_type_wf_component, __smtx_type_wf_rec, native_and] at hWf

/-- smt typeof of `set_singleton (to_smt a1)` is `Set A` where `A` is the smt
    typeof of `a1`. -/
private theorem singleton_smt_type
    (a1 : Term)
    (hWf : __smtx_type_wf_component (__smtx_typeof (__eo_to_smt a1)) = true) :
    __smtx_typeof (SmtTerm.set_singleton (__eo_to_smt a1)) =
      SmtType.Set (__smtx_typeof (__eo_to_smt a1)) := by
  have hSetWf :
      __smtx_type_wf (SmtType.Set (__smtx_typeof (__eo_to_smt a1))) = true :=
    type_wf_set_of_component (__smtx_typeof (__eo_to_smt a1)) hWf
  rw [smtx_typeof_set_singleton_term_eq]
  simp [__smtx_typeof_guard_wf, hSetWf, native_ite]

private theorem typed___eo_prog_sets_choose_singleton_impl
    (a1 : Term)
    (hWf : __smtx_type_wf_component (__smtx_typeof (__eo_to_smt a1)) = true) :
    RuleProofs.eo_has_bool_type (__eo_prog_sets_choose_singleton a1) := by
  have ha1Trans : RuleProofs.eo_has_smt_translation a1 := a1_trans_of_wfElem a1 hWf
  have ha1NS : a1 ≠ Term.Stuck :=
    RuleProofs.term_ne_stuck_of_has_smt_translation a1 ha1Trans
  let lhs := Term.Apply (Term.UOp UserOp.set_choose)
    (Term.Apply (Term.UOp UserOp.set_singleton) a1)
  let rhs := a1
  have hLhsTy :
      __smtx_typeof (__eo_to_smt lhs) = __smtx_typeof (__eo_to_smt a1) := by
    simp only [lhs, __eo_to_smt, TranslationProofs.typeof_set_choose_eq,
      singleton_smt_type a1 hWf, __eo_to_smt_set_elem_type]
  have hBoolEq :
      RuleProofs.eo_has_bool_type (Term.Apply (Term.Apply Term.eq lhs) rhs) :=
    RuleProofs.eo_has_bool_type_eq_of_same_smt_type lhs rhs
      (by rw [hLhsTy]) (by rw [hLhsTy]; exact ha1Trans)
  have hProg :
      __eo_prog_sets_choose_singleton a1 =
        Term.Apply (Term.Apply Term.eq lhs) rhs := by
    have hProgRaw :
        __eo_prog_sets_choose_singleton a1 =
          Term.Apply
            (Term.Apply Term.eq
              (Term.Apply (Term.UOp UserOp.set_choose)
                (Term.Apply (Term.UOp UserOp.set_singleton) a1)))
            a1 := by
      simp only [__eo_prog_sets_choose_singleton]
    simpa [lhs, rhs] using hProgRaw
  rw [hProg]; exact hBoolEq

private theorem facts___eo_prog_sets_choose_singleton_impl
    (M : SmtModel) (hM : model_wf M) (a1 : Term)
    (hWf : __smtx_type_wf_component (__smtx_typeof (__eo_to_smt a1)) = true) :
    eo_interprets M (__eo_prog_sets_choose_singleton a1) true := by
  have ha1Trans : RuleProofs.eo_has_smt_translation a1 := a1_trans_of_wfElem a1 hWf
  have ha1NS : a1 ≠ Term.Stuck :=
    RuleProofs.term_ne_stuck_of_has_smt_translation a1 ha1Trans
  let lhs := Term.Apply (Term.UOp UserOp.set_choose)
    (Term.Apply (Term.UOp UserOp.set_singleton) a1)
  let rhs := a1
  have hProg :
      __eo_prog_sets_choose_singleton a1 =
        Term.Apply (Term.Apply Term.eq lhs) rhs := by
    have hProgRaw :
        __eo_prog_sets_choose_singleton a1 =
          Term.Apply
            (Term.Apply Term.eq
              (Term.Apply (Term.UOp UserOp.set_choose)
                (Term.Apply (Term.UOp UserOp.set_singleton) a1)))
            a1 := by
      simp only [__eo_prog_sets_choose_singleton]
    simpa [lhs, rhs] using hProgRaw
  have hBoolEq :
      RuleProofs.eo_has_bool_type (Term.Apply (Term.Apply Term.eq lhs) rhs) := by
    simpa [hProg] using typed___eo_prog_sets_choose_singleton_impl a1 hWf
  have hEvalEq :
      __smtx_model_eval M (__eo_to_smt lhs) =
        __smtx_model_eval M (__eo_to_smt rhs) := by
    let v := __smtx_model_eval M (__eo_to_smt a1)
    let A := __smtx_typeof (__eo_to_smt a1)
    have hv : __smtx_typeof_value v = A :=
      smt_model_eval_preserves_type_of_non_none M hM _ ha1Trans
    have hEval : __smtx_model_eval M (SmtTerm.set_singleton (__eo_to_smt a1)) =
        .Set (.cons v (.Boolean true) (.default A (.Boolean false))) := by
      simp only [__smtx_model_eval, __smtx_model_eval_set_singleton, ← hv]
      rfl
    have hMem := SetsMemberSupport.set_choose_mem_of_ne_empty hM
      (singleton_smt_type a1 hWf) hEval (by simp)
    simpa [lhs, rhs, __eo_to_smt, __smtx_map_lookup, native_ite, native_veq, v,
      eq_comm] using hMem
  rw [hProg]
  exact RuleProofs.eo_interprets_eq_of_rel M lhs rhs hBoolEq <| by
    rw [hEvalEq]
    exact RuleProofs.smt_value_rel_refl (__smtx_model_eval M (__eo_to_smt rhs))

public theorem cmd_step_sets_choose_singleton_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.sets_choose_singleton args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.sets_choose_singleton args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.sets_choose_singleton args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.sets_choose_singleton args premises ≠
        Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil =>
      change Term.Stuck ≠ Term.Stuck at hProg
      exact False.elim (hProg rfl)
  | cons a1 args =>
      cases args with
      | nil =>
          cases premises with
          | nil =>
              have hWf :
                  __smtx_type_wf_component
                      (__smtx_typeof (__eo_to_smt a1)) = true := by
                have hMask :
                    __smtx_type_wf_component (__smtx_typeof (__eo_to_smt a1)) = true ∧ True := by
                  simpa [cmdTranslationOk] using hCmdTrans
                exact hMask.1
              have hProps :
                  StepRuleProperties M (premiseTermList s CIndexList.nil)
                    (__eo_prog_sets_choose_singleton a1) := by
                refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _
                  (typed___eo_prog_sets_choose_singleton_impl a1 hWf)⟩
                intro _hTrue
                exact facts___eo_prog_sets_choose_singleton_impl M hM a1 hWf
              change StepRuleProperties M []
                (__eo_prog_sets_choose_singleton a1)
              simpa [premiseTermList] using hProps
          | cons _ _ =>
              change Term.Stuck ≠ Term.Stuck at hProg
              exact False.elim (hProg rfl)
      | cons _ _ =>
          change Term.Stuck ≠ Term.Stuck at hProg
          exact False.elim (hProg rfl)
