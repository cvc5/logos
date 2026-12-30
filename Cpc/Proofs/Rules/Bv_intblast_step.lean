module

public import Cpc.Proofs.RuleSupport.BvIntblastSupport
import all Cpc.Proofs.RuleSupport.BvIntblastSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

/-!
The rule `bv_intblast_step` proves `(= a b)` when `b` is
`__bv_mk_intblast_step a`. It is sound since int-blasting does not change the
value of a term (`BvIntblastSupport.step_valid`).
-/

private theorem bv_intblast_step_shape
    (A : Term)
    (h : __eo_prog_bv_intblast_step A ≠ Term.Stuck) :
    ∃ lhs rhs,
      A = Term.Apply (Term.Apply (Term.UOp UserOp.eq) lhs) rhs := by
  unfold __eo_prog_bv_intblast_step at h
  split at h
  · exact ⟨_, _, rfl⟩
  · exact absurd rfl h

/-- The arm of `__eo_prog_bv_intblast_step` that applies the rule. -/
private theorem prog_bv_intblast_step_main_eq (F F2 : Term) :
    __eo_prog_bv_intblast_step (Term.Apply (Term.Apply (Term.UOp UserOp.eq) F) F2) =
      __eo_requires (__bv_mk_intblast_step F) F2
        (Term.Apply (Term.Apply (Term.UOp UserOp.eq) F) F2) := by
  simp only [__eo_prog_bv_intblast_step]

public theorem cmd_step_bv_intblast_step_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.bv_intblast_step args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.bv_intblast_step args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.bv_intblast_step args premises) :=
by
  intro hCmdTrans _hPremBool hResultTy
  have hProgNe :
      __eo_cmd_step_proven s CRule.bv_intblast_step args premises ≠ Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil =>
      change Term.Stuck ≠ Term.Stuck at hProgNe
      exact False.elim (hProgNe rfl)
  | cons A argsTail =>
      cases argsTail with
      | cons A2 argsRest =>
          change Term.Stuck ≠ Term.Stuck at hProgNe
          exact False.elim (hProgNe rfl)
      | nil =>
          cases premises with
          | cons n rest =>
              change Term.Stuck ≠ Term.Stuck at hProgNe
              exact False.elim (hProgNe rfl)
          | nil =>
              have hATrans : RuleProofs.eo_has_smt_translation A := by
                simpa [RuleProofs.eo_has_smt_translation,
                  eoHasSmtTranslation, cmdTranslationOk,
                  cArgListTranslationOk] using hCmdTrans.args.1
              change StepRuleProperties M [] (__eo_prog_bv_intblast_step A)
              change __eo_typeof (__eo_prog_bv_intblast_step A) = Term.Bool at hResultTy
              have hProgNe' : __eo_prog_bv_intblast_step A ≠ Term.Stuck := by
                exact hProgNe
              rcases bv_intblast_step_shape A hProgNe' with ⟨lhs, rhs, hShape⟩
              subst A
              let blasted := __bv_mk_intblast_step lhs
              let orig := Term.Apply (Term.Apply (Term.UOp UserOp.eq) lhs) rhs
              have hReqNe : __eo_requires blasted rhs orig ≠ Term.Stuck := by
                simpa [__eo_prog_bv_intblast_step, blasted, orig] using hProgNe'
              have hBlastedEq : blasted = rhs :=
                support_eo_requires_cond_eq_of_non_stuck hReqNe
              have hBlastedNe : blasted ≠ Term.Stuck :=
                eo_requires_cond_ne_stuck hReqNe
              have hRhsNe : rhs ≠ Term.Stuck := by
                rw [← hBlastedEq]
                exact hBlastedNe
              have hProgEq :
                  __eo_prog_bv_intblast_step
                      (Term.Apply (Term.Apply (Term.UOp UserOp.eq) lhs) rhs) =
                    orig := by
                rw [prog_bv_intblast_step_main_eq]
                change __eo_requires blasted rhs orig = orig
                simp [__eo_requires, hBlastedEq, hRhsNe, native_ite,
                  native_teq, native_not, SmtEval.native_not]
              have hOrigTy : __eo_typeof orig = Term.Bool := by
                simpa [hProgEq, orig] using hResultTy
              have hOrigBool : RuleProofs.eo_has_bool_type orig :=
                RuleProofs.eo_typeof_bool_implies_has_bool_type
                  orig hATrans hOrigTy
              rcases
                  RuleProofs.eo_eq_operands_same_smt_type_of_has_bool_type
                    lhs rhs hOrigBool with
                ⟨hSameTy, hLhsNN⟩
              have hRhsTrans : RuleProofs.eo_has_smt_translation rhs := by
                unfold RuleProofs.eo_has_smt_translation
                rw [← hSameTy]
                exact hLhsNN
              have hValid : BvToBoolSupport.EqValid lhs rhs := by
                rw [← hBlastedEq] at hRhsTrans ⊢
                exact BvIntblastSupport.step_valid lhs hLhsNN hRhsTrans
              exact
                { facts_of_true := by
                    intro _premisesTrue
                    rw [hProgEq]
                    exact hValid.2 M hM
                  has_smt_translation := by
                    rw [hProgEq]
                    exact
                      RuleProofs.eo_has_smt_translation_of_has_bool_type
                        orig hOrigBool }
