module

public import Cpc.Proofs.RuleSupport.CoreSupport
import all Cpc.Proofs.RuleSupport.CoreSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

private abbrev modZeroNumLhs (t1 : Term) : Term :=
  Term.Apply (Term.Apply Term.mod_total (Term.Numeral 0)) t1

private theorem prog_arith_int_mod_total_zero_num_eq
    (t1 : Term) (hT1NotStuck : t1 ≠ Term.Stuck) :
    __eo_prog_arith_int_mod_total_zero_num t1 =
      Term.Apply (Term.Apply Term.eq (modZeroNumLhs t1)) (Term.Numeral 0) := by
  simp only [__eo_prog_arith_int_mod_total_zero_num]

private theorem typeof_arg_of_prog_arith_int_mod_total_zero_num_bool
    (t1 : Term) (hT1NotStuck : t1 ≠ Term.Stuck)
    (h : __eo_typeof (__eo_prog_arith_int_mod_total_zero_num t1) = Term.Bool) :
    __eo_typeof t1 = Term.Int := by
  rw [prog_arith_int_mod_total_zero_num_eq t1 hT1NotStuck] at h
  change __eo_typeof_eq
      (__eo_typeof_div (__eo_typeof (Term.Numeral 0)) (__eo_typeof t1))
      (__eo_typeof (Term.Numeral 0)) = Term.Bool at h
  have hNe := (RuleProofs.eo_typeof_eq_bool_operands_not_stuck _ _ h).1
  -- Only the `Int, Int` arm avoids `Stuck`.
  unfold __eo_typeof_div at hNe
  split at hNe
  next hT1 => exact hT1
  next => contradiction

private theorem smt_typeof_numeral_zero :
    __smtx_typeof (__eo_to_smt (Term.Numeral 0)) = SmtType.Int := by
  change __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int
  rw [typeof_numeral_eq]

private theorem arith_int_mod_total_zero_num_bool_and_true
    (M : SmtModel) (hM : model_wf M) (t1 : Term)
    (hSmtT1 : __smtx_typeof (__eo_to_smt t1) = SmtType.Int) :
    RuleProofs.eo_has_bool_type
        (Term.Apply (Term.Apply Term.eq (modZeroNumLhs t1)) (Term.Numeral 0)) ∧
      eo_interprets M
        (Term.Apply (Term.Apply Term.eq (modZeroNumLhs t1)) (Term.Numeral 0))
        true := by
  have hLhsTy :
      __smtx_typeof (__eo_to_smt (modZeroNumLhs t1)) = SmtType.Int := by
    change __smtx_typeof
        (SmtTerm.mod_total (__eo_to_smt (Term.Numeral 0)) (__eo_to_smt t1)) =
      SmtType.Int
    rw [typeof_mod_total_eq]
    simp [native_ite, native_Teq, hSmtT1, smt_typeof_numeral_zero]
  have hEvalT1Ty :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt t1)) = SmtType.Int :=
    smt_model_eval_preserves_type M hM (__eo_to_smt t1) SmtType.Int hSmtT1
      (by simp) type_inhabited_int
  rcases int_value_canonical hEvalT1Ty with ⟨n, hEvalT1⟩
  have hEval0 :
      __smtx_model_eval M (__eo_to_smt (Term.Numeral 0)) = SmtValue.Numeral 0 := by
    change __smtx_model_eval M (SmtTerm.Numeral 0) = SmtValue.Numeral 0
    rw [model_eval_numeral_eq]
  refine RuleProofs.eo_eq_bool_type_and_interprets_of_eval_eq M _ _
    (hLhsTy.trans smt_typeof_numeral_zero.symm) (by rw [hLhsTy]; simp) ?_
  change __smtx_model_eval M
      (SmtTerm.mod_total (__eo_to_smt (Term.Numeral 0)) (__eo_to_smt t1)) = _
  rw [model_eval_mod_total_eq, hEvalT1, hEval0]
  simp [__smtx_model_eval_mod_total, SmtEval.native_mod_total]

public theorem cmd_step_arith_int_mod_total_zero_num_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.arith_int_mod_total_zero_num args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.arith_int_mod_total_zero_num args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.arith_int_mod_total_zero_num args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.arith_int_mod_total_zero_num args premises ≠
        Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons a1 args =>
      cases args with
      | cons _ _ => exact absurd rfl hProg
      | nil =>
          cases premises with
          | cons _ _ => exact absurd rfl hProg
          | nil =>
              have hA1Trans : RuleProofs.eo_has_smt_translation a1 := by
                simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans
              have hA1Ne :=
                RuleProofs.term_ne_stuck_of_has_smt_translation a1 hA1Trans
              change __eo_typeof
                  (__eo_prog_arith_int_mod_total_zero_num a1) = Term.Bool at hResultTy
              have hA1Ty :=
                typeof_arg_of_prog_arith_int_mod_total_zero_num_bool a1 hA1Ne
                  hResultTy
              have hA1Smt : __smtx_typeof (__eo_to_smt a1) = SmtType.Int :=
                TranslationProofs.eo_to_smt_well_typed_and_typeof_implies_smt_type
                  a1 Term.Int (__eo_to_smt a1) rfl hA1Trans hA1Ty
              change StepRuleProperties M _
                (__eo_prog_arith_int_mod_total_zero_num a1)
              rw [prog_arith_int_mod_total_zero_num_eq a1 hA1Ne]
              have hFacts :=
                arith_int_mod_total_zero_num_bool_and_true M hM a1 hA1Smt
              exact ⟨fun _ => hFacts.2,
                RuleProofs.eo_has_smt_translation_of_has_bool_type _ hFacts.1⟩
