module

public import Cpc.Proofs.RuleSupport.StrLeqConcatUnifySupport
import all Cpc.Proofs.RuleSupport.StrLeqConcatUnifySupport
public import Cpc.Proofs.RuleSupport.StringSupport
import all Cpc.Proofs.RuleSupport.StringSupport

open Eo
open SmtEval
open Smtm
open StrLeqConcatSupport
open StrLeqConcatNarySupport
open StrLeqConcatUnifySupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

private abbrev leqTotalRhs (s t : Term) : Term :=
  Term.Apply (Term.Apply Term.or (mkEq s t))
    (Term.Apply
      (Term.Apply Term.or (Term.Apply Term.not (mkStrLeq t s)))
      (Term.Boolean false))

private abbrev leqTotalConclusion (s t : Term) : Term :=
  mkEq (mkStrLeq s t) (leqTotalRhs s t)

private theorem prog_str_leq_total_eq (s t : Term)
    (hS : s ≠ Term.Stuck) (hT : t ≠ Term.Stuck) :
    __eo_prog_str_leq_total s t = leqTotalConclusion s t := by
  simp only [__eo_prog_str_leq_total]

private theorem str_leq_total_bool_and_true
    (M : SmtModel) (hM : model_wf M) (s t : Term)
    (hSTrans : RuleProofs.eo_has_smt_translation s)
    (hTTrans : RuleProofs.eo_has_smt_translation t)
    (hTy : __eo_typeof (leqTotalConclusion s t) = Term.Bool) :
    RuleProofs.eo_has_bool_type (leqTotalConclusion s t) ∧
      eo_interprets M (leqTotalConclusion s t) true := by
  have hLhsNe :=
    (eo_typeof_eq_args_ne_stuck _ _ (by rw [hTy]; simp)).1
  rcases eo_typeof_str_leq_args _ _ hLhsNe with ⟨hSTy, hTTy⟩
  have hSSmt := smtx_typeof_of_eo_seq_char s hSTrans hSTy
  have hTSmt := smtx_typeof_of_eo_seq_char t hTTrans hTTy
  rcases eval_seq_char M hM s hSSmt with ⟨vs, hSEval⟩
  rcases eval_seq_char M hM t hTSmt with ⟨vt, hTEval⟩
  have hRhsBool : RuleProofs.eo_has_bool_type (leqTotalRhs s t) :=
    RuleProofs.eo_has_bool_type_or_of_bool_args _ _
      (eo_has_bool_type_str_eq s t hSSmt hTSmt)
      (RuleProofs.eo_has_bool_type_or_of_bool_args _ _
        (RuleProofs.eo_has_bool_type_not_of_bool_arg _
          (eo_has_bool_type_str_leq t s hTSmt hSSmt))
        RuleProofs.eo_has_bool_type_false)
  refine eq_bool_and_true M _ _ (eo_has_bool_type_str_leq s t hSSmt hTSmt)
    hRhsBool ?_
  rw [eval_str_leq M s t vs vt hSEval hTEval]
  change _ = __smtx_model_eval M
    (SmtTerm.or (__eo_to_smt (mkEq s t))
      (SmtTerm.or (SmtTerm.not (__eo_to_smt (mkStrLeq t s)))
        (SmtTerm.Boolean false)))
  rw [smtx_eval_or_term_eq, smtx_eval_or_term_eq, smtx_eval_not_term_eq,
    eval_str_eq M s t vs vt hSEval hTEval,
    eval_str_leq M t s vt vs hTEval hSEval,
    RuleProofs.model_eval_boolean_eq, native_str_leq_bool_total vs vt]
  simp [__smtx_model_eval_or, __smtx_model_eval_not, SmtEval.native_or,
    SmtEval.native_not]

public theorem cmd_step_str_leq_total_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_leq_total args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_leq_total args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_leq_total args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.str_leq_total args premises ≠
        Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons a1 args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons a2 args =>
  cases args with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  cases premises with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
      have hArgsTrans :
          RuleProofs.eo_has_smt_translation a1 ∧
            RuleProofs.eo_has_smt_translation a2 := by
        simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans
      rcases hArgsTrans with ⟨hA1Trans, hA2Trans⟩
      have hProgEq := prog_str_leq_total_eq a1 a2
        (RuleProofs.term_ne_stuck_of_has_smt_translation a1 hA1Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a2 hA2Trans)
      change __eo_typeof (__eo_prog_str_leq_total a1 a2) =
        Term.Bool at hResultTy
      change StepRuleProperties M _ (__eo_prog_str_leq_total a1 a2)
      rw [hProgEq] at hResultTy ⊢
      have hFacts := str_leq_total_bool_and_true M hM a1 a2
        hA1Trans hA2Trans hResultTy
      exact ⟨fun _ => hFacts.2,
        RuleProofs.eo_has_smt_translation_of_has_bool_type _ hFacts.1⟩
