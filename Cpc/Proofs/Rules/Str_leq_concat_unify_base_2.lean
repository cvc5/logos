module

public import Cpc.Proofs.RuleSupport.StrLeqConcatUnifySupport
import all Cpc.Proofs.RuleSupport.StrLeqConcatUnifySupport

open Eo
open SmtEval
open Smtm
open StrLeqConcatSupport
open StrLeqConcatNarySupport
open StrLeqConcatUnifySupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

private abbrev leqUnifyBase2Lhs (s t1 t2 : Term) : Term :=
  mkStrLeq s (mkConcat s (mkConcat t1 t2))

private abbrev leqUnifyBase2Conclusion (s t1 t2 : Term) : Term :=
  mkEq (leqUnifyBase2Lhs s t1 t2) (Term.Boolean true)

private theorem prog_str_leq_concat_unify_base_2_eq (s t1 t2 : Term)
    (hS : s ≠ Term.Stuck) (hT1 : t1 ≠ Term.Stuck) (hT2 : t2 ≠ Term.Stuck) :
    __eo_prog_str_leq_concat_unify_base_2 s t1 t2 =
      leqUnifyBase2Conclusion s t1 t2 := by
  simp only [__eo_prog_str_leq_concat_unify_base_2]

private theorem str_leq_concat_unify_base_2_bool_and_true
    (M : SmtModel) (hM : model_wf M) (s t1 t2 : Term)
    (hSTrans : RuleProofs.eo_has_smt_translation s)
    (hT1Trans : RuleProofs.eo_has_smt_translation t1)
    (hT2Trans : RuleProofs.eo_has_smt_translation t2)
    (hTy : __eo_typeof (leqUnifyBase2Conclusion s t1 t2) = Term.Bool) :
    RuleProofs.eo_has_bool_type (leqUnifyBase2Conclusion s t1 t2) ∧
      eo_interprets M (leqUnifyBase2Conclusion s t1 t2) true := by
  have hLhsNe :=
    (eo_typeof_eq_args_ne_stuck _ _ (by rw [hTy]; simp)).1
  rcases eo_typeof_str_leq_args _ _ hLhsNe with ⟨hSTy, hRightTy⟩
  rcases eo_typeof_concat_char_args _ _
      (eo_typeof_concat_char_args _ _ hRightTy).2 with ⟨hT1Ty, hT2Ty⟩
  have hSSmt := smtx_typeof_of_eo_seq_char s hSTrans hSTy
  have hTSmt := smtx_typeof_concat_char t1 t2
    (smtx_typeof_of_eo_seq_char t1 hT1Trans hT1Ty)
    (smtx_typeof_of_eo_seq_char t2 hT2Trans hT2Ty)
  rcases eval_seq_char M hM s hSSmt with ⟨vs, hSEval⟩
  rcases eval_seq_char M hM _ hTSmt with ⟨vt, hTEval⟩
  refine eq_bool_and_true M _ _
    (eo_has_bool_type_str_leq _ _ hSSmt
      (smtx_typeof_concat_char _ _ hSSmt hTSmt))
    RuleProofs.eo_has_bool_type_true ?_
  rw [eval_str_leq M _ _ _ _ hSEval (eval_concat M _ _ _ _ hSEval hTEval),
    native_str_leq_bool_append_self]
  exact (RuleProofs.model_eval_boolean_eq M true).symm

public theorem cmd_step_str_leq_concat_unify_base_2_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_leq_concat_unify_base_2 args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_leq_concat_unify_base_2 args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_leq_concat_unify_base_2 args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.str_leq_concat_unify_base_2 args premises ≠
        Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons a1 args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons a2 args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons a3 args =>
  cases args with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  cases premises with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
      have hArgsTrans :
          RuleProofs.eo_has_smt_translation a1 ∧
            RuleProofs.eo_has_smt_translation a2 ∧
              RuleProofs.eo_has_smt_translation a3 := by
        simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans
      rcases hArgsTrans with ⟨hA1Trans, hA2Trans, hA3Trans⟩
      have hProgEq := prog_str_leq_concat_unify_base_2_eq a1 a2 a3
        (RuleProofs.term_ne_stuck_of_has_smt_translation a1 hA1Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a2 hA2Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a3 hA3Trans)
      change __eo_typeof (__eo_prog_str_leq_concat_unify_base_2 a1 a2 a3) =
        Term.Bool at hResultTy
      change StepRuleProperties M _
        (__eo_prog_str_leq_concat_unify_base_2 a1 a2 a3)
      rw [hProgEq] at hResultTy ⊢
      have hFacts := str_leq_concat_unify_base_2_bool_and_true M hM a1 a2 a3
        hA1Trans hA2Trans hA3Trans hResultTy
      exact ⟨fun _ => hFacts.2,
        RuleProofs.eo_has_smt_translation_of_has_bool_type _ hFacts.1⟩
