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

private abbrev leqUnifyLhs (s t1 t2 r1 r2 : Term) : Term :=
  mkStrLeq (mkConcat s (mkConcat t1 t2)) (mkConcat s (mkConcat r1 r2))

private abbrev leqUnifyRhs (t1 t2 r1 r2 : Term) : Term :=
  mkStrLeq (__str_nary_elim (mkConcat t1 t2))
    (__str_nary_elim (mkConcat r1 r2))

private abbrev leqUnifyConclusion (s t1 t2 r1 r2 : Term) : Term :=
  mkEq (leqUnifyLhs s t1 t2 r1 r2) (leqUnifyRhs t1 t2 r1 r2)

private theorem prog_str_leq_concat_unify_eq (s t1 t2 r1 r2 : Term)
    (hS : s ≠ Term.Stuck) (hT1 : t1 ≠ Term.Stuck) (hT2 : t2 ≠ Term.Stuck)
    (hR1 : r1 ≠ Term.Stuck) (hR2 : r2 ≠ Term.Stuck)
    (hProg : __eo_prog_str_leq_concat_unify s t1 t2 r1 r2 ≠ Term.Stuck) :
    __eo_prog_str_leq_concat_unify s t1 t2 r1 r2 =
      leqUnifyConclusion s t1 t2 r1 r2 := by
  have hRaw :
      __eo_prog_str_leq_concat_unify s t1 t2 r1 r2 =
        __eo_mk_apply
          (Term.Apply (Term.UOp UserOp.eq) (leqUnifyLhs s t1 t2 r1 r2))
          (__eo_mk_apply
            (__eo_mk_apply (Term.UOp UserOp.str_leq)
              (__str_nary_elim (mkConcat t1 t2)))
            (__str_nary_elim (mkConcat r1 r2))) := by
    simp only [__eo_prog_str_leq_concat_unify]
  rw [hRaw] at hProg ⊢
  have hRhsNe := eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hProg
  have hRhsFunNe := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hRhsNe
  rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hProg,
    eo_mk_apply_eq_apply_of_ne_stuck _ _ hRhsNe,
    eo_mk_apply_eq_apply_of_ne_stuck _ _ hRhsFunNe]

private theorem str_leq_concat_unify_bool_and_true
    (M : SmtModel) (hM : model_wf M) (s t1 t2 r1 r2 : Term)
    (hSTrans : RuleProofs.eo_has_smt_translation s)
    (hT1Trans : RuleProofs.eo_has_smt_translation t1)
    (hT2Trans : RuleProofs.eo_has_smt_translation t2)
    (hR1Trans : RuleProofs.eo_has_smt_translation r1)
    (hR2Trans : RuleProofs.eo_has_smt_translation r2)
    (hTy : __eo_typeof (leqUnifyConclusion s t1 t2 r1 r2) = Term.Bool) :
    RuleProofs.eo_has_bool_type (leqUnifyConclusion s t1 t2 r1 r2) ∧
      eo_interprets M (leqUnifyConclusion s t1 t2 r1 r2) true := by
  rcases eo_typeof_eq_args_ne_stuck _ _ (by rw [hTy]; simp) with
    ⟨hLhsNe, hRhsNe⟩
  rcases eo_typeof_str_leq_args _ _ hLhsNe with ⟨hLeftTy, hRightTy⟩
  rcases eo_typeof_str_leq_args _ _ hRhsNe with ⟨hElimTTy, hElimRTy⟩
  have hElimT : __str_nary_elim (mkConcat t1 t2) ≠ Term.Stuck :=
    ne_stuck_of_typeof_ne_stuck (by rw [hElimTTy]; simp)
  have hElimR : __str_nary_elim (mkConcat r1 r2) ≠ Term.Stuck :=
    ne_stuck_of_typeof_ne_stuck (by rw [hElimRTy]; simp)
  rcases eo_typeof_concat_char_args _ _ hLeftTy with ⟨hSTy, hTTy⟩
  rcases eo_typeof_concat_char_args _ _ hTTy with ⟨hT1Ty, hT2Ty⟩
  rcases eo_typeof_concat_char_args _ _
      (eo_typeof_concat_char_args _ _ hRightTy).2 with ⟨hR1Ty, hR2Ty⟩
  have hSSmt := smtx_typeof_of_eo_seq_char s hSTrans hSTy
  have hTSmt := smtx_typeof_concat_char t1 t2
    (smtx_typeof_of_eo_seq_char t1 hT1Trans hT1Ty)
    (smtx_typeof_of_eo_seq_char t2 hT2Trans hT2Ty)
  have hRSmt := smtx_typeof_concat_char r1 r2
    (smtx_typeof_of_eo_seq_char r1 hR1Trans hR1Ty)
    (smtx_typeof_of_eo_seq_char r2 hR2Trans hR2Ty)
  rcases eval_seq_char M hM s hSSmt with ⟨vs, hSEval⟩
  rcases eval_seq_char M hM _ hTSmt with ⟨vt, hTEval⟩
  rcases eval_seq_char M hM _ hRSmt with ⟨vr, hREval⟩
  refine eq_bool_and_true M _ _
    (eo_has_bool_type_str_leq _ _ (smtx_typeof_concat_char _ _ hSSmt hTSmt)
      (smtx_typeof_concat_char _ _ hSSmt hRSmt))
    (eo_has_bool_type_str_leq _ _
      (smt_typeof_str_nary_elim_of_seq_ne_stuck _ _ hTSmt hElimT)
      (smt_typeof_str_nary_elim_of_seq_ne_stuck _ _ hRSmt hElimR)) ?_
  rw [eval_str_leq M _ _ _ _ (eval_concat M _ _ _ _ hSEval hTEval)
      (eval_concat M _ _ _ _ hSEval hREval),
    eval_str_leq M _ _ _ _
      (eval_str_nary_elim M hM _ _ hTSmt hElimT hTEval)
      (eval_str_nary_elim M hM _ _ hRSmt hElimR hREval),
    native_str_leq_bool_append_common]

public theorem cmd_step_str_leq_concat_unify_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_leq_concat_unify args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_leq_concat_unify args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_leq_concat_unify args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.str_leq_concat_unify args premises ≠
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
  | nil => exact absurd rfl hProg
  | cons a4 args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons a5 args =>
  cases args with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  cases premises with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
      have hArgsTrans :
          RuleProofs.eo_has_smt_translation a1 ∧
            RuleProofs.eo_has_smt_translation a2 ∧
              RuleProofs.eo_has_smt_translation a3 ∧
                RuleProofs.eo_has_smt_translation a4 ∧
                  RuleProofs.eo_has_smt_translation a5 := by
        simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans
      rcases hArgsTrans with
        ⟨hA1Trans, hA2Trans, hA3Trans, hA4Trans, hA5Trans⟩
      change __eo_prog_str_leq_concat_unify a1 a2 a3 a4 a5 ≠
        Term.Stuck at hProg
      have hProgEq := prog_str_leq_concat_unify_eq a1 a2 a3 a4 a5
        (RuleProofs.term_ne_stuck_of_has_smt_translation a1 hA1Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a2 hA2Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a3 hA3Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a4 hA4Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a5 hA5Trans) hProg
      change __eo_typeof (__eo_prog_str_leq_concat_unify a1 a2 a3 a4 a5) =
        Term.Bool at hResultTy
      change StepRuleProperties M _
        (__eo_prog_str_leq_concat_unify a1 a2 a3 a4 a5)
      rw [hProgEq] at hResultTy ⊢
      have hFacts := str_leq_concat_unify_bool_and_true M hM a1 a2 a3 a4 a5
        hA1Trans hA2Trans hA3Trans hA4Trans hA5Trans hResultTy
      exact ⟨fun _ => hFacts.2,
        RuleProofs.eo_has_smt_translation_of_has_bool_type _ hFacts.1⟩
