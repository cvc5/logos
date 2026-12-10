module

public import Cpc.Proofs.RuleSupport.StrContainsReplAllCharSupport
import all Cpc.Proofs.RuleSupport.StrContainsReplAllCharSupport

open Eo
open SmtEval
open Smtm
open StrContainsReplAllCharSupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

private abbrev absentPremise (z y : Term) : Term :=
  Term.Apply (Term.Apply Term.eq (containsTerm z y)) (Term.Boolean false)

private abbrev containsReplAllFalseConclusion (x y z : Term) : Term :=
  Term.Apply (Term.Apply Term.eq (containsReplAllTerm x y z))
    (Term.Boolean false)

private theorem prog_str_contains_repl_all_char_false_info (x y z P1 P2 : Term)
    (hProg :
      __eo_prog_str_contains_repl_all_char_false x y z
          (Proof.pf P1) (Proof.pf P2) ≠ Term.Stuck) :
    P1 = lengthPremise y ∧ P2 = absentPremise z y ∧
      __eo_prog_str_contains_repl_all_char_false x y z
          (Proof.pf P1) (Proof.pf P2) =
        containsReplAllFalseConclusion x y z := by
  generalize hRes :
      __eo_prog_str_contains_repl_all_char_false x y z
        (Proof.pf P1) (Proof.pf P2) = res at hProg ⊢
  unfold __eo_prog_str_contains_repl_all_char_false at hRes
  split at hRes <;> try (subst hRes; contradiction)
  next heq1 heq2 =>
    cases heq1
    cases heq2
    subst hRes
    rcases StrEqReplSupport.eqs_of_requires3_and_eq_true_not_stuck hProg with
      ⟨hY1, hZ, hY2⟩
    subst hY1 hZ hY2
    exact ⟨rfl, rfl, eo_requires_result_eq _ _ _ hProg⟩

private theorem str_contains_repl_all_char_false_bool
    (x y z : Term) (T : SmtType)
    (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hY : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hZ : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T) :
    RuleProofs.eo_has_bool_type (containsReplAllFalseConclusion x y z) := by
  have hLhs := eo_has_bool_type_contains_repl_all x y z T hX hY hZ
  exact RuleProofs.eo_has_bool_type_eq_of_same_smt_type _ _
    (hLhs.trans RuleProofs.eo_has_bool_type_false.symm) (by rw [hLhs]; simp)

private theorem str_contains_repl_all_char_false_true
    (M : SmtModel) (hM : model_wf M) (x y z : Term) (T : SmtType)
    (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hY : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hZ : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T)
    (hLenPrem : eo_interprets M (lengthPremise y) true)
    (hAbsentPrem : eo_interprets M (absentPremise z y) true) :
    eo_interprets M (containsReplAllFalseConclusion x y z) true := by
  refine RuleProofs.eo_interprets_eq_of_rel M _ _
    (str_contains_repl_all_char_false_bool x y z T hX hY hZ) ?_
  rcases smtx_eval_contains_repl_all M hM x y z T hX hY hZ hLenPrem with
    ⟨bx, bz, _, hZEval, hLhsEval⟩
  have hbz : bz = false := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hAbsentPrem
    cases hAbsentPrem with
    | intro_true _ hEval =>
        change __smtx_model_eval M
            (SmtTerm.eq (__eo_to_smt (containsTerm z y))
              (SmtTerm.Boolean false)) =
          SmtValue.Boolean true at hEval
        rw [smtx_eval_eq_term_eq, hZEval,
          RuleProofs.model_eval_boolean_eq] at hEval
        simpa [__smtx_model_eval_eq, native_veq] using hEval
  rw [hLhsEval, hbz, Bool.and_false]
  change RuleProofs.smt_value_rel _
    (__smtx_model_eval M (SmtTerm.Boolean false))
  rw [RuleProofs.model_eval_boolean_eq]
  exact RuleProofs.smt_value_rel_refl _

public theorem cmd_step_str_contains_repl_all_char_false_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_contains_repl_all_char_false args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_contains_repl_all_char_false args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_contains_repl_all_char_false args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.str_contains_repl_all_char_false args
          premises ≠ Term.Stuck :=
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
  | nil => exact absurd rfl hProg
  | cons n1 premises =>
  cases premises with
  | nil => exact absurd rfl hProg
  | cons n2 premises =>
  cases premises with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
      have hArgsTrans :
          RuleProofs.eo_has_smt_translation a1 ∧
            RuleProofs.eo_has_smt_translation a2 ∧
              RuleProofs.eo_has_smt_translation a3 := by
        simpa [cmdTranslationOk, cArgListTranslationOk] using hCmdTrans
      rcases hArgsTrans with ⟨hA1Trans, hA2Trans, hA3Trans⟩
      let P1 := __eo_state_proven_nth s n1
      let P2 := __eo_state_proven_nth s n2
      change __eo_prog_str_contains_repl_all_char_false a1 a2 a3
        (Proof.pf P1) (Proof.pf P2) ≠ Term.Stuck at hProg
      rcases prog_str_contains_repl_all_char_false_info a1 a2 a3 P1 P2
          hProg with
        ⟨hP1, hP2, hProgEq⟩
      change __eo_typeof
          (__eo_prog_str_contains_repl_all_char_false a1 a2 a3
            (Proof.pf P1) (Proof.pf P2)) = Term.Bool at hResultTy
      change StepRuleProperties M [P1, P2]
        (__eo_prog_str_contains_repl_all_char_false a1 a2 a3
          (Proof.pf P1) (Proof.pf P2))
      rw [hProgEq] at hResultTy ⊢
      rcases smt_types_of_contains_repl_all_type_ne_stuck a1 a2 a3
          hA1Trans hA2Trans hA3Trans
          (RuleProofs.eo_typeof_eq_bool_operands_not_stuck _ _ hResultTy).1 with
        ⟨T, hA1Ty, hA2Ty, hA3Ty⟩
      refine ⟨fun hTrue => ?_,
        RuleProofs.eo_has_smt_translation_of_has_bool_type _
          (str_contains_repl_all_char_false_bool a1 a2 a3 T
            hA1Ty hA2Ty hA3Ty)⟩
      have hLenPrem : eo_interprets M (lengthPremise a2) true := by
        rw [← hP1]
        exact hTrue P1 (by simp)
      have hAbsentPrem : eo_interprets M (absentPremise a3 a2) true := by
        rw [← hP2]
        exact hTrue P2 (by simp)
      exact str_contains_repl_all_char_false_true M hM a1 a2 a3 T
        hA1Ty hA2Ty hA3Ty hLenPrem hAbsentPrem
