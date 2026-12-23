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

private abbrev containsReplAllRhs (x y z : Term) : Term :=
  Term.Apply (Term.Apply Term.and (containsTerm x y))
    (Term.Apply (Term.Apply Term.and (containsTerm z y)) (Term.Boolean true))

private abbrev containsReplAllConclusion (x y z : Term) : Term :=
  Term.Apply (Term.Apply Term.eq (containsReplAllTerm x y z))
    (containsReplAllRhs x y z)

private theorem prog_str_contains_repl_all_char_info (x y z P : Term)
    (hProg :
      __eo_prog_str_contains_repl_all_char x y z (Proof.pf P) ≠ Term.Stuck) :
    P = lengthPremise y ∧
      __eo_prog_str_contains_repl_all_char x y z (Proof.pf P) =
        containsReplAllConclusion x y z := by
  generalize hRes :
      __eo_prog_str_contains_repl_all_char x y z (Proof.pf P) = res at hProg ⊢
  unfold __eo_prog_str_contains_repl_all_char at hRes
  split at hRes <;> try (subst hRes; contradiction)
  next heq =>
    cases heq
    subst hRes
    have hY := RuleProofs.eq_of_requires_eq_true_not_stuck _ _ _ hProg
    subst hY
    exact ⟨rfl, eo_requires_result_eq _ _ _ hProg⟩

private theorem str_contains_repl_all_char_bool (x y z : Term) (T : SmtType)
    (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hY : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hZ : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T) :
    RuleProofs.eo_has_bool_type (containsReplAllConclusion x y z) := by
  have hLhs := eo_has_bool_type_contains_repl_all x y z T hX hY hZ
  have hRhs : RuleProofs.eo_has_bool_type (containsReplAllRhs x y z) :=
    RuleProofs.eo_has_bool_type_and_of_bool_args _ _
      (eo_has_bool_type_contains x y T hX hY)
      (RuleProofs.eo_has_bool_type_and_of_bool_args _ _
        (eo_has_bool_type_contains z y T hZ hY)
        RuleProofs.eo_has_bool_type_true)
  exact RuleProofs.eo_has_bool_type_eq_of_same_smt_type _ _
    (hLhs.trans hRhs.symm) (by rw [hLhs]; simp)

private theorem str_contains_repl_all_char_true
    (M : SmtModel) (hM : model_wf M) (x y z : Term) (T : SmtType)
    (hX : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T)
    (hY : __smtx_typeof (__eo_to_smt y) = SmtType.Seq T)
    (hZ : __smtx_typeof (__eo_to_smt z) = SmtType.Seq T)
    (hPrem : eo_interprets M (lengthPremise y) true) :
    eo_interprets M (containsReplAllConclusion x y z) true := by
  refine RuleProofs.eo_interprets_eq_of_rel M _ _
    (str_contains_repl_all_char_bool x y z T hX hY hZ) ?_
  rcases smtx_eval_contains_repl_all M hM x y z T hX hY hZ hPrem with
    ⟨bx, bz, hXEval, hZEval, hLhsEval⟩
  rw [hLhsEval]
  change RuleProofs.smt_value_rel _
    (__smtx_model_eval M
      (SmtTerm.and (__eo_to_smt (containsTerm x y))
        (SmtTerm.and (__eo_to_smt (containsTerm z y))
          (SmtTerm.Boolean true))))
  rw [smtx_eval_and_term_eq, smtx_eval_and_term_eq, hXEval, hZEval,
    RuleProofs.model_eval_boolean_eq]
  simp only [__smtx_model_eval_and, SmtEval.native_and, Bool.and_true]
  exact RuleProofs.smt_value_rel_refl _

public theorem cmd_step_str_contains_repl_all_char_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_contains_repl_all_char args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_contains_repl_all_char args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_contains_repl_all_char args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.str_contains_repl_all_char args premises ≠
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
  | nil => exact absurd rfl hProg
  | cons n1 premises =>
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
      change __eo_prog_str_contains_repl_all_char a1 a2 a3 (Proof.pf P1) ≠
        Term.Stuck at hProg
      rcases prog_str_contains_repl_all_char_info a1 a2 a3 P1 hProg with
        ⟨hP1, hProgEq⟩
      change __eo_typeof
          (__eo_prog_str_contains_repl_all_char a1 a2 a3 (Proof.pf P1)) =
        Term.Bool at hResultTy
      change StepRuleProperties M [P1]
        (__eo_prog_str_contains_repl_all_char a1 a2 a3 (Proof.pf P1))
      rw [hProgEq] at hResultTy ⊢
      rcases smt_types_of_contains_repl_all_type_ne_stuck a1 a2 a3
          hA1Trans hA2Trans hA3Trans
          (RuleProofs.eo_typeof_eq_bool_operands_not_stuck _ _ hResultTy).1 with
        ⟨T, hA1Ty, hA2Ty, hA3Ty⟩
      refine ⟨fun hTrue => ?_,
        RuleProofs.eo_has_smt_translation_of_has_bool_type _
          (str_contains_repl_all_char_bool a1 a2 a3 T hA1Ty hA2Ty hA3Ty)⟩
      have hPrem : eo_interprets M (lengthPremise a2) true := by
        rw [← hP1]
        exact hTrue P1 (by simp)
      exact str_contains_repl_all_char_true M hM a1 a2 a3 T
        hA1Ty hA2Ty hA3Ty hPrem
