module

public import Cpc.Proofs.RuleSupport.ArithModTwoSquareSupport
import all Cpc.Proofs.RuleSupport.ArithModTwoSquareSupport

open Eo
open SmtEval
open Smtm
open ArithModOverModSupport
open ArithModTwoSquareSupport

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

private abbrev modTwoSquare1Lhs (xs x ys : Term) : Term :=
  __eo_list_concat multOp xs (multTerm x (multTerm x ys))

private abbrev modTwoSquare1Rhs (xs x ys : Term) : Term :=
  __eo_list_singleton_elim multOp
    (__eo_list_concat multOp xs (multTerm x ys))

private theorem prog_arith_mod_two_square_1_eq (xs x ys : Term)
    (hXs : xs ≠ Term.Stuck) (hX : x ≠ Term.Stuck) (hYs : ys ≠ Term.Stuck)
    (hProg : __eo_prog_arith_mod_two_square_1 xs x ys ≠ Term.Stuck) :
    __eo_prog_arith_mod_two_square_1 xs x ys =
      modTwoEq (modTwoSquare1Lhs xs x ys) (modTwoSquare1Rhs xs x ys) := by
  have hRaw :
      __eo_prog_arith_mod_two_square_1 xs x ys =
        rawModTwoEq (modTwoSquare1Lhs xs x ys) (modTwoSquare1Rhs xs x ys) := by
    simp only [__eo_prog_arith_mod_two_square_1]
  rw [hRaw] at hProg ⊢
  exact raw_mod_two_eq_of_ne_stuck _ _ hProg

private theorem mod_two_square_1_bool_and_true
    (M : SmtModel) (hM : model_wf M) (xs x ys : Term)
    (hXsTrans : RuleProofs.eo_has_smt_translation xs)
    (hXTrans : RuleProofs.eo_has_smt_translation x)
    (hYsTrans : RuleProofs.eo_has_smt_translation ys)
    (hTy :
      __eo_typeof
          (modTwoEq (modTwoSquare1Lhs xs x ys) (modTwoSquare1Rhs xs x ys)) =
        Term.Bool) :
    RuleProofs.eo_has_bool_type
        (modTwoEq (modTwoSquare1Lhs xs x ys) (modTwoSquare1Rhs xs x ys)) ∧
      eo_interprets M
        (modTwoEq (modTwoSquare1Lhs xs x ys) (modTwoSquare1Rhs xs x ys))
        true := by
  rcases mult_list_eval_of_args M hM xs x ys hXsTrans hXTrans hYsTrans
      (lhs_type_int_of_mod_two_eq_bool _ _ hTy) with
    ⟨a, n, b, hLong, hShort⟩
  have hRhs := MulListEval.singleton_elim_eval hShort
  exact mod_two_eq_bool_and_true M _ _ _ _ (MulListEval.type_int hLong)
    (MulListEval.eval hLong) hRhs.1 hRhs.2 (mod_two_square a n b)

public theorem cmd_step_arith_mod_two_square_1_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.arith_mod_two_square_1 args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.arith_mod_two_square_1 args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.arith_mod_two_square_1 args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.arith_mod_two_square_1 args premises ≠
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
      change __eo_prog_arith_mod_two_square_1 a1 a2 a3 ≠ Term.Stuck at hProg
      have hProgEq := prog_arith_mod_two_square_1_eq a1 a2 a3
        (RuleProofs.term_ne_stuck_of_has_smt_translation a1 hA1Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a2 hA2Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a3 hA3Trans) hProg
      change __eo_typeof (__eo_prog_arith_mod_two_square_1 a1 a2 a3) =
        Term.Bool at hResultTy
      change StepRuleProperties M _ (__eo_prog_arith_mod_two_square_1 a1 a2 a3)
      rw [hProgEq] at hResultTy ⊢
      have hFacts := mod_two_square_1_bool_and_true M hM a1 a2 a3
        hA1Trans hA2Trans hA3Trans hResultTy
      exact ⟨fun _ => hFacts.2,
        RuleProofs.eo_has_smt_translation_of_has_bool_type _ hFacts.1⟩
