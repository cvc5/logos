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

private abbrev modTwoSquareLong (xs x ys : Term) : Term :=
  __eo_list_concat multOp xs (multTerm x (multTerm x ys))

private abbrev modTwoSquareShort (xs x ys : Term) : Term :=
  __eo_list_singleton_elim multOp
    (__eo_list_concat multOp xs (multTerm x ys))

private abbrev modTwoSquareLhs (ts xs x ys ss : Term) : Term :=
  __eo_list_concat plusOp ts (plusTerm (modTwoSquareLong xs x ys) ss)

private abbrev modTwoSquareRhs (ts xs x ys ss : Term) : Term :=
  __eo_list_singleton_elim plusOp
    (__eo_list_concat plusOp ts (plusTerm (modTwoSquareShort xs x ys) ss))

/-- A summand that the program adds with `__eo_mk_apply` to a list `ss`. -/
private abbrev rawSum (x ss : Term) : Term :=
  __eo_mk_apply (__eo_mk_apply plusOp x) ss

private theorem raw_sum_eq (x ss : Term)
    (hX : x ≠ Term.Stuck) (hSs : ss ≠ Term.Stuck) :
    rawSum x ss = plusTerm x ss := by
  rw [rawSum, eo_mk_apply_apply_eq (by simp [plusOp]) hX,
    eo_mk_apply_apply_eq (by simp) hSs]

private theorem list_concat_right_ne_stuck {f a b : Term}
    (h : __eo_list_concat f a b ≠ Term.Stuck) : b ≠ Term.Stuck := by
  rintro rfl
  have hList := (list_concat_facts h).2.1
  cases f <;> simp [__eo_is_list] at hList

private theorem list_singleton_elim_arg_ne_stuck {f a : Term}
    (h : __eo_list_singleton_elim f a ≠ Term.Stuck) : a ≠ Term.Stuck := by
  rintro rfl
  apply h
  cases f <;> rfl

/-- The program's result, with each `__eo_mk_apply` replaced by the application
that it builds. -/
private theorem prog_arith_mod_two_square_eq (ts xs x ys ss : Term)
    (hTs : ts ≠ Term.Stuck) (hXs : xs ≠ Term.Stuck) (hX : x ≠ Term.Stuck)
    (hYs : ys ≠ Term.Stuck) (hSs : ss ≠ Term.Stuck)
    (hProg : __eo_prog_arith_mod_two_square ts xs x ys ss ≠ Term.Stuck) :
    __eo_prog_arith_mod_two_square ts xs x ys ss =
      modTwoEq (modTwoSquareLhs ts xs x ys ss)
        (modTwoSquareRhs ts xs x ys ss) := by
  let lhs :=
    __eo_list_concat plusOp ts (rawSum (modTwoSquareLong xs x ys) ss)
  let rhsList :=
    __eo_list_concat plusOp ts (rawSum (modTwoSquareShort xs x ys) ss)
  have hRaw :
      __eo_prog_arith_mod_two_square ts xs x ys ss =
        rawModTwoEq lhs (__eo_list_singleton_elim plusOp rhsList) := by
    simp only [__eo_prog_arith_mod_two_square]
    rfl
  rw [hRaw] at hProg ⊢
  have hRhsNe := eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hProg
  have hEqFunNe := eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hProg
  have hLhsNe := eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hEqFunNe
  have hLhsArgNe : lhs ≠ Term.Stuck :=
    eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _
      (eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hLhsNe)
  have hRhsArgNe : rhsList ≠ Term.Stuck :=
    list_singleton_elim_arg_ne_stuck
      (eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _
        (eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _ hRhsNe))
  have hLongNe : modTwoSquareLong xs x ys ≠ Term.Stuck :=
    eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _
      (eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _
        (list_concat_right_ne_stuck hLhsArgNe))
  have hShortNe : modTwoSquareShort xs x ys ≠ Term.Stuck :=
    eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _
      (eo_mk_apply_fun_ne_stuck_of_ne_stuck _ _
        (list_concat_right_ne_stuck hRhsArgNe))
  rw [raw_mod_two_eq_of_ne_stuck _ _ hProg]
  simp only [lhs, rhsList]
  rw [raw_sum_eq _ _ hLongNe hSs, raw_sum_eq _ _ hShortNe hSs]

private theorem mod_two_square_bool_and_true
    (M : SmtModel) (hM : model_wf M) (ts xs x ys ss : Term)
    (hTsTrans : RuleProofs.eo_has_smt_translation ts)
    (hXsTrans : RuleProofs.eo_has_smt_translation xs)
    (hXTrans : RuleProofs.eo_has_smt_translation x)
    (hYsTrans : RuleProofs.eo_has_smt_translation ys)
    (hSsTrans : RuleProofs.eo_has_smt_translation ss)
    (hTy :
      __eo_typeof
          (modTwoEq (modTwoSquareLhs ts xs x ys ss)
            (modTwoSquareRhs ts xs x ys ss)) = Term.Bool) :
    RuleProofs.eo_has_bool_type
        (modTwoEq (modTwoSquareLhs ts xs x ys ss)
          (modTwoSquareRhs ts xs x ys ss)) ∧
      eo_interprets M
        (modTwoEq (modTwoSquareLhs ts xs x ys ss)
          (modTwoSquareRhs ts xs x ys ss)) true := by
  have hLhsTy := lhs_type_int_of_mod_two_eq_bool _ _ hTy
  change __eo_typeof (__eo_list_concat plusOp ts _) = Term.Int at hLhsTy
  rcases list_concat_facts (ne_stuck_of_typeof_int hLhsTy) with
    ⟨hTsList, hTailList, hNilEq, hRecEq⟩
  rw [hRecEq] at hLhsTy
  have hTailTy := list_concat_rec_right_type_int plusOp ts _ (Or.inl rfl)
    hTsList hLhsTy
  rcases typeof_plus_args_int _ _ hTailTy with ⟨hLongTy, hSsTy⟩
  have hSsList := eo_is_list_tail_true_of_cons_self plusOp _ ss hTailList
  rcases mult_list_eval_of_args M hM xs x ys hXsTrans hXTrans hYsTrans
      hLongTy with
    ⟨a, n, b, hLong, hShort⟩
  have hShortElim := MulListEval.singleton_elim_eval hShort
  rcases AddListEval.of_type_and_list M hM hSsList
      (smtx_typeof_of_eo_int ss hSsTrans hSsTy) with ⟨c, hSsEval⟩
  have hLongSum := AddListEval.cons (MulListEval.type_int hLong)
    (MulListEval.eval hLong) hSsEval
  have hShortSum := AddListEval.cons hShortElim.1 hShortElim.2 hSsEval
  have hTsSmt := list_type_int_of_nil_numeral plusOp ts 0 (Or.inl rfl) hTsList
    (hNilEq.trans (AddListEval.get_nil_eq hLongSum)) hTsTrans
  rcases AddListEval.of_type_and_list M hM hTsList hTsSmt with ⟨t, hTsEval⟩
  have hLhs := AddListEval.concat hTsEval hLongSum
  have hRhs := AddListEval.singleton_elim_eval
    (AddListEval.concat hTsEval hShortSum)
  exact mod_two_eq_bool_and_true M _ _ _ _ (AddListEval.type_int hLhs)
    (AddListEval.eval hLhs) hRhs.1 hRhs.2 (mod_two_add_square t a n b c)

public theorem cmd_step_arith_mod_two_square_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.arith_mod_two_square args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.arith_mod_two_square args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.arith_mod_two_square args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.arith_mod_two_square args premises ≠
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
      change __eo_prog_arith_mod_two_square a1 a2 a3 a4 a5 ≠
        Term.Stuck at hProg
      have hProgEq := prog_arith_mod_two_square_eq a1 a2 a3 a4 a5
        (RuleProofs.term_ne_stuck_of_has_smt_translation a1 hA1Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a2 hA2Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a3 hA3Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a4 hA4Trans)
        (RuleProofs.term_ne_stuck_of_has_smt_translation a5 hA5Trans) hProg
      change __eo_typeof (__eo_prog_arith_mod_two_square a1 a2 a3 a4 a5) =
        Term.Bool at hResultTy
      change StepRuleProperties M _
        (__eo_prog_arith_mod_two_square a1 a2 a3 a4 a5)
      rw [hProgEq] at hResultTy ⊢
      have hFacts := mod_two_square_bool_and_true M hM a1 a2 a3 a4 a5
        hA1Trans hA2Trans hA3Trans hA4Trans hA5Trans hResultTy
      exact ⟨fun _ => hFacts.2,
        RuleProofs.eo_has_smt_translation_of_has_bool_type _ hFacts.1⟩
