module

public import Cpc.Proofs.RuleSupport.StringRewriteSupport
import all Cpc.Proofs.RuleSupport.StringRewriteSupport

open Eo
open SmtEval
open Smtm
open StringRewriteSupport

set_option maxHeartbeats 10000000

private abbrev premise (r : Term) :=
  mkEq (.Apply (.Apply Term.str_in_re (.String [])) r) (.Boolean true)

private abbrev lhs (t r u : Term) :=
  Term.Apply (.Apply (.Apply Term.str_replace_re t) r) u

private abbrev rhs (t u : Term) :=
  mkConcat u (mkConcat t (.String []))

private theorem prog_info (t r u P : Term)
    (h : __eo_prog_str_replace_re_empty_match t r u (.pf P) ≠ .Stuck) :
    P = premise r ∧ __eo_prog_str_replace_re_empty_match t r u (.pf P) =
      mkEq (lhs t r u) (rhs t u) := by
  unfold __eo_prog_str_replace_re_empty_match at h
  split at h <;> try contradiction
  next he =>
    cases he
    have heq := RuleProofs.eq_of_requires_eq_true_not_stuck _ _ _ h
    subst_vars
    refine ⟨rfl, ?_⟩
    simp [__eo_prog_str_replace_re_empty_match, __eo_requires, __eo_eq,
      SmtEval.native_ite, native_teq, native_not, lhs, rhs, mkEq, mkConcat]

private theorem replace_nullable (xs ys : List SmtValue) (r : SmtRegLan)
    (hr : native_re_nullable r = true) :
    native_str_replace_re xs r ys = ys ++ xs := by
  have h : native_re_prefix_match_len? r xs = some 0 := by
    cases xs <;> simp [native_re_prefix_match_len?, impl_native_re_prefix_match_len_go, hr]
  simp only [native_str_replace_re, native_re_find_idx_from]
  rw [List.drop_zero, impl_native_re_find_idx_aux.eq_def, h]
  simp

public theorem cmd_step_str_replace_re_empty_match_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_replace_re_empty_match args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_replace_re_empty_match args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_replace_re_empty_match args premises) := by
  intro hCmd _ hTy
  have hProg := term_ne_stuck_of_typeof_bool hTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons t args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons r args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons u args =>
  cases args with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  cases premises with
  | nil => exact absurd rfl hProg
  | cons i premises =>
  cases premises with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  let P := __eo_state_proven_nth s i
  change __eo_typeof (__eo_prog_str_replace_re_empty_match t r u (Proof.pf P)) = Term.Bool at hTy
  change StepRuleProperties M [P] (__eo_prog_str_replace_re_empty_match t r u (Proof.pf P))
  obtain ⟨hP, hEq⟩ := prog_info t r u P (term_ne_stuck_of_typeof_bool hTy)
  rw [hEq] at hTy ⊢
  rw [hP]
  have h := (RuleProofs.eo_typeof_eq_bool_operands_not_stuck
    (__eo_typeof (lhs t r u)) (__eo_typeof (rhs t u)) hTy).1
  change __eo_typeof_str_replace_re (__eo_typeof t) (__eo_typeof r)
    (__eo_typeof u) ≠ .Stuck at h
  have hArgs : __eo_typeof t = Term.Apply Term.Seq Term.Char ∧
      __eo_typeof r = Term.RegLan ∧ __eo_typeof u = Term.Apply Term.Seq Term.Char := by
    unfold __eo_typeof_str_replace_re at h
    split at h <;> first | contradiction | exact ⟨by assumption, by assumption, by assumption⟩
  have ht : __smtx_typeof (__eo_to_smt t) = .Seq .Char :=
    StrEqReplSupport.smtx_typeof_of_eo_seq t _ hCmd.args.1 hArgs.1
  have hu : __smtx_typeof (__eo_to_smt u) = .Seq .Char :=
    StrEqReplSupport.smtx_typeof_of_eo_seq u _ hCmd.args.2.2.1 hArgs.2.2
  have hr : __smtx_typeof (__eo_to_smt r) = .RegLan := by
    rw [TranslationProofs.eo_to_smt_typeof_matches_translation r hCmd.args.2.1, hArgs.2.1]
    rfl
  have hl : __smtx_typeof (__eo_to_smt (lhs t r u)) = .Seq .Char := by
    change __smtx_typeof (.str_replace_re (__eo_to_smt t) (__eo_to_smt r) (__eo_to_smt u)) = _
    rw [typeof_str_replace_re_eq]
    simp [ht, hr, hu, native_ite, native_Teq]
  have hright := smt_typeof_str_concat_of_seq u (mkConcat t (.String [])) .Char hu
    (smt_typeof_str_concat_of_seq t (.String []) .Char ht rfl)
  have hb := RuleProofs.eo_has_bool_type_eq_of_same_smt_type (lhs t r u) (rhs t u)
    (hl.trans hright.symm) (by rw [hl]; simp)
  refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _ hb⟩
  intro hTrue
  have hMatch := eval_of_eq_boolean (x := .Apply (.Apply Term.str_in_re (.String [])) r)
    (b := true) (hTrue (premise r) (by simp))
  obtain ⟨xs, hx⟩ := eval_packed M hM ht
  obtain ⟨ys, hy⟩ := eval_packed M hM hu
  have hR := smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt r)
    (by unfold term_has_non_none_type; rw [hr]; simp)
  rw [hr] at hR
  obtain ⟨re, hre⟩ := reglan_value_canonical hR
  change __smtx_model_eval M (.str_in_re (.String []) (__eo_to_smt r)) = _ at hMatch
  rw [model_eval_str_in_re_eq, model_eval_string_eq, hre] at hMatch
  have hNull : native_re_nullable re = true := SmtValue.Boolean.inj hMatch
  apply RuleProofs.eo_interprets_eq_of_rel M _ _ hb
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (.str_replace_re (__eo_to_smt t) (__eo_to_smt r) (__eo_to_smt u)))
    (__smtx_model_eval M (.str_concat (__eo_to_smt u) (.str_concat (__eo_to_smt t) (.String []))))
  rw [model_eval_str_replace_re_eq, model_eval_str_concat_eq, model_eval_str_concat_eq,
    hx, hy, hre, model_eval_string_eq]
  simp only [__smtx_model_eval_str_replace_re, __smtx_model_eval_str_concat,
    native_seq_concat, elem_typeof_pack_seq, Smtm.native_unpack_pack_seq,
    replace_nullable _ _ _ hNull, show native_unpack_seq (native_pack_string []) = [] from rfl,
    List.append_nil]
  exact RuleProofs.smt_value_rel_refl _
