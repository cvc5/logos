module

public import Cpc.Proofs.RuleSupport.StrPrefixSuffixClashSupport
import all Cpc.Proofs.RuleSupport.StrPrefixSuffixClashSupport

open Eo
open SmtEval
open Smtm
open StrConcatClashSupport
open StrPrefixSuffixClashSupport

set_option maxHeartbeats 10000000

private theorem prog_info (xs c ys d zs P Q : Term)
    (h : __eo_prog_str_prefixof_concat_clash xs c ys d zs (.pf P) (.pf Q) ≠ .Stuck) :
    P = concatClashLenPremise c d ∧ Q = concatClashNePremise c d ∧
    __eo_prog_str_prefixof_concat_clash xs c ys d zs (.pf P) (.pf Q) =
      result .str_prefixof (side xs c ys) (side xs d zs) := by
  unfold __eo_prog_str_prefixof_concat_clash at h
  split at h <;> try contradiction
  next hp hq =>
    cases hp
    cases hq
    have hBody := eo_requires_result_ne_stuck_of_ne_stuck _ _ _ h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eqs_of_eo_requires_and4_eq_ne_stuck _ _ _ _ _ _ _ _ _ h
    refine ⟨rfl, rfl, ?_⟩
    rw [← generated_eq _ _ _ hBody]
    simp [__eo_prog_str_prefixof_concat_clash, __eo_requires, __eo_eq, __eo_and, native_teq,
      native_and, SmtEval.native_ite, native_not, generated]

private theorem eval_false (a b : SmtSeq)
    (h : ¬ List.IsPrefix (native_unpack_seq a) (native_unpack_seq b)) :
    __smtx_model_eval_str_prefixof (.Seq a) (.Seq b) = .Boolean false := by
  simp only [__smtx_model_eval_str_prefixof, __smtx_model_eval_str_len,
    __smtx_model_eval_str_substr, __smtx_model_eval_eq, native_veq]
  apply congrArg SmtValue.Boolean
  apply decide_eq_false
  intro he
  have hu := congrArg native_unpack_seq (SmtValue.Seq.inj he)
  rw [Smtm.native_unpack_pack_seq] at hu
  apply h
  conv => lhs; rw [hu]
  rw [show native_seq_len (native_unpack_seq a) = Int.ofNat (native_unpack_seq a).length from rfl,
    StrEqReplSupport.native_seq_extract_zero_nat_any]
  exact List.take_prefix _ _

public theorem cmd_step_str_prefixof_concat_clash_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_prefixof_concat_clash args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_prefixof_concat_clash args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_prefixof_concat_clash args premises) := by
  intro hCmd _ hTy
  have hProg := term_ne_stuck_of_typeof_bool hTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons xs args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons c args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons ys args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons d args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons zs args =>
  cases args with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  cases premises with
  | nil => exact absurd rfl hProg
  | cons i premises =>
  cases premises with
  | nil => exact absurd rfl hProg
  | cons j premises =>
  cases premises with
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  let P := __eo_state_proven_nth s i
  let Q := __eo_state_proven_nth s j
  change __eo_typeof (__eo_prog_str_prefixof_concat_clash xs c ys d zs (Proof.pf P) (Proof.pf Q)) = Term.Bool at hTy
  change StepRuleProperties M [P, Q] (__eo_prog_str_prefixof_concat_clash xs c ys d zs (Proof.pf P) (Proof.pf Q))
  obtain ⟨hP, hQ, hEq⟩ := prog_info xs c ys d zs P Q (term_ne_stuck_of_typeof_bool hTy)
  rw [hEq] at hTy ⊢
  rw [hP, hQ]
  let a := side xs c ys
  let b := side xs d zs
  let pred := Term.Apply (.Apply Term.str_prefixof a) b
  have h := (RuleProofs.eo_typeof_eq_bool_operands_not_stuck
    (__eo_typeof pred) (__eo_typeof (.Boolean false)) hTy).1
  change __eo_typeof_str_contains (__eo_typeof a) (__eo_typeof b) ≠ .Stuck at h
  obtain ⟨U, ha, hb⟩ := StrContainsReplCharSupport.eo_typeof_str_contains_args_of_ne_stuck _ _ h
  obtain ⟨haTy, hc, sa, haEval, haList⟩ := side_facts M hM xs c ys U
    hCmd.args.1 hCmd.args.2.1 hCmd.args.2.2.1 ha
  obtain ⟨hbTy, hd, sb, hbEval, hbList⟩ := side_facts M hM xs d zs U
    hCmd.args.1 hCmd.args.2.2.2.1 hCmd.args.2.2.2.2.1 hb
  have hPred : __smtx_typeof (__eo_to_smt pred) = .Bool := by
    change __smtx_typeof (.str_prefixof (__eo_to_smt a) (__eo_to_smt b)) = _
    rw [typeof_str_prefixof_eq, haTy, hbTy]
    simp [__smtx_typeof_seq_op_2_ret, native_ite, native_Teq]
  have hBool := RuleProofs.eo_has_bool_type_eq_of_same_smt_type pred (.Boolean false)
    hPred (by rw [hPred]; simp)
  refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _ hBool⟩
  intro hTrue
  obtain ⟨hLen, hNe⟩ := clash hc hd (hTrue _ (by simp)) (hTrue _ (by simp))
  have hBad : ¬ List.IsPrefix (native_unpack_seq sa) (native_unpack_seq sb) := by
    rw [haList, hbList, List.prefix_self_append_iff, List.prefix_append_inj_of_length_eq hLen]
    exact fun hh => hNe hh.1
  apply RuleProofs.eo_interprets_eq_of_rel M _ _ hBool
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (.str_prefixof (__eo_to_smt a) (__eo_to_smt b)))
    (__smtx_model_eval M (.Boolean false))
  rw [model_eval_str_prefixof_eq, haEval, hbEval, eval_false sa sb hBad,
    RuleProofs.model_eval_boolean_eq]
  exact RuleProofs.smt_value_rel_refl _
