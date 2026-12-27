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
    (h : __eo_prog_str_suffixof_concat_clash xs c ys d zs (.pf P) (.pf Q) ≠ .Stuck) :
    P = concatClashLenPremise c d ∧ Q = concatClashNePremise c d ∧
    __eo_prog_str_suffixof_concat_clash xs c ys d zs (.pf P) (.pf Q) =
      result .str_suffixof (side ys c xs) (side zs d xs) := by
  unfold __eo_prog_str_suffixof_concat_clash at h
  split at h <;> try contradiction
  next hp hq =>
    cases hp
    cases hq
    have hBody := eo_requires_result_ne_stuck_of_ne_stuck _ _ _ h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eqs_of_eo_requires_and4_eq_ne_stuck _ _ _ _ _ _ _ _ _ h
    refine ⟨rfl, rfl, ?_⟩
    rw [← generated_eq _ _ _ hBody]
    simp [__eo_prog_str_suffixof_concat_clash, __eo_requires, __eo_eq, __eo_and, native_teq,
      native_and, SmtEval.native_ite, native_not, generated]

private theorem extract_suffix (xs : List SmtValue) (n : Nat) :
    List.IsSuffix (native_seq_extract xs
      (native_zplus (Int.ofNat xs.length) (native_zneg (Int.ofNat n))) (Int.ofNat n)) xs := by
  change List.IsSuffix (native_seq_extract xs (Int.ofNat xs.length + -Int.ofNat n)
    (Int.ofNat n)) xs
  by_cases h : n ≤ xs.length
  · have hi : Int.ofNat xs.length + -Int.ofNat n = Int.ofNat (xs.length - n) := by
      rw [← Int.sub_eq_add_neg]
      exact (Int.ofNat_sub h).symm
    have hEnd := native_seq_extract_to_end_nat xs (xs.length - n) (Nat.sub_le _ _)
    rw [show xs.length - (xs.length - n) = n by omega] at hEnd
    rw [hi, hEnd]
    exact List.drop_suffix _ _
  · simp [native_seq_extract, Nat.lt_of_not_ge h]

private theorem eval_false (a b : SmtSeq)
    (h : ¬ List.IsSuffix (native_unpack_seq a) (native_unpack_seq b)) :
    __smtx_model_eval_str_suffixof (.Seq a) (.Seq b) = .Boolean false := by
  simp only [__smtx_model_eval_str_suffixof, __smtx_model_eval_str_len,
    __smtx_model_eval__, __smtx_model_eval_str_substr, __smtx_model_eval_eq, native_veq]
  apply congrArg SmtValue.Boolean
  apply decide_eq_false
  intro he
  have hu := congrArg native_unpack_seq (SmtValue.Seq.inj he)
  rw [Smtm.native_unpack_pack_seq] at hu
  apply h
  conv => lhs; rw [hu]
  exact extract_suffix _ _

public theorem cmd_step_str_suffixof_concat_clash_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_suffixof_concat_clash args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_suffixof_concat_clash args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_suffixof_concat_clash args premises) := by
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
  change __eo_typeof (__eo_prog_str_suffixof_concat_clash xs c ys d zs (Proof.pf P) (Proof.pf Q)) = Term.Bool at hTy
  change StepRuleProperties M [P, Q] (__eo_prog_str_suffixof_concat_clash xs c ys d zs (Proof.pf P) (Proof.pf Q))
  obtain ⟨hP, hQ, hEq⟩ := prog_info xs c ys d zs P Q (term_ne_stuck_of_typeof_bool hTy)
  rw [hEq] at hTy ⊢
  rw [hP, hQ]
  let a := side ys c xs
  let b := side zs d xs
  let pred := Term.Apply (.Apply Term.str_suffixof a) b
  have h := (RuleProofs.eo_typeof_eq_bool_operands_not_stuck
    (__eo_typeof pred) (__eo_typeof (.Boolean false)) hTy).1
  change __eo_typeof_str_contains (__eo_typeof a) (__eo_typeof b) ≠ .Stuck at h
  obtain ⟨U, ha, hb⟩ := StrContainsReplCharSupport.eo_typeof_str_contains_args_of_ne_stuck _ _ h
  obtain ⟨haTy, hc, sa, haEval, haList⟩ := side_facts M hM ys c xs U
    hCmd.args.2.2.1 hCmd.args.2.1 hCmd.args.1 ha
  obtain ⟨hbTy, hd, sb, hbEval, hbList⟩ := side_facts M hM zs d xs U
    hCmd.args.2.2.2.2.1 hCmd.args.2.2.2.1 hCmd.args.1 hb
  have hPred : __smtx_typeof (__eo_to_smt pred) = .Bool := by
    change __smtx_typeof (.str_suffixof (__eo_to_smt a) (__eo_to_smt b)) = _
    rw [typeof_str_suffixof_eq, haTy, hbTy]
    simp [__smtx_typeof_seq_op_2_ret, native_ite, native_Teq]
  have hBool := RuleProofs.eo_has_bool_type_eq_of_same_smt_type pred (.Boolean false)
    hPred (by rw [hPred]; simp)
  refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _ hBool⟩
  intro hTrue
  obtain ⟨hLen, hNe⟩ := clash hc hd (hTrue _ (by simp)) (hTrue _ (by simp))
  have hBad : ¬ List.IsSuffix (native_unpack_seq sa) (native_unpack_seq sb) := by
    rw [haList, hbList, ← List.append_assoc, ← List.append_assoc,
      List.suffix_append_self_iff, List.suffix_append_inj_of_length_eq hLen]
    exact fun hh => hNe hh.2
  apply RuleProofs.eo_interprets_eq_of_rel M _ _ hBool
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (.str_suffixof (__eo_to_smt a) (__eo_to_smt b)))
    (__smtx_model_eval M (.Boolean false))
  rw [model_eval_str_suffixof_eq, haEval, hbEval, eval_false sa sb hBad,
    RuleProofs.model_eval_boolean_eq]
  exact RuleProofs.smt_value_rel_refl _
