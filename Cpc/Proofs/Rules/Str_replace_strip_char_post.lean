module

public import Cpc.Proofs.RuleSupport.StringRewriteSupport
import all Cpc.Proofs.RuleSupport.StringRewriteSupport
public import Cpc.Proofs.RuleSupport.StrStripCharSupport
import all Cpc.Proofs.RuleSupport.StrStripCharSupport

open Eo
open SmtEval
open Smtm
open StringRewriteSupport

set_option maxHeartbeats 10000000

private abbrev snoc (x c : Term) := mkConcat x (mkConcat c (.String []))

private abbrev lenOne (c : Term) :=
  mkEq (.Apply Term.str_len c) (.Numeral 1)

private abbrev noSuffix (t c pat : Term) :=
  mkEq (.Apply (.Apply Term.str_suffixof pat) (snoc t c)) (.Boolean false)

private theorem prog_info (t c pat r P Q : Term)
    (h : __eo_prog_str_replace_strip_char_post t c pat r (.pf P) (.pf Q) ≠ .Stuck) :
    P = lenOne c ∧ Q = noSuffix t c pat ∧
    __eo_prog_str_replace_strip_char_post t c pat r (.pf P) (.pf Q) =
      mkEq (replaceTerm (snoc t c) pat r) (snoc (replaceTerm t pat r) c) := by
  unfold __eo_prog_str_replace_strip_char_post at h
  split at h <;> try contradiction
  next hp hq =>
    cases hp
    cases hq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eqs_of_eo_requires_and4_eq_ne_stuck _ _ _ _ _ _ _ _ _ h
    refine ⟨rfl, rfl, ?_⟩
    simp [__eo_prog_str_replace_strip_char_post, __eo_requires, __eo_eq, __eo_and,
      SmtEval.native_ite, native_teq, native_and, native_not, mkEq, snoc, mkConcat, replaceTerm]

private theorem replace_snoc (xs : List SmtValue) (c : SmtValue) (pat r : List SmtValue)
    (h : ∀ ys, xs ++ [c] ≠ ys ++ pat) :
    native_seq_replace (xs ++ [c]) pat r = native_seq_replace xs pat r ++ [c] := by
  cases hc : native_seq_contains xs pat with
  | true =>
    exact StrEqReplSupport.native_seq_replace_append_of_indexof_nonneg
      xs pat r [c] (of_decide_eq_true hc)
  | false =>
    have hn := (StrStripCharSupport.native_seq_contains_strip_char_post xs c pat h).trans hc
    rw [StrEqReplSupport.native_seq_replace_eq_self_of_contains_false _ _ _ hn,
      StrEqReplSupport.native_seq_replace_eq_self_of_contains_false _ _ _ hc]

public theorem cmd_step_str_replace_strip_char_post_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_replace_strip_char_post args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_replace_strip_char_post args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_replace_strip_char_post args premises) := by
  intro hCmd _ hTy
  have hProg := term_ne_stuck_of_typeof_bool hTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons t args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons c args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons pat args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons r args =>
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
  change __eo_typeof (__eo_prog_str_replace_strip_char_post t c pat r (Proof.pf P) (Proof.pf Q)) = Term.Bool at hTy
  change StepRuleProperties M [P, Q] (__eo_prog_str_replace_strip_char_post t c pat r (Proof.pf P) (Proof.pf Q))
  obtain ⟨hP, hQ, hEq⟩ := prog_info t c pat r P Q (term_ne_stuck_of_typeof_bool hTy)
  rw [hEq] at hTy ⊢
  rw [hP, hQ]
  have h := (RuleProofs.eo_typeof_eq_bool_operands_not_stuck
    (__eo_typeof (replaceTerm (snoc t c) pat r)) (__eo_typeof (snoc (replaceTerm t pat r) c))
    hTy).1
  change __eo_typeof_str_replace (__eo_typeof (snoc t c)) (__eo_typeof pat)
    (__eo_typeof r) ≠ .Stuck at h
  obtain ⟨U, hxs, hp, hr⟩ := StrEqReplSupport.eo_typeof_str_replace_args_of_ne_stuck _ _ _ h
  obtain ⟨ht, hc'⟩ := StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
    t (mkConcat c (.String [])) U hxs
  obtain ⟨hc, he⟩ := StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
    c (.String []) U hc'
  have hChar : U = Term.Char := (Term.Apply.inj he.symm).2
  subst U
  have ht' := StrEqReplSupport.smtx_typeof_of_eo_seq t _ hCmd.args.1 ht
  have hc'' := StrEqReplSupport.smtx_typeof_of_eo_seq c _ hCmd.args.2.1 hc
  have hp' := StrEqReplSupport.smtx_typeof_of_eo_seq pat _ hCmd.args.2.2.1 hp
  have hr' := StrEqReplSupport.smtx_typeof_of_eo_seq r _ hCmd.args.2.2.2.1 hr
  have hTail := smt_typeof_str_concat_of_seq c (.String []) .Char hc'' rfl
  have hSrc := smt_typeof_str_concat_of_seq _ _ _ ht' hTail
  have hl := replace_type hSrc hp' hr'
  have hright := smt_typeof_str_concat_of_seq _ _ _ (replace_type ht' hp' hr') hTail
  have hb := RuleProofs.eo_has_bool_type_eq_of_same_smt_type _ _
    (hl.trans hright.symm) (by rw [hl]; simp)
  refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _ hb⟩
  intro hTrue
  obtain ⟨xs, hx⟩ := eval_packed M hM ht'
  obtain ⟨cs, hcs⟩ := eval_packed M hM hc''
  obtain ⟨ys, hy⟩ := eval_packed M hM hp'
  obtain ⟨zs, hz⟩ := eval_packed M hM hr'
  have hLen := RuleProofs.eo_interprets_eq_rel M (.Apply Term.str_len c) (.Numeral 1)
    (hTrue (lenOne c) (by simp))
  change RuleProofs.smt_value_rel (__smtx_model_eval M (.str_len (__eo_to_smt c)))
    (__smtx_model_eval M (.Numeral 1)) at hLen
  rw [smtx_eval_str_len_term_eq, hcs, model_eval_numeral_eq] at hLen
  obtain ⟨v, hv⟩ := StrStripCharSupport.len_one_of_eval _ hLen
  rw [Smtm.native_unpack_pack_seq] at hv
  subst cs
  have hs := eval_of_eq_boolean (x := .Apply (.Apply Term.str_suffixof pat) (snoc t c))
    (b := false) (hTrue (noSuffix t c pat) (by simp))
  have hSrcEval : __smtx_model_eval M (__eo_to_smt (snoc t c)) =
      SmtValue.Seq (native_pack_seq .Char (xs ++ [v])) := by
    change __smtx_model_eval M (.str_concat (__eo_to_smt t)
      (.str_concat (__eo_to_smt c) (.String []))) = _
    rw [model_eval_str_concat_eq, model_eval_str_concat_eq, hx, hcs, model_eval_string_eq]
    simp only [__smtx_model_eval_str_concat, native_seq_concat, elem_typeof_pack_seq,
      Smtm.native_unpack_pack_seq, show native_unpack_seq (native_pack_string []) = [] from rfl,
      List.append_nil]
    rfl
  change __smtx_model_eval M (.str_suffixof (__eo_to_smt pat) (__eo_to_smt (snoc t c))) = _ at hs
  rw [model_eval_str_suffixof_eq, hy, hSrcEval] at hs
  have hn := StrStripCharSupport.native_seq_not_suffix_of_eval _ _ .Char
    (elem_typeof_pack_seq _ _) (elem_typeof_pack_seq _ _) hs
  simp only [Smtm.native_unpack_pack_seq] at hn
  apply RuleProofs.eo_interprets_eq_of_rel M _ _ hb
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (.str_replace (__eo_to_smt (snoc t c)) (__eo_to_smt pat) (__eo_to_smt r)))
    (__smtx_model_eval M (.str_concat
      (.str_replace (__eo_to_smt t) (__eo_to_smt pat) (__eo_to_smt r))
      (.str_concat (__eo_to_smt c) (.String []))))
  rw [model_eval_str_replace_eq, hSrcEval, model_eval_str_concat_eq, model_eval_str_replace_eq,
    model_eval_str_concat_eq, hx, hcs, hy, hz, model_eval_string_eq]
  simp only [__smtx_model_eval_str_replace, __smtx_model_eval_str_concat, native_seq_concat,
    Smtm.native_unpack_pack_seq, elem_typeof_pack_seq,
    show native_unpack_seq (native_pack_string []) = [] from rfl, List.append_nil,
    replace_snoc xs v ys zs hn]
  exact RuleProofs.smt_value_rel_refl _
