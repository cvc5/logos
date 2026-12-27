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

private abbrev first (pat : Term) :=
  Term.Apply (.Apply (.Apply Term.str_substr pat) (.Numeral 0)) (.Numeral 1)

private abbrev noFirst (p pat : Term) :=
  mkEq (.Apply (.Apply Term.str_contains p) (first pat)) (.Boolean false)

private abbrev nilFor (p : Term) := __eo_nil Term.str_concat (__eo_typeof p)

private abbrev prepend (p t : Term) := mkConcat p (mkConcat t (nilFor p))

private theorem prog_info (p t pat r P : Term)
    (h : __eo_prog_str_replace_strip_prefix p t pat r (.pf P) ≠ .Stuck) :
    P = noFirst p pat ∧ __eo_prog_str_replace_strip_prefix p t pat r (.pf P) =
      mkEq (replaceTerm (prepend p t) pat r) (prepend p (replaceTerm t pat r)) := by
  unfold __eo_prog_str_replace_strip_prefix at h
  split at h <;> try contradiction
  next hp =>
    cases hp
    obtain ⟨rfl, rfl⟩ := eqs_of_eo_requires_and_eq_ne_stuck _ _ _ _ _ h
    have hBody := eo_requires_result_ne_stuck_of_ne_stuck _ _ _ h
    have hNil := eo_mk_apply_arg_ne_stuck_of_ne _ _
      (eo_mk_apply_arg_ne_stuck_of_ne _ _ (eo_mk_apply_arg_ne_stuck_of_ne _ _ hBody))
    refine ⟨rfl, ?_⟩
    simp [__eo_prog_str_replace_strip_prefix, __eo_requires, __eo_eq, __eo_and,
      SmtEval.native_ite, native_teq, native_and, native_not, mkEq, prepend, mkConcat,
      replaceTerm, nilFor, __eo_mk_apply]

private theorem replace_skip (p t pat r : List SmtValue)
    (h : native_seq_contains p (pat.take 1) = false) :
    native_seq_replace (p ++ t) pat r = p ++ native_seq_replace t pat r := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ht : native_seq_contains p (pat.take 1) = false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      exact Bool.noConfusion (h.symm.trans (RuleProofs.native_seq_contains_append_left [a] _ _ hc))
    have hPre : native_seq_prefix_eq pat (a :: (p ++ t)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hp
      obtain ⟨rest, hEq⟩ := (RuleProofs.native_seq_prefix_eq_iff _ _).mp hp
      cases pat with
      | nil => exact Bool.noConfusion (h.symm.trans (StrEqReplSupport.native_seq_contains_nil _))
      | cons b bs =>
        have hab : a = b := (List.cons.inj hEq).1
        subst b
        exact Bool.noConfusion (h.symm.trans (RuleProofs.native_seq_contains_of_decomp [] [a] p))
    rw [List.cons_append, StrStripCharSupport.native_seq_replace_strip_char_pre _ _ _ _ hPre,
      ih ht, List.cons_append]

public theorem cmd_step_str_replace_strip_prefix_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_replace_strip_prefix args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_replace_strip_prefix args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_replace_strip_prefix args premises) := by
  intro hCmd _ hTy
  have hProg := term_ne_stuck_of_typeof_bool hTy
  cases args with
  | nil => exact absurd rfl hProg
  | cons p args =>
  cases args with
  | nil => exact absurd rfl hProg
  | cons t args =>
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
  | cons _ _ => exact absurd rfl hProg
  | nil =>
  let P := __eo_state_proven_nth s i
  change __eo_typeof (__eo_prog_str_replace_strip_prefix p t pat r (Proof.pf P)) = Term.Bool at hTy
  change StepRuleProperties M [P] (__eo_prog_str_replace_strip_prefix p t pat r (Proof.pf P))
  obtain ⟨hP, hEq⟩ := prog_info p t pat r P (term_ne_stuck_of_typeof_bool hTy)
  rw [hEq] at hTy ⊢
  rw [hP]
  have h := (RuleProofs.eo_typeof_eq_bool_operands_not_stuck
    (__eo_typeof (replaceTerm (prepend p t) pat r))
    (__eo_typeof (prepend p (replaceTerm t pat r))) hTy).1
  change __eo_typeof_str_replace (__eo_typeof (prepend p t)) (__eo_typeof pat)
    (__eo_typeof r) ≠ .Stuck at h
  obtain ⟨U, hSrc, hPat, hR⟩ := StrEqReplSupport.eo_typeof_str_replace_args_of_ne_stuck _ _ _ h
  obtain ⟨hPfx, hTail⟩ := StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
    p (mkConcat t (nilFor p)) U hSrc
  have ht := (StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq t (nilFor p)
    U hTail).1
  have hp := StrEqReplSupport.smtx_typeof_of_eo_seq p _ hCmd.args.1 hPfx
  have ht' := StrEqReplSupport.smtx_typeof_of_eo_seq t _ hCmd.args.2.1 ht
  have hpat := StrEqReplSupport.smtx_typeof_of_eo_seq pat _ hCmd.args.2.2.1 hPat
  have hr := StrEqReplSupport.smtx_typeof_of_eo_seq r _ hCmd.args.2.2.2.1 hR
  have he := smt_typeof_nil_str_concat_typeof_of_smt_type_seq p _ hp
  have hl := replace_type
    (smt_typeof_str_concat_of_seq _ _ _ hp (smt_typeof_str_concat_of_seq _ _ _ ht' he)) hpat hr
  have hright := smt_typeof_str_concat_of_seq _ _ _ hp
    (smt_typeof_str_concat_of_seq _ _ _ (replace_type ht' hpat hr) he)
  have hb := RuleProofs.eo_has_bool_type_eq_of_same_smt_type _ _
    (hl.trans hright.symm) (by rw [hl]; simp)
  refine ⟨?_, RuleProofs.eo_has_smt_translation_of_has_bool_type _ hb⟩
  intro hTrue
  obtain ⟨ps, hps⟩ := eval_packed M hM hp
  obtain ⟨xs, hx⟩ := eval_packed M hM ht'
  obtain ⟨ys, hy⟩ := eval_packed M hM hpat
  obtain ⟨zs, hz⟩ := eval_packed M hM hr
  have hn := eval_of_eq_boolean (x := .Apply (.Apply Term.str_contains p) (first pat))
    (b := false) (hTrue (noFirst p pat) (by simp))
  change __smtx_model_eval M (.str_contains (__eo_to_smt p)
    (.str_substr (__eo_to_smt pat) (.Numeral 0) (.Numeral 1))) = _ at hn
  rw [StrContainsReplCharSupport.smtx_eval_str_contains_term_eq, model_eval_str_substr_eq,
    model_eval_numeral_eq, model_eval_numeral_eq, hps, hy] at hn
  have hSkip : native_seq_contains ps (ys.take 1) = false := by
    simp only [__smtx_model_eval_str_substr, __smtx_model_eval_str_contains,
      Smtm.native_unpack_pack_seq] at hn
    rw [← StrEqReplSupport.native_seq_extract_zero_nat_any]
    exact SmtValue.Boolean.inj hn
  have hNil := eval_nil_str_concat_typeof_of_smt_type_seq M p _ hp
  apply RuleProofs.eo_interprets_eq_of_rel M _ _ hb
  change RuleProofs.smt_value_rel
    (__smtx_model_eval M (.str_replace
      (.str_concat (__eo_to_smt p) (.str_concat (__eo_to_smt t) (__eo_to_smt (nilFor p))))
      (__eo_to_smt pat) (__eo_to_smt r)))
    (__smtx_model_eval M (.str_concat (__eo_to_smt p) (.str_concat
      (.str_replace (__eo_to_smt t) (__eo_to_smt pat) (__eo_to_smt r))
      (__eo_to_smt (nilFor p)))))
  rw [model_eval_str_replace_eq, model_eval_str_concat_eq, model_eval_str_concat_eq,
    model_eval_str_concat_eq, model_eval_str_concat_eq, model_eval_str_replace_eq,
    hps, hx, hy, hz, hNil]
  simp only [__smtx_model_eval_str_replace, __smtx_model_eval_str_concat, native_seq_concat,
    Smtm.native_unpack_pack_seq, elem_typeof_pack_seq, native_unpack_seq, List.append_nil,
    replace_skip ps xs ys zs hSkip]
  exact RuleProofs.smt_value_rel_refl _
