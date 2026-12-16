module

public import Cpc.Proofs.RuleSupport.StringRewriteSupport
import all Cpc.Proofs.RuleSupport.StringRewriteSupport

public section

open Eo Smtm SmtEval
open StringRewriteSupport StrConcatClashSupport

namespace StrPrefixSuffixClashSupport

abbrev side (xs c ys : Term) : Term :=
  __eo_list_concat Term.str_concat xs (mkConcat c ys)

abbrev generated (op : UserOp) (a b : Term) : Term :=
  __eo_mk_apply (__eo_mk_apply Term.eq
    (__eo_mk_apply (__eo_mk_apply (.UOp op) a) b)) (.Boolean false)

abbrev result (op : UserOp) (a b : Term) :=
  mkEq (.Apply (.Apply (.UOp op) a) b) (.Boolean false)

theorem generated_eq (op : UserOp) (a b : Term) (h : generated op a b ≠ .Stuck) :
    generated op a b = result op a b := by
  have hf := eo_mk_apply_fun_ne_stuck_of_ne _ _ h
  have hp := eo_mk_apply_arg_ne_stuck_of_ne _ _ hf
  have hg := eo_mk_apply_fun_ne_stuck_of_ne _ _ hp
  unfold generated
  rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ h, eo_mk_apply_apply_eq_of_ne_stuck _ _ hf,
    eo_mk_apply_apply_eq_of_ne_stuck _ _ hp, eo_mk_apply_apply_eq_of_ne_stuck _ _ hg]

noncomputable def values (M : SmtModel) (x : Term) : List SmtValue :=
  match __smtx_model_eval M (__eo_to_smt x) with
  | .Seq sx => native_unpack_seq sx
  | _ => []

theorem side_facts (M : SmtModel) (hM : model_wf M) (xs c ys U : Term)
    (hx : RuleProofs.eo_has_smt_translation xs)
    (hc : RuleProofs.eo_has_smt_translation c)
    (hy : RuleProofs.eo_has_smt_translation ys)
    (ht : __eo_typeof (side xs c ys) = Term.Apply Term.Seq U) :
    __smtx_typeof (__eo_to_smt (side xs c ys)) = .Seq (__eo_to_smt_type U) ∧
    __smtx_model_eval M (__eo_to_smt c) =
      .Seq (native_pack_seq (__eo_to_smt_type U) (values M c)) ∧
    ∃ s, __smtx_model_eval M (__eo_to_smt (side xs c ys)) = .Seq s ∧
      native_unpack_seq s = listEvalPrefix M xs ++ (values M c ++ values M ys) := by
  have hn := term_ne_stuck_of_eo_typeof_seq _ _ ht
  obtain ⟨hxs, hys⟩ := eo_list_concat_lists_of_ne_stuck _ _ _ hn
  have hrec := list_concat_reduce xs (mkConcat c ys) hxs hys hn
  have ht' := ht
  unfold side at ht'
  rw [hrec] at ht'
  have hpair := StrConcatUnifySupport.eo_typeof_list_concat_rec_right_type_eq_seq
    xs _ U hxs ht'
  obtain ⟨hct, hyt⟩ := StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
    c ys U hpair
  have hc' := StrEqReplSupport.smtx_typeof_of_eo_seq c U hc hct
  have hy' := StrEqReplSupport.smtx_typeof_of_eo_seq ys U hy hyt
  have hz := smt_typeof_str_concat_of_seq _ _ _ hc' hy'
  refine ⟨?_, ?_⟩
  · unfold side
    rw [hrec]
    exact StrLeqConcatNarySupport.smtx_typeof_list_concat_rec_of_eo_type xs _ U hxs hx
      (by unfold RuleProofs.eo_has_smt_translation; rw [hz]; simp) ht'
  obtain ⟨cs, hcEval⟩ := eval_packed M hM hc'
  obtain ⟨tail, hyEval⟩ := eval_packed M hM hy'
  have hzEval : __smtx_model_eval M (__eo_to_smt (mkConcat c ys)) =
      .Seq (native_pack_seq (__eo_to_smt_type U) (cs ++ tail)) := by
    rw [smtx_model_eval_str_concat_term_eq, hcEval, hyEval]
    simp only [__smtx_model_eval_str_concat, native_seq_concat,
      elem_typeof_pack_seq, Smtm.native_unpack_pack_seq]
  obtain ⟨out, ho, hUnpack⟩ := list_concat_eval_prefix_of_translation M hM xs _ _
    hxs hys hx hzEval hn
  refine ⟨?_, out, ho, ?_⟩
  · simp only [values, hcEval, Smtm.native_unpack_pack_seq]
  · simpa only [values, hcEval, hyEval, Smtm.native_unpack_pack_seq] using hUnpack

theorem clash {M : SmtModel} {c d : Term} {T : SmtType}
    (hc : __smtx_model_eval M (__eo_to_smt c) = .Seq (native_pack_seq T (values M c)))
    (hd : __smtx_model_eval M (__eo_to_smt d) = .Seq (native_pack_seq T (values M d)))
    (hLen : eo_interprets M (concatClashLenPremise c d) true)
    (hNe : eo_interprets M (concatClashNePremise c d) true) :
    (values M c).length = (values M d).length ∧ values M c ≠ values M d := by
  constructor
  · simpa only [Smtm.native_unpack_pack_seq] using
      str_len_eq_unpack_length_eq M c d hLen _ _ hc hd
  intro heq
  have h := eval_of_eq_boolean (x := mkEq c d) (b := false) hNe
  change __smtx_model_eval M (.eq (__eo_to_smt c) (__eo_to_smt d)) = _ at h
  rw [smtx_eval_eq_term_eq, hc, hd, heq] at h
  simp [__smtx_model_eval_eq, native_veq] at h

end StrPrefixSuffixClashSupport
