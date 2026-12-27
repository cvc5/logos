module

public import Cpc.Proofs.RuleSupport.StringRewriteSupport
import all Cpc.Proofs.RuleSupport.StringRewriteSupport

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

namespace StrReplaceOnePreProof

private abbrev op : Term := Term.UOp UserOp.str_concat

private abbrev concat (x y : Term) : Term :=
  Term.Apply (Term.Apply op x) y

private abbrev replace (x pat repl : Term) : Term :=
  Term.Apply (Term.Apply (Term.Apply Term.str_replace x) pat) repl

private abbrev lenPremise (pat : Term) : Term :=
  mkEq (Term.Apply (Term.Apply Term.leq (Term.Apply Term.str_len pat))
    (Term.Numeral 1)) (Term.Boolean true)

private abbrev containsPremise (t u : Term) : Term :=
  mkEq (Term.Apply (Term.Apply Term.str_contains t) u) (Term.Boolean true)

private abbrev nilFor (x : Term) : Term :=
  __eo_nil op (__eo_typeof x)

private abbrev endTail (t pfx : Term) : Term :=
  concat t (nilFor pfx)

private abbrev middleJoined (middle u pfx : Term) : Term :=
  __eo_list_concat op middle (endTail u pfx)

private abbrev leftTail (t middle pfx u : Term) : Term :=
  concat t (middleJoined middle u pfx)

private abbrev leftSource (t pfx middle u : Term) : Term :=
  __eo_list_concat op pfx (leftTail t middle pfx u)

private abbrev lhs (t pat repl pfx middle u : Term) : Term :=
  replace (leftSource t pfx middle u) pat repl

private abbrev coreSource (t pfx middle : Term) : Term :=
  StringRewriteSupport.prefixListSource pfx t middle

private abbrev coreReplace
    (t pat repl pfx middle : Term) : Term :=
  replace (coreSource t pfx middle) pat repl

private abbrev rhsTail
    (t pat repl pfx middle u : Term) : Term :=
  concat u (nilFor (coreReplace t pat repl pfx middle))

private abbrev rhs (t pat repl pfx middle u : Term) : Term :=
  concat (coreReplace t pat repl pfx middle)
    (rhsTail t pat repl pfx middle u)

private abbrev concl (t pat repl pfx middle u : Term) : Term :=
  Term.Apply (Term.Apply Term.eq (lhs t pat repl pfx middle u))
    (rhs t pat repl pfx middle u)

private abbrev endTailGenerated (t pfx : Term) : Term :=
  __eo_mk_apply (Term.Apply op t) (nilFor pfx)

private abbrev middleJoinedGenerated (middle u pfx : Term) : Term :=
  __eo_list_concat op middle (endTailGenerated u pfx)

private abbrev leftTailGenerated (t middle pfx u : Term) : Term :=
  __eo_mk_apply (Term.Apply op t)
    (middleJoinedGenerated middle u pfx)

private abbrev leftSourceGenerated (t pfx middle u : Term) : Term :=
  __eo_list_concat op pfx (leftTailGenerated t middle pfx u)

private abbrev lhsGenerated (t pat repl pfx middle u : Term) : Term :=
  __eo_mk_apply
    (__eo_mk_apply
      (__eo_mk_apply (Term.UOp UserOp.str_replace)
        (leftSourceGenerated t pfx middle u)) pat) repl

private abbrev coreSourceGenerated (t pfx middle : Term) : Term :=
  __eo_list_singleton_elim op
    (__eo_list_concat op pfx (Term.Apply (Term.Apply op t) middle))

private abbrev coreReplaceGenerated
    (t pat repl pfx middle : Term) : Term :=
  __eo_mk_apply
    (__eo_mk_apply
      (__eo_mk_apply (Term.UOp UserOp.str_replace)
        (coreSourceGenerated t pfx middle)) pat) repl

private abbrev rhsTailGenerated
    (t pat repl pfx middle u : Term) : Term :=
  __eo_mk_apply (Term.Apply op u)
    (__eo_nil op
      (__eo_typeof (coreReplaceGenerated t pat repl pfx middle)))

private abbrev rhsGenerated
    (t pat repl pfx middle u : Term) : Term :=
  __eo_mk_apply
    (__eo_mk_apply op (coreReplaceGenerated t pat repl pfx middle))
    (rhsTailGenerated t pat repl pfx middle u)

private abbrev bodyGenerated
    (t pat repl pfx middle u : Term) : Term :=
  __eo_mk_apply
    (__eo_mk_apply (Term.UOp UserOp.eq)
      (lhsGenerated t pat repl pfx middle u))
    (rhsGenerated t pat repl pfx middle u)

private theorem prog_info
    (t pat repl pfx middle u P Q : Term)
    (hProg : __eo_prog_str_replace_one_pre t pat repl pfx middle u
      (Proof.pf P) (Proof.pf Q) ≠ Term.Stuck) :
    P = lenPremise pat ∧ Q = containsPremise t u ∧
      __eo_prog_str_replace_one_pre t pat repl pfx middle u (Proof.pf P) (Proof.pf Q) =
        bodyGenerated t pat repl pfx middle u := by
  unfold __eo_prog_str_replace_one_pre at hProg
  split at hProg <;> try contradiction
  next hp hq =>
    cases hp
    cases hq
    obtain ⟨rfl, rfl, rfl⟩ := StrEqReplSupport.eqs_of_requires3_and_eq_true_not_stuck hProg
    refine ⟨rfl, rfl, ?_⟩
    simp [__eo_prog_str_replace_one_pre, __eo_requires, __eo_eq, __eo_and,
      SmtEval.native_ite, native_teq, SmtEval.native_not, native_and,
      bodyGenerated, lhsGenerated, leftSourceGenerated,
      leftTailGenerated, middleJoinedGenerated, endTailGenerated,
      coreSourceGenerated, coreReplaceGenerated, rhsGenerated,
      rhsTailGenerated]

private theorem seq_eval_of_type
    (M : SmtModel) (hM : model_wf M) (x : Term) (T : SmtType)
    (hxTy : __smtx_typeof (__eo_to_smt x) = SmtType.Seq T) :
    ∃ sx, __smtx_model_eval M (__eo_to_smt x) = SmtValue.Seq sx := by
  have hValTy :
      __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt x)) =
        SmtType.Seq T := by
    simpa [hxTy] using
      smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt x) (by
        unfold term_has_non_none_type
        rw [hxTy]
        simp)
  exact seq_value_canonical hValTy

private theorem type_and_facts
    (M : SmtModel) (hM : model_wf M)
    (t pat repl pfx middle u U : Term)
    (hUTrans : RuleProofs.eo_has_smt_translation u)
    (hUEoTy : __eo_typeof u = Term.Apply Term.Seq U)
    (hPfxList : __eo_is_list op pfx = Term.Boolean true)
    (hMiddleList : __eo_is_list op middle = Term.Boolean true)
    (hTTrans : RuleProofs.eo_has_smt_translation t)
    (hPatTrans : RuleProofs.eo_has_smt_translation pat)
    (hReplTrans : RuleProofs.eo_has_smt_translation repl)
    (hPfxTrans : RuleProofs.eo_has_smt_translation pfx)
    (hMiddleTrans : RuleProofs.eo_has_smt_translation middle)
    (hTEoTy : __eo_typeof t = Term.Apply Term.Seq U)
    (hPatEoTy : __eo_typeof pat = Term.Apply Term.Seq U)
    (hReplEoTy : __eo_typeof repl = Term.Apply Term.Seq U)
    (hPfxEoTy : __eo_typeof pfx = Term.Apply Term.Seq U)
    (hSourceEoTy : __eo_typeof (leftSource t pfx middle u) =
      Term.Apply Term.Seq U)
    (hMiddleRecEoTy :
      __eo_typeof (__eo_list_concat_rec middle (endTail u pfx)) =
        Term.Apply Term.Seq U)
    (hCoreSourceEoTy : __eo_typeof (coreSource t pfx middle) =
      Term.Apply Term.Seq U) :
    RuleProofs.eo_has_bool_type (concl t pat repl pfx middle u) ∧
      (eo_interprets M (lenPremise pat) true →
       eo_interprets M (containsPremise t u) true →
       eo_interprets M (concl t pat repl pfx middle u) true) := by
  let T := __eo_to_smt_type U
  have hLeftNe : leftSource t pfx middle u ≠ Term.Stuck :=
    StringRewriteSupport.term_ne_stuck_of_eo_typeof_seq _ U hSourceEoTy
  have hMiddleJoinedList0 :
      __eo_is_list op (middleJoined middle u pfx) = Term.Boolean true :=
    eo_is_list_tail_true_of_cons_self op t (middleJoined middle u pfx)
      (eo_list_concat_lists_of_ne_stuck _ _ _ hLeftNe).2
  have hMiddleNe : middleJoined middle u pfx ≠ Term.Stuck := by
    intro h
    rw [h] at hMiddleJoinedList0
    simp [__eo_is_list] at hMiddleJoinedList0
  have hTTy : __smtx_typeof (__eo_to_smt t) = SmtType.Seq T := by
    simpa [T] using StrEqReplSupport.smtx_typeof_of_eo_seq
      t U hTTrans hTEoTy
  have hPatTy : __smtx_typeof (__eo_to_smt pat) = SmtType.Seq T := by
    simpa [T] using StrEqReplSupport.smtx_typeof_of_eo_seq
      pat U hPatTrans hPatEoTy
  have hReplTy : __smtx_typeof (__eo_to_smt repl) = SmtType.Seq T := by
    simpa [T] using StrEqReplSupport.smtx_typeof_of_eo_seq
      repl U hReplTrans hReplEoTy
  have hPfxTy : __smtx_typeof (__eo_to_smt pfx) = SmtType.Seq T := by
    simpa [T] using StrEqReplSupport.smtx_typeof_of_eo_seq
      pfx U hPfxTrans hPfxEoTy
  have hUTy := StrEqReplSupport.smtx_typeof_of_eo_seq u U hUTrans hUEoTy
  rcases seq_eval_of_type M hM u T hUTy with ⟨su, hUEval⟩
  rcases seq_eval_of_type M hM t T hTTy with ⟨st, hTEval⟩
  rcases seq_eval_of_type M hM pat T hPatTy with ⟨spat, hPatEval⟩
  rcases seq_eval_of_type M hM repl T hReplTy with ⟨srepl, hReplEval⟩
  have hNilPfxTy :
      __smtx_typeof (__eo_to_smt (nilFor pfx)) = SmtType.Seq T :=
    smt_typeof_nil_str_concat_typeof_of_smt_type_seq pfx T hPfxTy
  have hNilPfxEval :
      __smtx_model_eval M (__eo_to_smt (nilFor pfx)) =
        SmtValue.Seq (SmtSeq.empty T) :=
    eval_nil_str_concat_typeof_of_smt_type_seq M pfx T hPfxTy
  have hNilPfxNil : __eo_is_list_nil op (nilFor pfx) =
      Term.Boolean true := by
    have hMatch := TranslationProofs.eo_to_smt_typeof_matches_translation
      pfx (by rw [hPfxTy]; exact seq_ne_none T)
    have hTy : __eo_to_smt_type (__eo_typeof pfx) = SmtType.Seq T := by
      rw [← hMatch, hPfxTy]
    exact strConcat_nil_is_list_nil_of_type hTy
  have hNilPfxList : __eo_is_list op (nilFor pfx) = Term.Boolean true :=
    eo_is_list_str_concat_nil_true_of_nil_true _ hNilPfxNil
  have hEndList : __eo_is_list op (endTail u pfx) = Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list op u (nilFor pfx)
      (by simp) hNilPfxList
  have hEndTy : __smtx_typeof (__eo_to_smt (endTail u pfx)) =
      SmtType.Seq T :=
    smt_typeof_str_concat_of_seq u (nilFor pfx) T hUTy hNilPfxTy
  let endOut := native_pack_seq (__smtx_elem_typeof_seq_value su)
    (native_unpack_seq su)
  have hEndEval :
      __smtx_model_eval M (__eo_to_smt (endTail u pfx)) =
        SmtValue.Seq endOut := by
    rw [smtx_model_eval_str_concat_term_eq, hUEval, hNilPfxEval]
    change SmtValue.Seq
        (native_pack_seq (__smtx_elem_typeof_seq_value su)
          (native_unpack_seq su ++ [])) = _
    rw [List.append_nil]
  have hEndTrans : RuleProofs.eo_has_smt_translation (endTail u pfx) := by
    unfold RuleProofs.eo_has_smt_translation
    rw [hEndTy]
    exact seq_ne_none T
  have hMiddleJoinedTy :
      __smtx_typeof (__eo_to_smt (middleJoined middle u pfx)) =
        SmtType.Seq T := by
    change __smtx_typeof
        (__eo_to_smt
          (__eo_list_concat (Term.UOp UserOp.str_concat) middle
            (endTail u pfx))) = SmtType.Seq T
    rw [StringRewriteSupport.list_concat_reduce middle (endTail u pfx)
      hMiddleList hEndList hMiddleNe]
    simpa [T] using
      StrLeqConcatNarySupport.smtx_typeof_list_concat_rec_of_eo_type
        middle (endTail u pfx) U hMiddleList hMiddleTrans
        hEndTrans hMiddleRecEoTy
  rcases StringRewriteSupport.list_concat_eval_prefix_of_translation
      M hM middle (endTail u pfx) endOut hMiddleList hEndList
      hMiddleTrans hEndEval hMiddleNe with
    ⟨smiddle, hMiddleEval, hMiddleUnpack⟩
  have hMiddleUnpack' : native_unpack_seq smiddle =
      StringRewriteSupport.listEvalPrefix M middle ++ native_unpack_seq su := by
    simpa [endOut, Smtm.native_unpack_pack_seq] using hMiddleUnpack
  have hLeftTailList : __eo_is_list op (leftTail t middle pfx u) =
      Term.Boolean true :=
    eo_is_list_cons_self_true_of_tail_list op t
      (middleJoined middle u pfx) (by simp)
      (StringRewriteSupport.list_concat_is_list middle (endTail u pfx)
        hMiddleList hEndList hMiddleNe)
  have hLeftTailTy :
      __smtx_typeof (__eo_to_smt (leftTail t middle pfx u)) =
        SmtType.Seq T :=
    smt_typeof_str_concat_of_seq t (middleJoined middle u pfx) T
      hTTy hMiddleJoinedTy
  let leftTailOut := native_pack_seq (__smtx_elem_typeof_seq_value st)
    (native_unpack_seq st ++ native_unpack_seq smiddle)
  have hLeftTailEval :
      __smtx_model_eval M (__eo_to_smt (leftTail t middle pfx u)) =
        SmtValue.Seq leftTailOut := by
    rw [smtx_model_eval_str_concat_term_eq, hTEval, hMiddleEval]
    rfl
  have hLeftSourceTy :
      __smtx_typeof (__eo_to_smt (leftSource t pfx middle u)) =
        SmtType.Seq T :=
    StringRewriteSupport.list_concat_has_seq_type pfx
      (leftTail t middle pfx u) T hPfxList hLeftTailList
      hPfxTy hLeftTailTy hLeftNe
  rcases StringRewriteSupport.list_concat_eval_prefix_of_translation
      M hM pfx (leftTail t middle pfx u) leftTailOut
      hPfxList hLeftTailList hPfxTrans hLeftTailEval hLeftNe with
    ⟨sleft, hLeftEval, hLeftUnpack⟩
  have hLeftUnpack' : native_unpack_seq sleft =
      (((StringRewriteSupport.listEvalPrefix M pfx ++ native_unpack_seq st) ++
          StringRewriteSupport.listEvalPrefix M middle) ++
        native_unpack_seq su) := by
    rw [hLeftUnpack]
    simp [leftTailOut, Smtm.native_unpack_pack_seq,
      hMiddleUnpack', List.append_assoc]
  rcases StringRewriteSupport.prefix_list_source_type_eval M hM
      pfx t middle (endTail u pfx) U st hPfxList hMiddleList
      (by simpa [T] using hPfxTy) hMiddleTrans
      (by simpa [T] using hTTy) hTEval hMiddleRecEoTy (by simp)
      hCoreSourceEoTy with
    ⟨score, hCoreTy, hCoreEval, hCoreUnpack⟩
  have hLhsTy := StringRewriteSupport.replace_type hLeftSourceTy hPatTy hReplTy
  have hCoreReplaceTy := StringRewriteSupport.replace_type hCoreTy hPatTy hReplTy
  let lhsOut := native_pack_seq (__smtx_elem_typeof_seq_value sleft)
    (native_seq_replace (native_unpack_seq sleft)
      (native_unpack_seq spat) (native_unpack_seq srepl))
  have hLhsEval :
      __smtx_model_eval M (__eo_to_smt (lhs t pat repl pfx middle u)) =
        SmtValue.Seq lhsOut := by
    change __smtx_model_eval M
        (SmtTerm.str_replace (__eo_to_smt (leftSource t pfx middle u))
          (__eo_to_smt pat) (__eo_to_smt repl)) = _
    rw [model_eval_str_replace_eq,
      hLeftEval, hPatEval, hReplEval]
    rfl
  let coreOut := native_pack_seq (__smtx_elem_typeof_seq_value score)
    (native_seq_replace (native_unpack_seq score)
      (native_unpack_seq spat) (native_unpack_seq srepl))
  have hCoreReplaceEval :
      __smtx_model_eval M
          (__eo_to_smt (coreReplace t pat repl pfx middle)) =
        SmtValue.Seq coreOut := by
    change __smtx_model_eval M
        (SmtTerm.str_replace (__eo_to_smt (coreSource t pfx middle))
          (__eo_to_smt pat) (__eo_to_smt repl)) = _
    rw [model_eval_str_replace_eq,
      hCoreEval, hPatEval, hReplEval]
    rfl
  have hNilCoreTy :
      __smtx_typeof
          (__eo_to_smt (nilFor (coreReplace t pat repl pfx middle))) =
        SmtType.Seq T :=
    smt_typeof_nil_str_concat_typeof_of_smt_type_seq _ T hCoreReplaceTy
  have hNilCoreEval :
      __smtx_model_eval M
          (__eo_to_smt (nilFor (coreReplace t pat repl pfx middle))) =
        SmtValue.Seq (SmtSeq.empty T) :=
    eval_nil_str_concat_typeof_of_smt_type_seq M _ T hCoreReplaceTy
  have hRhsTailTy :
      __smtx_typeof
          (__eo_to_smt (rhsTail t pat repl pfx middle u)) =
        SmtType.Seq T :=
    smt_typeof_str_concat_of_seq u _ T hUTy hNilCoreTy
  let rhsTailOut := native_pack_seq (__smtx_elem_typeof_seq_value su)
    (native_unpack_seq su)
  have hRhsTailEval :
      __smtx_model_eval M
          (__eo_to_smt (rhsTail t pat repl pfx middle u)) =
        SmtValue.Seq rhsTailOut := by
    rw [smtx_model_eval_str_concat_term_eq, hUEval, hNilCoreEval]
    change SmtValue.Seq
        (native_pack_seq (__smtx_elem_typeof_seq_value su)
          (native_unpack_seq su ++ [])) = _
    rw [List.append_nil]
  have hRhsTy : __smtx_typeof (__eo_to_smt (rhs t pat repl pfx middle u)) =
      SmtType.Seq T :=
    smt_typeof_str_concat_of_seq (coreReplace t pat repl pfx middle)
      (rhsTail t pat repl pfx middle u) T hCoreReplaceTy hRhsTailTy
  let rhsOut := native_pack_seq (__smtx_elem_typeof_seq_value coreOut)
    (native_unpack_seq coreOut ++ native_unpack_seq rhsTailOut)
  have hRhsEval :
      __smtx_model_eval M (__eo_to_smt (rhs t pat repl pfx middle u)) =
        SmtValue.Seq rhsOut := by
    rw [smtx_model_eval_str_concat_term_eq,
      hCoreReplaceEval, hRhsTailEval]
    rfl
  have hLeftSeqTy : __smtx_typeof_seq_value sleft = SmtType.Seq T := by
    have hValTy := smt_model_eval_preserves_type_of_non_none M hM
      (__eo_to_smt (leftSource t pfx middle u)) (by
        unfold term_has_non_none_type
        rw [hLeftSourceTy]
        simp)
    simpa [hLeftEval, hLeftSourceTy, __smtx_typeof_value] using hValTy
  have hCoreSeqTy : __smtx_typeof_seq_value score = SmtType.Seq T := by
    have hValTy := smt_model_eval_preserves_type_of_non_none M hM
      (__eo_to_smt (coreSource t pfx middle)) (by
        unfold term_has_non_none_type
        rw [hCoreTy]
        simp)
    simpa [hCoreEval, hCoreTy, __smtx_typeof_value] using hValTy
  have hLeftElem : __smtx_elem_typeof_seq_value sleft = T :=
    elem_typeof_seq_value_of_typeof_seq_value hLeftSeqTy
  have hCoreElem : __smtx_elem_typeof_seq_value score = T :=
    elem_typeof_seq_value_of_typeof_seq_value hCoreSeqTy
  have hCoreOutUnpack : native_unpack_seq coreOut =
      native_seq_replace (native_unpack_seq score)
        (native_unpack_seq spat) (native_unpack_seq srepl) := by
    simp [coreOut, Smtm.native_unpack_pack_seq]
  have hCoreOutElem : __smtx_elem_typeof_seq_value coreOut = T := by
    unfold coreOut
    rw [hCoreElem]
    exact elem_typeof_pack_seq T _
  have hRhsTailUnpack : native_unpack_seq rhsTailOut =
      native_unpack_seq su := by
    simp [rhsTailOut, Smtm.native_unpack_pack_seq]
  have hBool : RuleProofs.eo_has_bool_type (concl t pat repl pfx middle u) :=
    RuleProofs.eo_has_bool_type_eq_of_same_smt_type
      (lhs t pat repl pfx middle u) (rhs t pat repl pfx middle u)
      (by rw [hLhsTy, hRhsTy]) (by rw [hLhsTy]; simp)
  refine ⟨hBool, ?_⟩
  intro hLen hContains
  have hPatLen : (native_unpack_seq spat).length ≤ 1 := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hLen
    cases hLen with
    | intro_true _ hEval =>
      change __smtx_model_eval M (.eq (.leq (.str_len (__eo_to_smt pat))
        (.Numeral 1)) (.Boolean true)) = .Boolean true at hEval
      rw [smtx_eval_eq_term_eq, model_eval_leq_eq, smtx_eval_str_len_term_eq,
        hPatEval, model_eval_numeral_eq, RuleProofs.model_eval_boolean_eq] at hEval
      simpa [__smtx_model_eval_eq, __smtx_model_eval_leq, __smtx_model_eval_str_len,
        native_veq, native_zleq, native_seq_len] using hEval
  have hTU : native_seq_contains (native_unpack_seq st) (native_unpack_seq su) = true := by
    rw [RuleProofs.eo_interprets_iff_smt_interprets] at hContains
    cases hContains with
    | intro_true _ hEval =>
      change __smtx_model_eval M (.eq (.str_contains (__eo_to_smt t)
        (__eo_to_smt u)) (.Boolean true)) = .Boolean true at hEval
      rw [smtx_eval_eq_term_eq, StrContainsReplCharSupport.smtx_eval_str_contains_term_eq,
        hTEval, hUEval, RuleProofs.model_eval_boolean_eq] at hEval
      simpa [__smtx_model_eval_eq, __smtx_model_eval_str_contains, native_veq] using hEval
  have hNative :
      native_seq_replace (native_unpack_seq sleft)
          (native_unpack_seq spat) (native_unpack_seq srepl) =
        native_seq_replace (native_unpack_seq score)
            (native_unpack_seq spat) (native_unpack_seq srepl) ++
          native_unpack_seq su := by
    rw [hLeftUnpack', hCoreUnpack]
    exact StringRewriteSupport.native_seq_replace_append_contained
      _ _ _ _ _ _ hPatLen hTU
  have hOutEq : lhsOut = rhsOut := by
    unfold lhsOut rhsOut
    rw [hLeftElem, hCoreOutElem, hCoreOutUnpack,
      hRhsTailUnpack, hNative]
  exact RuleProofs.eo_interprets_eq_of_rel M
      (lhs t pat repl pfx middle u) (rhs t pat repl pfx middle u) hBool <| by
    rw [hLhsEval, hRhsEval, hOutEq]
    exact RuleProofs.smt_value_rel_refl _

end StrReplaceOnePreProof

public theorem cmd_step_str_replace_one_pre_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.str_replace_one_pre args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.str_replace_one_pre args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.str_replace_one_pre args premises) :=
by
  intro hCmdTrans _hPremisesBool hResultTy
  have hProg :
      __eo_cmd_step_proven s CRule.str_replace_one_pre args premises ≠
        Term.Stuck :=
    term_ne_stuck_of_typeof_bool hResultTy
  cases args with
  | nil => exact False.elim (hProg rfl)
  | cons a1 args =>
    cases args with
    | nil => exact False.elim (hProg rfl)
    | cons a2 args =>
      cases args with
      | nil => exact False.elim (hProg rfl)
      | cons a3 args =>
        cases args with
        | nil => exact False.elim (hProg rfl)
        | cons a4 args =>
          cases args with
          | nil => exact False.elim (hProg rfl)
          | cons a5 args =>
            cases args with
            | nil => exact False.elim (hProg rfl)
            | cons a6 args =>
            cases args with
            | cons _ _ => exact False.elim (hProg rfl)
            | nil =>
              cases premises with
              | nil => exact False.elim (hProg rfl)
              | cons n premises =>
                cases premises with
                | nil => exact False.elim (hProg rfl)
                | cons m premises =>
                cases premises with
                | cons _ _ => exact False.elim (hProg rfl)
                | nil =>
                  let P := __eo_state_proven_nth s n
                  let Q := __eo_state_proven_nth s m
                  have hTrans := hCmdTrans.args
                  change __eo_typeof
                      (__eo_prog_str_replace_one_pre a1 a2 a3 a4 a5 a6
                        (Proof.pf P) (Proof.pf Q)) = Term.Bool at hResultTy
                  have hProgLocal := term_ne_stuck_of_typeof_bool hResultTy
                  rcases StrReplaceOnePreProof.prog_info
                      a1 a2 a3 a4 a5 a6 P Q hProgLocal with
                    ⟨hPremShape, hContainsShape, hBodyEq⟩
                  have hBodyNe :
                      StrReplaceOnePreProof.bodyGenerated
                          a1 a2 a3 a4 a5 a6 ≠ Term.Stuck := by
                    rwa [hBodyEq] at hProgLocal
                  have hEqFunNe := eo_mk_apply_fun_ne_stuck_of_ne_stuck
                    _ _ hBodyNe
                  have hRhsGeneratedNe := eo_mk_apply_arg_ne_stuck_of_ne_stuck
                    _ _ hBodyNe
                  have hLhsGeneratedNe := eo_mk_apply_arg_ne_stuck_of_ne_stuck
                    _ _ hEqFunNe
                  have hLeft2Ne := eo_mk_apply_fun_ne_stuck_of_ne_stuck
                    _ _ hLhsGeneratedNe
                  have hLeft1Ne := eo_mk_apply_fun_ne_stuck_of_ne_stuck
                    _ _ hLeft2Ne
                  have hLeftSourceGeneratedNe :=
                    eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hLeft1Ne
                  have hOuterLists :=
                    RegexRewriteSupport.list_concat_lists_of_ne_stuck
                      (Term.UOp UserOp.str_concat) a4
                      (StrReplaceOnePreProof.leftTailGenerated a1 a5 a4 a6)
                      hLeftSourceGeneratedNe
                  have hLeftTailGeneratedNe :
                      StrReplaceOnePreProof.leftTailGenerated a1 a5 a4 a6 ≠
                        Term.Stuck := by
                    intro h
                    rw [h] at hOuterLists
                    simp [__eo_is_list] at hOuterLists
                  have hMiddleJoinedGeneratedNe :=
                    eo_mk_apply_arg_ne_stuck_of_ne_stuck
                      _ _ hLeftTailGeneratedNe
                  have hMiddleLists :=
                    RegexRewriteSupport.list_concat_lists_of_ne_stuck
                      (Term.UOp UserOp.str_concat) a5
                      (StrReplaceOnePreProof.endTailGenerated a6 a4)
                      hMiddleJoinedGeneratedNe
                  have hEndTailGeneratedNe :
                      StrReplaceOnePreProof.endTailGenerated a6 a4 ≠
                        Term.Stuck := by
                    intro h
                    rw [h] at hMiddleLists
                    simp [__eo_is_list] at hMiddleLists
                  have hNilPfxNe := eo_mk_apply_arg_ne_stuck_of_ne_stuck
                    _ _ hEndTailGeneratedNe
                  have hEndTailEq :
                      StrReplaceOnePreProof.endTailGenerated a6 a4 =
                        StrReplaceOnePreProof.endTail a6 a4 :=
                    eo_mk_apply_eq_apply_of_ne_stuck
                      _ _ hEndTailGeneratedNe
                  have hMiddleJoinedEq :
                      StrReplaceOnePreProof.middleJoinedGenerated a5 a6 a4 =
                        StrReplaceOnePreProof.middleJoined a5 a6 a4 := by
                    simp only [StrReplaceOnePreProof.middleJoinedGenerated,
                      StrReplaceOnePreProof.middleJoined]
                    rw [hEndTailEq]
                  have hLeftTailEq :
                      StrReplaceOnePreProof.leftTailGenerated a1 a5 a4 a6 =
                        StrReplaceOnePreProof.leftTail a1 a5 a4 a6 := by
                    unfold StrReplaceOnePreProof.leftTailGenerated
                      StrReplaceOnePreProof.leftTail
                      StrReplaceOnePreProof.concat
                    rw [eo_mk_apply_eq_apply_of_ne_stuck
                      _ _ hLeftTailGeneratedNe]
                    rw [hMiddleJoinedEq]
                  have hLeftSourceEq :
                      StrReplaceOnePreProof.leftSourceGenerated a1 a4 a5 a6 =
                        StrReplaceOnePreProof.leftSource a1 a4 a5 a6 := by
                    simp only [StrReplaceOnePreProof.leftSourceGenerated,
                      StrReplaceOnePreProof.leftSource]
                    rw [hLeftTailEq]
                  have hLhsEq :
                      StrReplaceOnePreProof.lhsGenerated a1 a2 a3 a4 a5 a6 =
                        StrReplaceOnePreProof.lhs a1 a2 a3 a4 a5 a6 := by
                    unfold StrReplaceOnePreProof.lhsGenerated
                      StrReplaceOnePreProof.lhs StrReplaceOnePreProof.replace
                    rw [eo_mk_apply_eq_apply_of_ne_stuck
                      _ _ hLhsGeneratedNe]
                    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hLeft2Ne]
                    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hLeft1Ne]
                    rw [hLeftSourceEq]
                  have hRhsFunNe := eo_mk_apply_fun_ne_stuck_of_ne_stuck
                    _ _ hRhsGeneratedNe
                  have hRhsTailGeneratedNe :=
                    eo_mk_apply_arg_ne_stuck_of_ne_stuck
                      _ _ hRhsGeneratedNe
                  have hCoreReplaceGeneratedNe :=
                    eo_mk_apply_arg_ne_stuck_of_ne_stuck _ _ hRhsFunNe
                  have hCoreReplace2Ne :=
                    eo_mk_apply_fun_ne_stuck_of_ne_stuck
                      _ _ hCoreReplaceGeneratedNe
                  have hCoreReplace1Ne :=
                    eo_mk_apply_fun_ne_stuck_of_ne_stuck
                      _ _ hCoreReplace2Ne
                  have hCoreSourceGeneratedNe :=
                    eo_mk_apply_arg_ne_stuck_of_ne_stuck
                      _ _ hCoreReplace1Ne
                  have hCoreSourceEq :
                      StrReplaceOnePreProof.coreSourceGenerated a1 a4 a5 =
                        StrReplaceOnePreProof.coreSource a1 a4 a5 := by
                    rfl
                  have hCoreReplaceEq :
                      StrReplaceOnePreProof.coreReplaceGenerated
                          a1 a2 a3 a4 a5 =
                        StrReplaceOnePreProof.coreReplace
                          a1 a2 a3 a4 a5 := by
                    unfold StrReplaceOnePreProof.coreReplaceGenerated
                      StrReplaceOnePreProof.coreReplace
                      StrReplaceOnePreProof.replace
                    rw [eo_mk_apply_eq_apply_of_ne_stuck
                      _ _ hCoreReplaceGeneratedNe]
                    rw [eo_mk_apply_eq_apply_of_ne_stuck
                      _ _ hCoreReplace2Ne]
                    rw [eo_mk_apply_eq_apply_of_ne_stuck
                      _ _ hCoreReplace1Ne]
                  have hNilCoreGeneratedNe :=
                    eo_mk_apply_arg_ne_stuck_of_ne_stuck
                      _ _ hRhsTailGeneratedNe
                  have hRhsTailEq :
                      StrReplaceOnePreProof.rhsTailGenerated
                          a1 a2 a3 a4 a5 a6 =
                        StrReplaceOnePreProof.rhsTail
                          a1 a2 a3 a4 a5 a6 := by
                    unfold StrReplaceOnePreProof.rhsTailGenerated
                      StrReplaceOnePreProof.rhsTail
                      StrReplaceOnePreProof.concat StrReplaceOnePreProof.nilFor
                    rw [eo_mk_apply_eq_apply_of_ne_stuck
                      _ _ hRhsTailGeneratedNe]
                    rw [hCoreReplaceEq]
                  have hRhsEq :
                      StrReplaceOnePreProof.rhsGenerated
                          a1 a2 a3 a4 a5 a6 =
                        StrReplaceOnePreProof.rhs a1 a2 a3 a4 a5 a6 := by
                    unfold StrReplaceOnePreProof.rhsGenerated
                      StrReplaceOnePreProof.rhs StrReplaceOnePreProof.concat
                    rw [eo_mk_apply_eq_apply_of_ne_stuck
                      _ _ hRhsGeneratedNe]
                    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hRhsFunNe]
                    rw [hCoreReplaceEq, hRhsTailEq]
                  have hBodyConcl :
                      StrReplaceOnePreProof.bodyGenerated
                          a1 a2 a3 a4 a5 a6 =
                        StrReplaceOnePreProof.concl a1 a2 a3 a4 a5 a6 := by
                    unfold StrReplaceOnePreProof.bodyGenerated
                      StrReplaceOnePreProof.concl
                    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hBodyNe]
                    rw [eo_mk_apply_eq_apply_of_ne_stuck _ _ hEqFunNe]
                    rw [hLhsEq, hRhsEq]
                  have hProgApply :
                      __eo_prog_str_replace_one_pre a1 a2 a3 a4 a5 a6
                          (Proof.pf P) (Proof.pf Q) =
                        StrReplaceOnePreProof.concl a1 a2 a3 a4 a5 a6 :=
                    hBodyEq.trans hBodyConcl
                  have hConclEoTy :
                      __eo_typeof
                          (StrReplaceOnePreProof.concl
                            a1 a2 a3 a4 a5 a6) = Term.Bool := by
                    rwa [← hProgApply]
                  have hEqOperands :
                      __eo_typeof
                          (StrReplaceOnePreProof.lhs a1 a2 a3 a4 a5 a6) =
                        __eo_typeof
                          (StrReplaceOnePreProof.rhs a1 a2 a3 a4 a5 a6) := by
                    change __eo_typeof_eq
                        (__eo_typeof
                          (StrReplaceOnePreProof.lhs a1 a2 a3 a4 a5 a6))
                        (__eo_typeof
                          (StrReplaceOnePreProof.rhs a1 a2 a3 a4 a5 a6)) =
                      Term.Bool at hConclEoTy
                    exact support_eo_typeof_eq_bool_operands_eq _ _
                      hConclEoTy
                  have hLhsTyNe :
                      __eo_typeof
                          (StrReplaceOnePreProof.lhs a1 a2 a3 a4 a5 a6) ≠
                        Term.Stuck := by
                    change __eo_typeof_eq
                        (__eo_typeof
                          (StrReplaceOnePreProof.lhs a1 a2 a3 a4 a5 a6))
                        (__eo_typeof
                          (StrReplaceOnePreProof.rhs a1 a2 a3 a4 a5 a6)) =
                      Term.Bool at hConclEoTy
                    exact (RuleProofs.eo_typeof_eq_bool_operands_not_stuck
                      _ _ hConclEoTy).1
                  change __eo_typeof_str_replace
                      (__eo_typeof
                        (StrReplaceOnePreProof.leftSource a1 a4 a5 a6))
                      (__eo_typeof a2) (__eo_typeof a3) ≠ Term.Stuck
                    at hLhsTyNe
                  rcases StrEqReplSupport.eo_typeof_str_replace_args_of_ne_stuck
                      _ _ _ hLhsTyNe with
                    ⟨U, hSourceEoTy, hA2EoTy, hA3EoTy⟩
                  have hLhsEoTy :
                      __eo_typeof
                          (StrReplaceOnePreProof.lhs a1 a2 a3 a4 a5 a6) =
                        Term.Apply Term.Seq U := by
                    change __eo_typeof_str_replace
                        (__eo_typeof
                          (StrReplaceOnePreProof.leftSource a1 a4 a5 a6))
                        (__eo_typeof a2) (__eo_typeof a3) =
                      Term.Apply Term.Seq U
                    rw [hSourceEoTy, hA2EoTy, hA3EoTy]
                    exact StrEqReplSupport.eo_typeof_str_replace_result_of_seq_args
                      U (by simpa [hSourceEoTy, hA2EoTy, hA3EoTy]
                        using hLhsTyNe)
                  have hRhsEoTy :
                      __eo_typeof
                          (StrReplaceOnePreProof.rhs a1 a2 a3 a4 a5 a6) =
                        Term.Apply Term.Seq U := by
                    rw [← hEqOperands]
                    exact hLhsEoTy
                  have hLeftTailList :
                      __eo_is_list (Term.UOp UserOp.str_concat)
                          (StrReplaceOnePreProof.leftTail a1 a5 a4 a6) =
                        Term.Boolean true := by
                    rw [← hLeftTailEq]
                    exact hOuterLists.2
                  have hEndList :
                      __eo_is_list (Term.UOp UserOp.str_concat)
                          (StrReplaceOnePreProof.endTail a6 a4) =
                        Term.Boolean true := by
                    rw [← hEndTailEq]
                    exact hMiddleLists.2
                  have hSourceRecEoTy :
                      __eo_typeof
                          (__eo_list_concat_rec a4
                            (StrReplaceOnePreProof.leftTail a1 a5 a4 a6)) =
                        Term.Apply Term.Seq U := by
                    rw [← StringRewriteSupport.list_concat_reduce a4
                      (StrReplaceOnePreProof.leftTail a1 a5 a4 a6)
                      hOuterLists.1 hLeftTailList
                      (StringRewriteSupport.term_ne_stuck_of_eo_typeof_seq
                        _ U hSourceEoTy)]
                    exact hSourceEoTy
                  have hLeftTailEoTy :=
                    StrConcatUnifySupport.eo_typeof_list_concat_rec_right_type_eq_seq
                      a4 (StrReplaceOnePreProof.leftTail a1 a5 a4 a6) U
                      hOuterLists.1 hSourceRecEoTy
                  have hLeftTailArgs :=
                    StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
                      a1 (StrReplaceOnePreProof.middleJoined a5 a6 a4)
                      U hLeftTailEoTy
                  have hMiddleJoinedEoTy := hLeftTailArgs.2
                  have hMiddleRecEoTy :
                      __eo_typeof
                          (__eo_list_concat_rec a5
                            (StrReplaceOnePreProof.endTail a6 a4)) =
                        Term.Apply Term.Seq U := by
                    rw [← StringRewriteSupport.list_concat_reduce a5
                      (StrReplaceOnePreProof.endTail a6 a4)
                      hMiddleLists.1 hEndList
                      (StringRewriteSupport.term_ne_stuck_of_eo_typeof_seq
                        _ U hMiddleJoinedEoTy)]
                    exact hMiddleJoinedEoTy
                  have hEndEoTy :=
                    StrConcatUnifySupport.eo_typeof_list_concat_rec_right_type_eq_seq
                      a5 (StrReplaceOnePreProof.endTail a6 a4) U
                      hMiddleLists.1 hMiddleRecEoTy
                  have hEndArgs :=
                    StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
                      a6 (StrReplaceOnePreProof.nilFor a4) U hEndEoTy
                  have hA4EoTy :=
                    StringRewriteSupport.source_typeof_eq_seq_of_str_concat_nil_typeof_eq_seq
                      a4 U hEndArgs.2
                  have hRhsArgs :=
                    StrConcatUnifySupport.eo_typeof_str_concat_args_of_result_seq
                      (StrReplaceOnePreProof.coreReplace a1 a2 a3 a4 a5)
                      (StrReplaceOnePreProof.rhsTail a1 a2 a3 a4 a5 a6)
                      U hRhsEoTy
                  have hCoreReplaceTyNe :
                      __eo_typeof
                          (StrReplaceOnePreProof.coreReplace
                            a1 a2 a3 a4 a5) ≠ Term.Stuck := by
                    rw [hRhsArgs.1]
                    intro h
                    cases h
                  change __eo_typeof_str_replace
                      (__eo_typeof
                        (StrReplaceOnePreProof.coreSource a1 a4 a5))
                      (__eo_typeof a2) (__eo_typeof a3) ≠ Term.Stuck
                    at hCoreReplaceTyNe
                  rcases StrEqReplSupport.eo_typeof_str_replace_args_of_ne_stuck
                      _ _ _ hCoreReplaceTyNe with
                    ⟨V, hCoreSourceV, hA2V, _hA3V⟩
                  have hVU : V = U := by
                    rw [hA2EoTy] at hA2V
                    exact ((Term.Apply.inj hA2V).2).symm
                  have hCoreSourceEoTy :
                      __eo_typeof
                          (StrReplaceOnePreProof.coreSource a1 a4 a5) =
                        Term.Apply Term.Seq U := by
                    simpa [hVU] using hCoreSourceV
                  have hBundle := StrReplaceOnePreProof.type_and_facts M hM
                    a1 a2 a3 a4 a5 a6 U hTrans.2.2.2.2.2.1 hEndArgs.1
                    hOuterLists.1 hMiddleLists.1
                    hTrans.1 hTrans.2.1 hTrans.2.2.1 hTrans.2.2.2.1 hTrans.2.2.2.2.1
                    hLeftTailArgs.1 hA2EoTy hA3EoTy hA4EoTy
                    hSourceEoTy hMiddleRecEoTy hCoreSourceEoTy
                  change StepRuleProperties M [P, Q]
                    (__eo_prog_str_replace_one_pre a1 a2 a3 a4 a5 a6 (Proof.pf P) (Proof.pf Q))
                  rw [hProgApply, hPremShape, hContainsShape]
                  exact ⟨fun hTrue => hBundle.2 (hTrue _ (by simp)) (hTrue _ (by simp)),
                    RuleProofs.eo_has_smt_translation_of_has_bool_type _ hBundle.1⟩
