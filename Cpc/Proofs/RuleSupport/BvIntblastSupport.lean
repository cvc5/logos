module

public import Cpc.Proofs.RuleSupport.BvIntblastEval
import all Cpc.Proofs.RuleSupport.BvIntblastEval

/-!
# Support for `bv_intblast_step`

`$bv_mk_intblast_step_term t` int-blasts a bit-vector term `t`. The main
invariant is `TermGoal`: if the result has a translation, it is an integer
term whose value is the unsigned value of `t`. `$bv_mk_intblast_step` and
`$bv_mk_intblast_step_non_bv` keep the type and the value of their argument.
-/

public section

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

namespace BvIntblastSupport

open BvToBoolSupport
open BvIntblastArith
open CongSupport

/-! ## Values of bit-vector terms -/

/-- The unsigned value of the bit-vector term `t` in `M`. -/
noncomputable def bvVal (M : SmtModel) (t : Term) : Int :=
  match __smtx_model_eval M (__eo_to_smt t) with
  | SmtValue.Binary _ x => x
  | _ => 0

theorem bvVal_of_eval {M : SmtModel} {t : Term} {n x : Int}
    (h : __smtx_model_eval M (__eo_to_smt t) = SmtValue.Binary n x) : bvVal M t = x := by
  simp [bvVal, h]

theorem eval_bv {M : SmtModel} (hM : model_wf M) {t : Term} {w : Nat}
    (h : ty t = SmtType.BitVec w) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Binary (w : Int) (bvVal M t) ∧
      Canon w (bvVal M t) := by
  rcases smt_eval_binary_of_smt_type_bitvec M hM _ w h with ⟨n, hEval, hCan⟩
  have hv : bvVal M t = n := bvVal_of_eval hEval
  refine ⟨by rw [hv, hEval]; rfl, ?_⟩
  rw [hv]
  have hc : (n : Int) = (n : Int) % 2 ^ w := by
    have h1 : native_int_pow2 (native_nat_to_int w) = 2 ^ w := pow2_nat w
    simpa [native_zeq, native_mod_total, h1] using hCan
  have hp := pow2_pos w
  exact ⟨by rw [hc]; exact Int.emod_nonneg _ (by omega), by rw [hc]; exact Int.emod_lt_of_pos _ hp⟩

theorem IntT.congr_wf {t : Term} {f g : SmtModel → Int} (h : IntT t f)
    (e : ∀ M, model_wf M → f M = g M) : IntT t g :=
  ⟨h.1, fun M hM => by rw [h.2 M hM, e M hM]⟩

theorem BoolT.congr_wf {t : Term} {f g : SmtModel → Bool} (h : BoolT t f)
    (e : ∀ M, model_wf M → f M = g M) : BoolT t g :=
  ⟨h.1, fun M hM => by rw [h.2 M hM, e M hM]⟩

/-- The width that the programs compute for a bit-vector term. -/
theorem bitwidth_eq {t : Term} {w : Nat} (h : ty t = SmtType.BitVec w) :
    __bv_bitwidth (__eo_typeof t) = Term.Numeral (w : Int) := by
  rw [TranslationProofs.eo_to_smt_type_eq_bitvec
    (TranslationProofs.eo_to_smt_type_typeof_of_smt_type t h (by simp))]
  rfl

/-- `$arith_eval_int_pow_2` is stuck on widths from `2^32` on. -/
theorem pow2T_big (n : Int) (X : Term) (h : ¬ n < 4294967296) :
    __eo_ite (__eo_is_z (Term.Numeral n))
        (__eo_ite (__eo_is_neg (Term.Numeral n)) (Term.Numeral 0)
          (__eo_pow (Term.Numeral 2) (Term.Numeral n))) X = Term.Stuck := by
  have hn : ¬ n < 0 := by omega
  simp [__eo_ite, __eo_is_z, __eo_is_z_internal, __eo_is_neg, __eo_pow, native_ite,
    native_teq, native_and, native_not, native_zlt_eq, native_zleq, hn, h]

/-! ## Arguments of translatable applications -/

/-- Operators whose arguments are ordinary terms. -/
def Plain (op : UserOp) : Prop :=
  op ≠ UserOp.forall ∧ op ≠ UserOp.exists ∧ op ≠ UserOp.lambda ∧ op ≠ UserOp.distinct

theorem tr_app2 {op : UserOp} (hs : Plain op) {a b : Term}
    (h : Tr (Term.Apply (Term.Apply (Term.UOp op) a) b)) : Tr a ∧ Tr b := by
  have H := spine_args_translatable (Term.UOp op) [a, b] (by simp)
    ⟨by simpa using hs.1, by simpa using hs.2.1, by simpa using hs.2.2.1,
      by simpa using hs.2.2.2⟩ h
  exact ⟨H a (by simp), H b (by simp)⟩

theorem tr_app3 {op : UserOp} (hs : Plain op) {a b c : Term}
    (h : Tr (Term.Apply (Term.Apply (Term.Apply (Term.UOp op) a) b) c)) :
    Tr a ∧ Tr b ∧ Tr c := by
  have H := spine_args_translatable (Term.UOp op) [a, b, c] (by simp)
    ⟨by simpa using hs.1, by simpa using hs.2.1, by simpa using hs.2.2.1,
      by simpa using hs.2.2.2⟩ h
  exact ⟨H a (by simp), H b (by simp), H c (by simp)⟩

theorem tr_mk2 {op : UserOp} (hs : Plain op) {a b : Term}
    (h : Tr (__eo_mk_apply (__eo_mk_apply (Term.UOp op) a) b)) :
    __eo_mk_apply (__eo_mk_apply (Term.UOp op) a) b =
        Term.Apply (Term.Apply (Term.UOp op) a) b ∧ Tr a ∧ Tr b := by
  have hN := ne_stuck_of_translation h
  have e : __eo_mk_apply (__eo_mk_apply (Term.UOp op) a) b =
      Term.Apply (Term.Apply (Term.UOp op) a) b := by
    rw [mk_apply_eq hN, mk_apply_eq (mk_apply_left_ne hN)]
  exact ⟨e, tr_app2 hs (e ▸ h)⟩

theorem tr_mk3 {op : UserOp} (hs : Plain op) {a b c : Term}
    (h : Tr (__eo_mk_apply (__eo_mk_apply (__eo_mk_apply (Term.UOp op) a) b) c)) :
    __eo_mk_apply (__eo_mk_apply (__eo_mk_apply (Term.UOp op) a) b) c =
        Term.Apply (Term.Apply (Term.Apply (Term.UOp op) a) b) c ∧ Tr a ∧ Tr b ∧ Tr c := by
  have hN := ne_stuck_of_translation h
  have hN2 := mk_apply_left_ne hN
  have e : __eo_mk_apply (__eo_mk_apply (__eo_mk_apply (Term.UOp op) a) b) c =
      Term.Apply (Term.Apply (Term.Apply (Term.UOp op) a) b) c := by
    rw [mk_apply_eq hN, mk_apply_eq hN2, mk_apply_eq (mk_apply_left_ne hN2)]
  exact ⟨e, tr_app3 hs (e ▸ h)⟩

theorem tr_bv {t : Term} {w : Nat} (h : ty t = SmtType.BitVec w) : Tr t := by
  show __smtx_typeof (__eo_to_smt t) ≠ SmtType.None
  rw [show __smtx_typeof (__eo_to_smt t) = SmtType.BitVec w from h]; simp

/-! ## Types of the arguments of bit-vector operators -/

theorem op1_inv {T : SmtType} {w : Nat} (h : __smtx_typeof_bv_op_1 T = SmtType.BitVec w) :
    T = SmtType.BitVec w := by
  cases T <;> simp_all [__smtx_typeof_bv_op_1]

theorem op2_inv {T U : SmtType} {w : Nat} (h : __smtx_typeof_bv_op_2 T U = SmtType.BitVec w) :
    T = SmtType.BitVec w ∧ U = SmtType.BitVec w := by
  cases T <;> cases U <;> simp [__smtx_typeof_bv_op_2, native_ite, native_nateq] at h ⊢
  split at h
  · rename_i he
    injection h with h
    exact ⟨h, he.symm.trans h⟩
  · cases h

theorem op2_ret_inv {T U V : SmtType} (h : __smtx_typeof_bv_op_2_ret T U V ≠ SmtType.None) :
    ∃ w, T = SmtType.BitVec w ∧ U = SmtType.BitVec w := by
  cases T <;> cases U <;> simp [__smtx_typeof_bv_op_2_ret, native_ite, native_nateq] at h ⊢
  exact h.1.symm

/-! ## The goals of the induction -/

/-- The int-blasted term of a bit-vector term has its unsigned value. -/
def TermGoal (t : Term) : Prop :=
  ∀ w : Nat, ty t = SmtType.BitVec w → Tr (__bv_mk_intblast_step_term t) →
    IntT (__bv_mk_intblast_step_term t) (fun M => bvVal M t)

/-! ## Constants, variables and opaque terms -/

theorem termGoal_leaf {t : Term}
    (he : __bv_mk_intblast_step_term t = __eo_ite (__eo_is_bin t) (__eo_to_z t)
      (__eo_requires (__eo_is_var t) (Term.Boolean false)
        (Term.Apply (Term.UOp UserOp._at_purify) (Term.Apply (Term.UOp UserOp.ubv_to_int) t)))) :
    TermGoal t := by
  intro w hTy hTr
  rw [he] at hTr ⊢
  rcases eo_ite_cases rfl (ne_stuck_of_translation hTr) with ⟨hc, hr⟩ | ⟨hc, hr⟩
  · rw [← hr] at hTr ⊢
    cases t <;> simp [__eo_is_bin, __eo_is_bin_internal, native_and, native_not, native_teq] at hc
    rename_i n x
    exact (intT_num x).congr_wf (fun M _ => (bvVal_of_eval (n := n) rfl).symm)
  · rw [← hr] at hTr ⊢
    rw [requires_eq (ne_stuck_of_translation hTr)]
    exact intT_purify_ubv hTy

/-! ## `bvnot` and `bvneg` -/

theorem termGoal_bvnot {a : Term} (ih : TermGoal a) :
    TermGoal (Term.Apply (Term.UOp UserOp.bvnot) a) := by
  intro w hTy hTr
  have ha : ty a = SmtType.BitVec w := op1_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_bvnot_eq, bitwidth_eq ha] at hTr ⊢
  by_cases hw : (w : Int) < 4294967296
  · rw [pow2T_num _ _ hw] at hTr ⊢
    obtain ⟨e, -, h2⟩ := tr_mk2 (by simp [Plain]) hTr
    rw [e]
    refine (intT_neg (intT_num _) (ih w ha h2)).congr_wf (fun M hM => ?_)
    obtain ⟨hE, hC⟩ := eval_bv hM ha
    rw [bvVal_of_eval (t := Term.Apply (Term.UOp UserOp.bvnot) a) (n := w)
      (x := native_mod_total (native_binary_not w (bvVal M a)) (native_int_pow2 w))
      (by simp only [__eo_to_smt, __smtx_model_eval, hE, __smtx_model_eval_bvnot]), sem_not hC]
    simp only [native_zplus, pow2_nat]; ring
  · rw [pow2T_big _ _ hw] at hTr
    exact absurd rfl (ne_stuck_of_translation hTr)

theorem termGoal_bvneg {a : Term} (ih : TermGoal a) :
    TermGoal (Term.Apply (Term.UOp UserOp.bvneg) a) := by
  intro w hTy hTr
  have ha : ty a = SmtType.BitVec w := op1_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_bvneg_eq, bitwidth_eq ha] at hTr ⊢
  by_cases hw : (w : Int) < 4294967296
  · rw [pow2T_num _ _ hw] at hTr ⊢
    obtain ⟨e, h1, -⟩ := tr_mk2 (by simp [Plain]) hTr
    rw [e]
    obtain ⟨e1, h11, -⟩ := tr_mk2 (by simp [Plain]) h1
    rw [e1]
    obtain ⟨e2, -, h2⟩ := tr_mk2 (by simp [Plain]) h11
    rw [e2]
    refine (intT_mod (intT_plus (intT_neg (intT_num _) (ih w ha h2))
      (intT_plus (intT_num 1) (intT_num 0))) (intT_num _)).congr_wf (fun M hM => ?_)
    obtain ⟨hE, hC⟩ := eval_bv hM ha
    rw [bvVal_of_eval (t := Term.Apply (Term.UOp UserOp.bvneg) a) (n := w)
      (x := native_mod_total (native_zneg (bvVal M a)) (native_int_pow2 w))
      (by simp only [__eo_to_smt, __smtx_model_eval, hE, __smtx_model_eval_bvneg]), sem_neg]
    simp only [native_zplus, pow2_nat]; ring_nf
  · rw [pow2T_big _ _ hw] at hTr
    exact absurd rfl (ne_stuck_of_translation hTr)

/-! ## `bvudiv` and `bvurem` -/

theorem termGoal_bvurem {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    TermGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvurem) a) b) := by
  intro w hTy hTr
  obtain ⟨ha, hb⟩ : ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
    op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_bvurem_eq] at hTr ⊢
  obtain ⟨e, h1, h2, h3⟩ := tr_mk3 (by simp [Plain]) hTr
  rw [e]
  obtain ⟨e1, h4, -⟩ := tr_mk2 (by simp [Plain]) h1
  obtain ⟨e2, -, -⟩ := tr_mk2 (by simp [Plain]) h3
  rw [e1, e2]
  have Ha := iha w ha h2
  have Hb := ihb w hb h4
  refine (intT_ite (boolT_eq_int Hb (intT_num 0)) Ha (intT_mod Ha Hb)).congr_wf (fun M hM => ?_)
  obtain ⟨hEa, hCa⟩ := eval_bv hM ha
  obtain ⟨hEb, hCb⟩ := eval_bv hM hb
  rw [bvVal_of_eval (t := Term.Apply (Term.Apply (Term.UOp UserOp.bvurem) a) b) (n := w)
    (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvurem]; rfl)]
  simp only [native_mod_total, native_ite, native_zeq, pow2_nat, decide_eq_true_eq]
  by_cases h0 : bvVal M b = 0
  · simp only [h0, ↓reduceIte, Int.emod_eq_of_lt hCa.1 hCa.2]
  · have hpos : 0 < bvVal M b := by have := hCb.1; omega
    simp only [h0, ↓reduceIte]
    exact (Int.emod_eq_of_lt (Int.emod_nonneg _ h0)
      (lt_trans (Int.emod_lt_of_pos _ hpos) hCb.2)).symm

theorem termGoal_bvudiv {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    TermGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvudiv) a) b) := by
  intro w hTy hTr
  obtain ⟨ha, hb⟩ : ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
    op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_bvudiv_eq, bitwidth_eq ha] at hTr ⊢
  obtain ⟨e, h1, h2, h3⟩ := tr_mk3 (by simp [Plain]) hTr
  rw [e]
  by_cases hw : (w : Int) < 4294967296
  · obtain ⟨e1, h4, -⟩ := tr_mk2 (by simp [Plain]) h1
    obtain ⟨e2, -, -⟩ := tr_mk2 (by simp [Plain]) h2
    obtain ⟨e3, h5, -⟩ := tr_mk2 (by simp [Plain]) h3
    rw [e1, e2, e3, pow2T_num _ _ hw]
    have Ha := iha w ha h5
    have Hb := ihb w hb h4
    refine (intT_ite (boolT_eq_int Hb (intT_num 0)) (intT_neg (intT_num _) (intT_num 1))
      (intT_div Ha Hb)).congr_wf (fun M hM => ?_)
    obtain ⟨hEa, hCa⟩ := eval_bv hM ha
    obtain ⟨hEb, hCb⟩ := eval_bv hM hb
    rw [bvVal_of_eval (t := Term.Apply (Term.Apply (Term.UOp UserOp.bvudiv) a) b) (n := w)
      (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvudiv]; rfl)]
    have hp := pow2_pos w
    simp only [native_mod_total, native_ite, native_zeq, native_binary_max, native_div_total,
      native_zplus, native_zneg, pow2_nat, decide_eq_true_eq]
    by_cases h0 : bvVal M b = 0
    · simp only [h0, ↓reduceIte]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring
    · simp only [h0, ↓reduceIte]
      exact (Int.emod_eq_of_lt (Int.ediv_nonneg hCa.1 hCb.1)
        (lt_of_le_of_lt (Int.ediv_le_self _ hCa.1) hCa.2)).symm
  · rw [pow2T_big _ _ hw] at h2
    exact absurd rfl (ne_stuck_of_translation h2)

/-! ## Boolean and other subterms -/

/-- The value of the Boolean term `t` in `M`. -/
noncomputable def boolVal (M : SmtModel) (t : Term) : Bool :=
  match __smtx_model_eval M (__eo_to_smt t) with
  | SmtValue.Boolean b => b
  | _ => false

/-- The value of the integer term `t` in `M`. -/
noncomputable def intVal (M : SmtModel) (t : Term) : Int :=
  match __smtx_model_eval M (__eo_to_smt t) with
  | SmtValue.Numeral n => n
  | _ => 0

theorem eval_boolVal {M : SmtModel} (hM : model_wf M) {t : Term} (h : ty t = SmtType.Bool) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean (boolVal M t) := by
  obtain ⟨b, hb⟩ := eval_bool_of_type M hM _ h
  simp [boolVal, hb]

theorem eval_intVal {M : SmtModel} (hM : model_wf M) {t : Term} (h : ty t = SmtType.Int) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Numeral (intVal M t) := by
  have hv : __smtx_typeof_value (__smtx_model_eval M (__eo_to_smt t)) = SmtType.Int := by
    have hp := smt_model_eval_preserves_type_of_non_none M hM (__eo_to_smt t)
      (by unfold term_has_non_none_type; rw [show __smtx_typeof (__eo_to_smt t) = _ from h]; simp)
    rw [hp]; exact h
  obtain ⟨n, hn⟩ := int_value_canonical hv
  simp [intVal, hn]

theorem rel_numeral_left {x : Int} {v : SmtValue}
    (h : RuleProofs.smt_value_rel (SmtValue.Numeral x) v) : v = SmtValue.Numeral x := by
  unfold RuleProofs.smt_value_rel at h
  simp [__smtx_model_eval_eq, native_veq] at h
  exact h.symm

/-- The int-blasted formula keeps the type and the value. -/
def StepGoal (f : Term) : Prop :=
  ty f = SmtType.Bool → Tr (__bv_mk_intblast_step f) → EqValid f (__bv_mk_intblast_step f)

/-- Int-blasting a term that is not a bit-vector keeps its type and value. -/
def NonBvGoal (t : Term) : Prop :=
  Tr t → Tr (__bv_mk_intblast_step_non_bv t) → EqValid t (__bv_mk_intblast_step_non_bv t)

theorem boolT_of_eqValid {f g : Term} (h : EqValid f g) (hf : ty f = SmtType.Bool) :
    BoolT g (fun M => boolVal M f) := by
  obtain ⟨⟨-, hT⟩, hV⟩ := (eqValid_iff f g).1 h
  refine ⟨hT ▸ hf, fun M hM => ?_⟩
  have := hV M hM
  rw [eval_boolVal hM hf] at this
  exact rel_boolean_left this

/-! ## `ite` and `bvcomp` -/

theorem ite_ty {C A B : SmtType} {w : Nat} (h : __smtx_typeof_ite C A B = SmtType.BitVec w) :
    C = SmtType.Bool ∧ A = SmtType.BitVec w ∧ B = SmtType.BitVec w := by
  obtain ⟨h1, h2, -⟩ := ite_inv (C := C) (A := A) (B := B) (by rw [h]; simp)
  subst h1 h2
  simp [__smtx_typeof_ite, native_ite, native_Teq] at h
  exact ⟨rfl, h, h⟩

theorem termGoal_ite {c a b : Term} (ihc : StepGoal c) (iha : TermGoal a) (ihb : TermGoal b) :
    TermGoal (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) a) b) := by
  intro w hTy hTr
  obtain ⟨hc, ha, hb⟩ : ty c = SmtType.Bool ∧ ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
    ite_ty (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_ite_eq] at hTr ⊢
  obtain ⟨e, h1, h2, h3⟩ := tr_mk3 (by simp [Plain]) hTr
  rw [e]
  refine (intT_ite (boolT_of_eqValid (ihc hc h1) hc) (iha w ha h2) (ihb w hb h3)).congr_wf
    (fun M hM => ?_)
  obtain ⟨hEa, -⟩ := eval_bv hM ha
  obtain ⟨hEb, -⟩ := eval_bv hM hb
  symm
  refine bvVal_of_eval (n := w) ?_
  simp only [__eo_to_smt, __smtx_model_eval, eval_boolVal hM hc, hEa, hEb]
  cases boolVal M c <;> rfl

theorem termGoal_bvite {c a b : Term} (ihc : TermGoal c) (iha : TermGoal a) (ihb : TermGoal b) :
    TermGoal (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.bvite) c) a) b) := by
  intro w hTy hTr
  obtain ⟨hc', ha, hb⟩ : __smtx_typeof (SmtTerm.eq (__eo_to_smt c) (SmtTerm.Binary 1 1)) =
      SmtType.Bool ∧ ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
    ite_ty (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  have hc : ty c = SmtType.BitVec 1 := by
    have h1 : __smtx_typeof (SmtTerm.Binary 1 1) = SmtType.BitVec 1 := rfl
    simp only [__smtx_typeof.eq_def (SmtTerm.eq _ _)] at hc'
    rw [h1] at hc'
    by_contra hne
    have hne' : ¬ __smtx_typeof (__eo_to_smt c) = SmtType.BitVec 1 := hne
    simp [__smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq, hne'] at hc'
  rw [bv_mk_intblast_step_term_bvite_eq] at hTr ⊢
  obtain ⟨e, h1, h2, h3⟩ := tr_mk3 (by simp [Plain]) hTr
  obtain ⟨e1, h4, -⟩ := tr_mk2 (by simp [Plain]) h1
  rw [e, e1]
  refine (intT_ite (boolT_eq_int (ihc 1 hc h4) (intT_num 1)) (iha w ha h2) (ihb w hb h3)).congr_wf
    (fun M hM => ?_)
  obtain ⟨hEc, -⟩ := eval_bv hM hc
  obtain ⟨hEa, -⟩ := eval_bv hM ha
  obtain ⟨hEb, -⟩ := eval_bv hM hb
  symm
  refine bvVal_of_eval (n := w) ?_
  simp only [__eo_to_smt, __smtx_model_eval, hEc, hEa, hEb]
  by_cases h : bvVal M c = 1 <;>
    simp [__smtx_model_eval_eq, native_veq, __smtx_model_eval_ite, h]

theorem termGoal_bvcomp {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    TermGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvcomp) a) b) := by
  intro w hTy hTr
  obtain ⟨n, ha, hb⟩ : ∃ n, ty a = SmtType.BitVec n ∧ ty b = SmtType.BitVec n := by
    refine op2_ret_inv (V := SmtType.BitVec 1) ?_
    have h : __smtx_typeof_bv_op_2_ret (ty a) (ty b) (SmtType.BitVec 1) = SmtType.BitVec w := by
      simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy
    rw [h]; simp
  rw [bv_mk_intblast_step_term_bvcomp_eq] at hTr ⊢
  obtain ⟨e, h1, -, -⟩ := tr_mk3 (by simp [Plain]) hTr
  obtain ⟨e1, h2, h3⟩ := tr_mk2 (by simp [Plain]) h1
  rw [e, e1]
  refine (intT_ite (boolT_eq_int (iha n ha h2) (ihb n hb h3)) (intT_num 1)
    (intT_num 0)).congr_wf (fun M hM => ?_)
  obtain ⟨hEa, -⟩ := eval_bv hM ha
  obtain ⟨hEb, -⟩ := eval_bv hM hb
  symm
  refine bvVal_of_eval (n := 1) ?_
  simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvcomp]
  by_cases h : bvVal M a = bvVal M b <;>
    simp [__smtx_model_eval_eq, native_veq, __smtx_model_eval_ite, h]

/-! ## `extract`, `sign_extend` and `int_to_bv` -/

theorem termGoal_extract {u l a : Term} (ih : TermGoal a) :
    TermGoal (Term.Apply (Term.UOp2 UserOp2.extract u l) a) := by
  intro w hTy hTr
  have h : __smtx_typeof_extract (__eo_to_smt u) (__eo_to_smt l) (ty a) = SmtType.BitVec w := by
    simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy
  obtain ⟨i, j, n, hu, hl, ha, h0j, hij, hw⟩ : ∃ (i j : Int) (n : Nat),
      __eo_to_smt u = SmtTerm.Numeral i ∧ __eo_to_smt l = SmtTerm.Numeral j ∧
      ty a = SmtType.BitVec n ∧ 0 ≤ j ∧ 0 < i + 1 + -j ∧ (i + 1 + -j).toNat = w := by
    unfold __smtx_typeof_extract at h
    split at h
    · rename_i i j n hu hl ha
      simp only [native_ite, native_zleq, native_zlt, native_zplus, native_zneg,
        native_int_to_nat] at h
      by_cases h1 : 0 ≤ j <;> [skip; simp [h1] at h]
      by_cases h2 : i < native_nat_to_int n <;> [skip; simp [h1, h2] at h]
      by_cases h3 : 0 < i + 1 + -j <;> [skip; simp [h1, h2, h3] at h]
      simp only [h1, h2, h3, decide_true, ↓reduceIte, SmtType.BitVec.injEq] at h
      exact ⟨i, j, n, hu, hl, ha, h1, h3, h⟩
    · simp at h
  obtain rfl := TranslationProofs.eo_to_smt_eq_numeral u i hu
  obtain rfl := TranslationProofs.eo_to_smt_eq_numeral l j hl
  rw [bv_mk_intblast_step_term_extract_eq] at hTr ⊢
  simp only [__eo_neg, __eo_add, native_zplus, native_zneg] at hTr ⊢
  obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) hTr
  obtain ⟨e1, h3, h4⟩ := tr_mk2 (by simp [Plain]) h1
  rw [e, e1]
  by_cases hj : j < 4294967296
  · by_cases hk : i + -j + 1 < 4294967296
    · rw [pow2T_num _ _ hj, pow2T_num _ _ hk]
      refine (intT_mod (intT_div (ih n ha h3) (intT_num _)) (intT_num _)).congr_wf
        (fun M hM => ?_)
      obtain ⟨hEa, -⟩ := eval_bv hM ha
      symm
      refine bvVal_of_eval (n := i + 1 + -j) ?_
      simp only [__eo_to_smt, __smtx_model_eval, hEa, __smtx_model_eval_extract, native_zplus,
        native_zneg, native_mod_total, native_binary_extract, native_div_total]
      rw [show i + -j + 1 = i + 1 + -j by ring]
    · rw [pow2T_big _ _ hk] at h2
      exact absurd rfl (ne_stuck_of_translation h2)
  · rw [pow2T_big _ _ hj] at h4
    exact absurd rfl (ne_stuck_of_translation h4)

theorem termGoal_int_to_bv {u i : Term} (ih : NonBvGoal i) :
    TermGoal (Term.Apply (Term.UOp1 UserOp1.int_to_bv u) i) := by
  intro w hTy hTr
  have h : __smtx_typeof_int_to_bv (__eo_to_smt u) (ty i) = SmtType.BitVec w := by
    simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy
  obtain ⟨k, hu, hi⟩ : ∃ k : Int, __eo_to_smt u = SmtTerm.Numeral k ∧ ty i = SmtType.Int := by
    unfold __smtx_typeof_int_to_bv at h
    split at h
    · exact ⟨_, by assumption, by assumption⟩
    · simp at h
  obtain rfl := TranslationProofs.eo_to_smt_eq_numeral u k hu
  rw [bv_mk_intblast_step_term_int_to_bv_eq] at hTr ⊢
  obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) hTr
  rw [e]
  by_cases hk : k < 4294967296
  · rw [pow2T_num _ _ hk]
    have hiT : Tr i := by
      show __smtx_typeof (__eo_to_smt i) ≠ SmtType.None
      rw [show __smtx_typeof (__eo_to_smt i) = SmtType.Int from hi]; simp
    obtain ⟨⟨-, hT⟩, hV⟩ := (eqValid_iff _ _).1 (ih hiT h1)
    have hE : ∀ M, model_wf M → __smtx_model_eval M (__eo_to_smt i) =
        SmtValue.Numeral (intVal M i) := fun M hM => eval_intVal hM hi
    have hI : IntT (__bv_mk_intblast_step_non_bv i) (fun M => intVal M i) :=
      ⟨hT ▸ hi, fun M hM => rel_numeral_left (hE M hM ▸ hV M hM)⟩
    refine (intT_mod hI (intT_num _)).congr_wf (fun M hM => ?_)
    symm
    refine bvVal_of_eval (n := k) ?_
    simp only [__eo_to_smt, __smtx_model_eval, hE M hM, __smtx_model_eval_int_to_bv,
      native_mod_total]
  · rw [pow2T_big _ _ hk] at h2
    exact absurd rfl (ne_stuck_of_translation h2)

/-! ## Operators over lists

The programs for these operators carry an accumulator. It may be dropped by
the program (for bit-vectors of width 0), so nothing is assumed about it
unless it has a translation. -/

/-- If `t` has a translation, it is an integer term with value `v`. -/
def CInt (t : Term) (v : SmtModel → Int) : Prop := Tr t → IntT t v

theorem not_app2_inv {t : Term} {op : UserOp}
    (h : ¬ ∃ a b, t = Term.Apply (Term.Apply (Term.UOp op) a) b) :
    ∀ a b, t = Term.Apply (Term.Apply (Term.UOp op) a) b → False :=
  fun a b e => h ⟨a, b, e⟩

theorem ne_stuck_of_bv {t : Term} {w : Nat} (h : ty t = SmtType.BitVec w) : t ≠ Term.Stuck :=
  ne_stuck_of_type h (by simp)

/-- A bit-vector term whose `eo::to_z` is a number is that constant. -/
theorem bvVal_of_to_z {t : Term} {w : Nat} {n : Int} (hTy : ty t = SmtType.BitVec w)
    (h : __eo_to_z t = Term.Numeral n) (M : SmtModel) : bvVal M t = n := by
  cases t with
  | Numeral x => exact absurd (show SmtType.Int = SmtType.BitVec w from hTy) (by simp)
  | Rational x => exact absurd (show SmtType.Real = SmtType.BitVec w from hTy) (by simp)
  | String x =>
      have h' : native_ite (native_string_valid x) (SmtType.Seq SmtType.Char) SmtType.None =
          SmtType.BitVec w := by
        simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy
      unfold native_ite at h'
      split at h' <;> simp at h'
  | Binary m x =>
      simp only [__eo_to_z, Term.Numeral.injEq] at h
      subst h
      exact bvVal_of_eval (n := m) rfl
  | _ => simp [__eo_to_z] at h

theorem add_spec : ∀ (n : Nat) (t : Term), sizeOf t < n →
    (∀ s, sizeOf s < sizeOf t → TermGoal s) →
    ∀ (w : Nat) (ac : Term) (A : SmtModel → Int), ty t = SmtType.BitVec w → CInt ac A →
      (∀ M, model_wf M → Canon w (A M)) → Tr (__bv_mk_intblast_step_add t ac) →
      IntT (__bv_mk_intblast_step_add t ac) (fun M => (A M + bvVal M t) % 2 ^ w)
  | 0, _, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, hn, ih, w, ac, A, hTy, hac, hA, hTr => by
      have hNe := ne_stuck_of_translation hTr
      have hacN : ac ≠ Term.Stuck := by
        rintro rfl; apply hNe; cases t <;> simp [__bv_mk_intblast_step_add]
      by_cases hs : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a) b
      · obtain ⟨a, b, rfl⟩ := hs
        obtain ⟨ha, hb⟩ : ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
          op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
        rw [bv_mk_intblast_step_add_cons_eq _ _ _ hacN, bitwidth_eq ha] at hTr ⊢
        refine (add_spec n b (by simp at hn; omega) (fun s hs => ih s (by simp; omega)) w _
          (fun M => (A M + bvVal M a) % 2 ^ w) hb (fun h => ?_)
          (fun M hM => ⟨Int.emod_nonneg _ (by have := pow2_pos w; omega),
            Int.emod_lt_of_pos _ (pow2_pos w)⟩) hTr).congr_wf ?_
        · obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) h
          have hw : (w : Int) < 4294967296 := by
            by_contra hw
            rw [pow2T_big _ _ hw] at h2
            exact absurd rfl (ne_stuck_of_translation h2)
          rw [e, pow2T_num _ _ hw]
          have e0 := mk_apply_eq (ne_stuck_of_translation h1)
          rw [e0] at h1 ⊢
          obtain ⟨h3, h4⟩ := tr_app2 (by simp [Plain]) h1
          obtain ⟨e1, h5, -⟩ := tr_mk2 (by simp [Plain]) h4
          rw [e1]
          refine (intT_mod (intT_plus (hac h3) (intT_plus
            (ih a (by simp; omega) w ha h5) (intT_num 0))) (intT_num _)).congr (fun M => ?_)
          simp only [pow2_nat, add_zero]
        · intro M hM
          obtain ⟨hEa, -⟩ := eval_bv hM ha
          obtain ⟨hEb, -⟩ := eval_bv hM hb
          rw [bvVal_of_eval (t := Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a) b) (n := w)
            (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvadd]; rfl)]
          simp only [native_mod_total, native_zplus, pow2_nat, Int.emod_add_emod, Int.add_emod_emod,
            add_assoc]
      · rw [bv_mk_intblast_step_add_nil_eq _ _ (ne_stuck_of_bv hTy) (not_app2_inv hs) hacN]
          at hTr hNe ⊢
        have hz := eo_requires_arg_eq_of_ne_stuck hNe
        rw [requires_eq hNe] at hTr ⊢
        refine (hac hTr).congr_wf (fun M hM => ?_)
        rw [bvVal_of_to_z hTy hz M, add_zero, Int.emod_eq_of_lt (hA M hM).1 (hA M hM).2]

theorem mul_spec : ∀ (n : Nat) (t : Term), sizeOf t < n →
    (∀ s, sizeOf s < sizeOf t → TermGoal s) →
    ∀ (w : Nat) (ac : Term) (A : SmtModel → Int), ty t = SmtType.BitVec w → CInt ac A →
      (∀ M, model_wf M → Canon w (A M)) → Tr (__bv_mk_intblast_step_mul t ac) →
      IntT (__bv_mk_intblast_step_mul t ac) (fun M => (A M * bvVal M t) % 2 ^ w)
  | 0, _, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, hn, ih, w, ac, A, hTy, hac, hA, hTr => by
      have hNe := ne_stuck_of_translation hTr
      have hacN : ac ≠ Term.Stuck := by
        rintro rfl; apply hNe; cases t <;> simp [__bv_mk_intblast_step_mul]
      by_cases hs : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a) b
      · obtain ⟨a, b, rfl⟩ := hs
        obtain ⟨ha, hb⟩ : ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
          op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
        rw [bv_mk_intblast_step_mul_cons_eq _ _ _ hacN, bitwidth_eq ha] at hTr ⊢
        refine (mul_spec n b (by simp at hn; omega) (fun s hs => ih s (by simp; omega)) w _
          (fun M => (A M * bvVal M a) % 2 ^ w) hb (fun h => ?_)
          (fun M hM => ⟨Int.emod_nonneg _ (by have := pow2_pos w; omega),
            Int.emod_lt_of_pos _ (pow2_pos w)⟩) hTr).congr_wf ?_
        · obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) h
          have hw : (w : Int) < 4294967296 := by
            by_contra hw
            rw [pow2T_big _ _ hw] at h2
            exact absurd rfl (ne_stuck_of_translation h2)
          rw [e, pow2T_num _ _ hw]
          have e0 := mk_apply_eq (ne_stuck_of_translation h1)
          rw [e0] at h1 ⊢
          obtain ⟨h3, h4⟩ := tr_app2 (by simp [Plain]) h1
          obtain ⟨e1, h5, -⟩ := tr_mk2 (by simp [Plain]) h4
          rw [e1]
          refine (intT_mod (intT_mult (hac h3) (intT_mult
            (ih a (by simp; omega) w ha h5) (intT_num 1))) (intT_num _)).congr (fun M => ?_)
          simp only [pow2_nat, mul_one]
        · intro M hM
          obtain ⟨hEa, -⟩ := eval_bv hM ha
          obtain ⟨hEb, -⟩ := eval_bv hM hb
          rw [bvVal_of_eval (t := Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a) b) (n := w)
            (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvmul]; rfl)]
          simp only [native_mod_total, native_zmult, pow2_nat]
          rw [Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod, mul_assoc,
            Int.mul_emod (A M) (bvVal M a * bvVal M b % 2 ^ w), Int.emod_emod_of_dvd _ (dvd_refl _),
            ← Int.mul_emod]
      · rw [bv_mk_intblast_step_mul_nil_eq _ _ (ne_stuck_of_bv hTy) (not_app2_inv hs) hacN]
          at hTr hNe ⊢
        have hz := eo_requires_arg_eq_of_ne_stuck hNe
        rw [requires_eq hNe] at hTr ⊢
        refine (hac hTr).congr_wf (fun M hM => ?_)
        rw [bvVal_of_to_z hTy hz M, mul_one, Int.emod_eq_of_lt (hA M hM).1 (hA M hM).2]

theorem termGoal_bvadd {a b : Term}
    (ih : ∀ s, sizeOf s < sizeOf (Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a) b) →
      TermGoal s) : TermGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a) b) := by
  intro w hTy hTr
  obtain ⟨ha, hb⟩ : ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
    op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_bvadd_eq] at hTr ⊢
  refine (add_spec _ b (Nat.lt_succ_self _) (fun s hs => ih s (by simp; omega)) w _ _ hb
    (ih a (by simp; omega) w ha) (fun M hM => (eval_bv hM ha).2) hTr).congr_wf (fun M hM => ?_)
  obtain ⟨hEa, -⟩ := eval_bv hM ha
  obtain ⟨hEb, -⟩ := eval_bv hM hb
  rw [bvVal_of_eval (t := Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a) b) (n := w)
    (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvadd]; rfl)]
  simp only [native_mod_total, native_zplus, pow2_nat]

theorem termGoal_bvmul {a b : Term}
    (ih : ∀ s, sizeOf s < sizeOf (Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a) b) →
      TermGoal s) : TermGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a) b) := by
  intro w hTy hTr
  obtain ⟨ha, hb⟩ : ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
    op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_bvmul_eq] at hTr ⊢
  refine (mul_spec _ b (Nat.lt_succ_self _) (fun s hs => ih s (by simp; omega)) w _ _ hb
    (ih a (by simp; omega) w ha) (fun M hM => (eval_bv hM ha).2) hTr).congr_wf (fun M hM => ?_)
  obtain ⟨hEa, -⟩ := eval_bv hM ha
  obtain ⟨hEb, -⟩ := eval_bv hM hb
  rw [bvVal_of_eval (t := Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a) b) (n := w)
    (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvmul]; rfl)]
  simp only [native_mod_total, native_zmult, pow2_nat]

/-! ### `concat` -/

theorem concat_ty {A B : SmtType} {w : Nat} (h : __smtx_typeof_concat A B = SmtType.BitVec w) :
    ∃ m n, A = SmtType.BitVec m ∧ B = SmtType.BitVec n ∧ w = m + n := by
  unfold __smtx_typeof_concat at h
  split at h
  · rename_i m n
    have h' : ((m : Int) + (n : Int)).toNat = w := SmtType.BitVec.inj h
    exact ⟨m, n, rfl, rfl, by omega⟩
  · simp at h

theorem eval_concat {M : SmtModel} (hM : model_wf M) {a b : Term} {m n : Nat}
    (ha : ty a = SmtType.BitVec m) (hb : ty b = SmtType.BitVec n) :
    bvVal M (Term.Apply (Term.Apply (Term.UOp UserOp.concat) a) b) =
      bvVal M a * 2 ^ n + bvVal M b := by
  obtain ⟨hEa, hCa⟩ := eval_bv hM ha
  obtain ⟨hEb, hCb⟩ := eval_bv hM hb
  have hC := canon_concat hCa hCb
  refine bvVal_of_eval (n := (m : Int) + n) ?_
  simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_concat, native_zplus,
    native_zmult, native_binary_concat, native_mod_total, pow2_nat]
  rw [show (m : Int) + n = ((m + n : Nat) : Int) by push_cast; rfl, pow2_nat,
    Int.emod_eq_of_lt hC.1 hC.2]

theorem concat_spec : ∀ (n : Nat) (t : Term), sizeOf t < n →
    (∀ s, sizeOf s < sizeOf t → TermGoal s) →
    ∀ (w : Nat) (ac : Term) (A : SmtModel → Int), ty t = SmtType.BitVec w → CInt ac A →
      Tr (__bv_mk_intblast_step_concat ac t) →
      IntT (__bv_mk_intblast_step_concat ac t) (fun M => A M * 2 ^ w + bvVal M t)
  | 0, _, hn, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, hn, ih, w, ac, A, hTy, hac, hTr => by
      have hNe := ne_stuck_of_translation hTr
      have hacN : ac ≠ Term.Stuck := by
        rintro rfl; apply hNe; simp [__bv_mk_intblast_step_concat]
      by_cases hs : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.concat) a) b
      · obtain ⟨a, b, rfl⟩ := hs
        obtain ⟨m, k, ha, hb, rfl⟩ := concat_ty (A := ty a) (B := ty b) (w := w)
          (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
        rw [bv_mk_intblast_step_concat_cons_eq _ _ _ hacN, bitwidth_eq ha] at hTr ⊢
        refine (concat_spec n b (by simp at hn; omega) (fun s hs => ih s (by simp; omega)) k _
          (fun M => A M * 2 ^ m + bvVal M a) hb (fun h => ?_) hTr).congr_wf ?_
        · obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) h
          obtain ⟨e1, h3, -⟩ := tr_mk2 (by simp [Plain]) h2
          rw [mk_apply_eq (ne_stuck_of_translation h1)] at h1
          obtain ⟨h4, h5⟩ := tr_app2 (by simp [Plain]) h1
          obtain ⟨e2, h6, -⟩ := tr_mk2 (by simp [Plain]) h5
          have hw : (m : Int) < 4294967296 := by
            by_contra hw
            rw [pow2T_big _ _ hw] at h6
            exact absurd rfl (ne_stuck_of_translation h6)
          rw [e, e1, mk_apply_of (by simp) (ne_stuck_of_translation h5), e2, pow2T_num _ _ hw]
          refine (intT_plus (intT_mult (hac h4) (intT_mult (intT_num _) (intT_num 1)))
            (intT_plus (ih a (by simp; omega) m ha h3) (intT_num 0))).congr (fun M => ?_)
          simp only [pow2_nat, mul_one, add_zero]
        · intro M hM
          rw [eval_concat hM ha hb, pow_add]; ring
      · by_cases h0 : t = Term.Binary 0 0
        · subst h0
          rw [bv_mk_intblast_step_concat_nil_eq _ hacN] at hTr ⊢
          have hw : w = 0 := by
            have h : SmtType.BitVec 0 = SmtType.BitVec w := hTy
            simpa using h.symm
          subst hw
          refine (hac hTr).congr (fun M => ?_)
          rw [bvVal_of_eval (t := Term.Binary 0 0) (n := 0) (x := 0) rfl]; simp
        · refine absurd ?_ hNe
          rw [__bv_mk_intblast_step_concat.eq_def]
          split <;> first | contradiction | rfl | exact absurd ⟨_, _, rfl⟩ hs | exact absurd rfl h0

theorem termGoal_concat {a b : Term}
    (ih : ∀ s, sizeOf s < sizeOf (Term.Apply (Term.Apply (Term.UOp UserOp.concat) a) b) →
      TermGoal s) : TermGoal (Term.Apply (Term.Apply (Term.UOp UserOp.concat) a) b) := by
  intro w hTy hTr
  obtain ⟨m, k, ha, hb, rfl⟩ := concat_ty (A := ty a) (B := ty b) (w := w)
    (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_concat_eq] at hTr ⊢
  refine (concat_spec _ b (Nat.lt_succ_self _) (fun s hs => ih s (by simp; omega)) k _ _ hb
    (ih a (by simp; omega) m ha) hTr).congr_wf (fun M hM => ?_)
  rw [eval_concat hM ha hb]

/-! ## `$iota` on large widths -/

theorem iotaT_big (w : Nat) (h : ¬ (w : Int) < 4294967296) :
    __eo_requires (__eo_is_neg (Term.Numeral w)) (Term.Boolean false)
        (__iota_rec (__eo_list_repeat (Term.UOp UserOp._at__at_TypedList_cons)
          (Term.Numeral 0) (Term.Numeral w)) (Term.Numeral 0)) = Term.Stuck := by
  have hr : __eo_list_repeat (Term.UOp UserOp._at__at_TypedList_cons) (Term.Numeral 0)
      (Term.Numeral w) = Term.Stuck := by
    simp only [__eo_list_repeat, native_ite, native_and, native_zlt_eq, h, decide_false,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hr]
  simp [__iota_rec, __eo_requires, native_ite]

/-! ## The arguments of the sum for `bvand` -/

theorem and_sum_ne {x y l ac : Term} (h : __bv_intblast_and_sum x y l ac ≠ Term.Stuck) :
    x ≠ Term.Stuck ∧ y ≠ Term.Stuck ∧ ac ≠ Term.Stuck := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;> rw [__bv_intblast_and_sum.eq_def] <;>
    (split <;> first | contradiction | rfl)

theorem andAcc_tr {x y ac : Term} {k : Int} (h : Tr (andAccT x y ac k)) :
    Tr ac ∧ Tr x ∧ Tr y := by
  obtain ⟨h1, h2⟩ := tr_app2 (op := UserOp.plus) (by simp [Plain]) h
  obtain ⟨h3, -⟩ := tr_app2 (op := UserOp.plus) (by simp [Plain]) h2
  obtain ⟨-, h4⟩ := tr_app2 (op := UserOp.mult) (by simp [Plain]) h3
  obtain ⟨h5, -⟩ := tr_app2 (op := UserOp.mult) (by simp [Plain]) h4
  obtain ⟨h6, -, -⟩ := tr_app3 (op := UserOp.ite) (by simp [Plain]) h5
  obtain ⟨h7, h8⟩ := tr_app2 (op := UserOp.and) (by simp [Plain]) h6
  obtain ⟨h9, -⟩ := tr_app2 (op := UserOp.and) (by simp [Plain]) h8
  have hb : ∀ {z P : Term}, Tr (Term.Apply (Term.Apply (Term.UOp UserOp.eq)
      (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total)
        (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) z) P)) (Term.Numeral 2)))
      (Term.Numeral 1)) → Tr z := fun h =>
    (tr_app2 (by simp [Plain]) (tr_app2 (by simp [Plain]) (tr_app2 (by simp [Plain]) h).1).1).1
  exact ⟨h1, hb h7, hb h9⟩

theorem and_sum_tr {x y : Term} : ∀ (n k : Nat) (ac : Term), k + n < 4294967296 →
    Tr (__bv_intblast_and_sum x y (rangeT k n) ac) → Tr ac ∧ (0 < n → Tr x ∧ Tr y)
  | 0, k, ac, _, h => by
      obtain ⟨hx, hy, ha⟩ := and_sum_ne (ne_stuck_of_translation h)
      rw [rangeT, bv_intblast_and_sum_nil_eq _ _ _ hx hy ha] at h
      exact ⟨h, fun h0 => absurd h0 (Nat.lt_irrefl _)⟩
  | n + 1, k, ac, hk, h => by
      obtain ⟨hx, hy, ha⟩ := and_sum_ne (ne_stuck_of_translation h)
      rw [rangeT, bv_intblast_and_sum_cons_eq _ _ _ _ _ hx hy ha,
        pow2T_num (k : Int) _ (by omega)] at h
      simp only [mk_apply_of, ne_eq, reduceCtorEq, not_false_eq_true] at h
      have h' : Tr (__bv_intblast_and_sum x y (rangeT ((k + 1 : Nat) : Int) n)
          (andAccT x y ac k)) := by push_cast; exact h
      obtain ⟨h1, -⟩ := and_sum_tr n (k + 1) _ (by omega) h'
      obtain ⟨h2, h3, h4⟩ := andAcc_tr h1
      exact ⟨h2, fun _ => ⟨h3, h4⟩⟩

theorem cint_and {x y : Term} {X Y : SmtModel → Int} (hx : CInt x X) (hy : CInt y Y) (w : Nat) :
    CInt (__bv_intblast_and x y (Term.Numeral w)) (fun M => andSum (X M) (Y M) w 0) := by
  intro h
  have hN := ne_stuck_of_translation h
  have hxN : x ≠ Term.Stuck := by
    rintro rfl; apply hN; rw [__bv_intblast_and.eq_def]
  have hyN : y ≠ Term.Stuck := by
    rintro rfl; apply hN; rw [__bv_intblast_and.eq_def]; split <;> first | contradiction | rfl
  by_cases hw : (w : Int) < 4294967296
  · have hw' : w < 4294967296 := by omega
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · rw [bv_intblast_and_main_eq _ _ _ hxN hyN (by simp), iotaT_eq 0 (by omega), rangeT,
        bv_intblast_and_sum_nil_eq _ _ _ hxN hyN (by simp)]
      exact (intT_num 0).congr (fun M => by simp [andSum])
    · have h' := h
      rw [bv_intblast_and_main_eq _ _ _ hxN hyN (by simp), iotaT_eq w hw'] at h'
      obtain ⟨-, h2⟩ := and_sum_tr w 0 _ (by omega) h'
      obtain ⟨h3, h4⟩ := h2 hpos
      exact intT_and (hx h3) (hy h4) w hw'
  · refine absurd ?_ hN
    rw [bv_intblast_and_main_eq _ _ _ hxN hyN (by simp), iotaT_big w hw]
    rw [__bv_intblast_and_sum.eq_def]; split <;> first | contradiction | rfl

theorem or_tr {x y : Term} {w : Nat} (h : Tr (__bv_intblast_or x y (Term.Numeral w))) :
    Tr x ∧ Tr y ∧ w < 4294967296 := by
  have hN := ne_stuck_of_translation h
  have hxN : x ≠ Term.Stuck := by
    rintro rfl; apply hN; rw [__bv_intblast_or.eq_def]
  have hyN : y ≠ Term.Stuck := by
    rintro rfl; apply hN; rw [__bv_intblast_or.eq_def]; split <;> first | contradiction | rfl
  rw [bv_intblast_or_main_eq _ _ _ hxN hyN (by simp)] at h
  obtain ⟨-, h1, h2⟩ := tr_mk2 (by simp [Plain]) h
  have hw : (w : Int) < 4294967296 := by
    by_contra hw
    rw [pow2T_big _ _ hw] at h2
    exact absurd rfl (ne_stuck_of_translation h2)
  obtain ⟨-, h3, -⟩ := tr_mk2 (by simp [Plain]) h1
  rw [mk_apply_eq (ne_stuck_of_translation h3)] at h3
  obtain ⟨h4, -⟩ := tr_app2 (by simp [Plain]) h3
  obtain ⟨h5, h6⟩ := tr_app2 (by simp [Plain]) h4
  exact ⟨h5, (tr_app2 (by simp [Plain]) h6).1, by omega⟩

theorem cint_or {x y : Term} {X Y : SmtModel → Int} (hx : CInt x X) (hy : CInt y Y) (w : Nat) :
    CInt (__bv_intblast_or x y (Term.Numeral w)) (fun M => orF (X M) (Y M) w) := fun h => by
  obtain ⟨h1, h2, hw⟩ := or_tr h
  exact intT_or (hx h1) (hy h2) w hw

/-! ## The bitwise operators -/

theorem apply_binary_ne {f x y z : Term} (h : __bv_intblast_apply_binary f x y z ≠ Term.Stuck) :
    x ≠ Term.Stuck ∧ y ≠ Term.Stuck := by
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> apply h <;> rw [__bv_intblast_apply_binary.eq_def] <;>
    (split <;> first | contradiction | rfl)

/-- What the proof needs to know about a bitwise operator `op` with formula `F`. -/
structure BitOp (op : UserOp) (F : Int → Int → Nat → Int) : Prop where
  cint : ∀ {x y : Term} {X Y : SmtModel → Int}, CInt x X → CInt y Y → ∀ w : Nat,
    CInt (__bv_intblast_apply_binary (Term.UOp op) x y (Term.Numeral w))
      (fun M => F (X M) (Y M) w)
  canon : ∀ {w : Nat} {x y : Int}, Canon w x → Canon w y → Canon w (F x y w)
  assoc : ∀ {w : Nat} {x y z : Int}, Canon w x → Canon w y → Canon w z →
    F (F x y w) z w = F x (F y z w) w
  shape : ∀ T : Term, StuckOrBin (__eo_nil (Term.UOp op) T)
  nil : ∀ {t : Term} {w : Nat}, ty t = SmtType.BitVec w →
    t = __eo_nil (Term.UOp op) (__eo_typeof t) → ∀ (M : SmtModel) {x : Int}, Canon w x →
    F x (bvVal M t) w = x
  tys : ∀ {a b : Term} {w : Nat},
    ty (Term.Apply (Term.Apply (Term.UOp op) a) b) = SmtType.BitVec w →
    ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w
  val : ∀ {M : SmtModel}, model_wf M → ∀ {a b : Term} {w : Nat}, ty a = SmtType.BitVec w →
    ty b = SmtType.BitVec w →
    bvVal M (Term.Apply (Term.Apply (Term.UOp op) a) b) = F (bvVal M a) (bvVal M b) w

theorem eo_typeof_bv {t : Term} {w : Nat} (h : ty t = SmtType.BitVec w) :
    __eo_typeof t = Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral (w : Int)) :=
  TranslationProofs.eo_to_smt_type_eq_bitvec
    (TranslationProofs.eo_to_smt_type_typeof_of_smt_type t h (by simp))

theorem to_bin_zero {w : Nat} (h : __eo_to_bin (Term.Numeral (w : Int)) (Term.Numeral 0) ≠
    Term.Stuck) : __eo_to_bin (Term.Numeral (w : Int)) (Term.Numeral 0) = Term.Binary w 0 := by
  have h0 : (0 : Int) ≤ w := by omega
  by_cases hw : (w : Int) < 4294967296
  · simp [__eo_to_bin, __eo_mk_binary, native_ite, native_and, native_zleq, native_zlt_eq, hw,
      native_mod_total]
  · refine absurd ?_ h
    simp [__eo_to_bin, native_ite, native_and, native_zleq, native_zlt_eq, hw]

theorem bitOp_and : BitOp UserOp.bvand (fun x y w => andSum x y w 0) where
  cint := fun {x y X Y} hx hy w h => by
    obtain ⟨h1, h2⟩ := apply_binary_ne (ne_stuck_of_translation h)
    rw [bv_intblast_apply_binary_bvand_eq _ _ _ h1 h2 (by simp)] at h ⊢
    exact cint_and hx hy w h
  canon := canon_and
  assoc := andSum_assoc
  shape := nil_bvand_shape
  nil := fun {t w} hTy h M x hx => by
    have hN := ne_stuck_of_bv hTy
    rw [eo_typeof_bv hTy, nil_bvand_eq _ (by simp)] at h
    simp only [__eo_nil_bvand] at h
    have hb : __eo_to_bin (Term.Numeral (w : Int)) (Term.Numeral 0) ≠ Term.Stuck := by
      intro hs; rw [hs] at h; exact hN h
    rw [to_bin_zero hb] at h
    simp only [__eo_not, sem_not (canon_zero w), sub_zero] at h
    rw [bvVal_of_eval (t := t) (n := w) (x := 2 ^ w - 1) (by rw [h]; rfl)]
    exact andSum_ones hx
  tys := fun hTy => op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  val := fun {M} hM {a b w} ha hb => by
    obtain ⟨hEa, hCa⟩ := eval_bv hM ha
    obtain ⟨hEb, hCb⟩ := eval_bv hM hb
    rw [← sem_and hCa hCb]
    exact bvVal_of_eval (n := w)
      (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvand])

theorem bitOp_or : BitOp UserOp.bvor orF where
  cint := fun {x y X Y} hx hy w h => by
    obtain ⟨h1, h2⟩ := apply_binary_ne (ne_stuck_of_translation h)
    rw [bv_intblast_apply_binary_bvor_eq _ _ _ h1 h2 (by simp)] at h ⊢
    exact cint_or hx hy w h
  canon := canon_or
  assoc := orF_assoc
  shape := nil_bvor_shape
  nil := fun {t w} hTy h M x hx => by
    have hN := ne_stuck_of_bv hTy
    rw [eo_typeof_bv hTy, nil_bvor_eq _ (by simp)] at h
    simp only [__eo_nil_bvor] at h
    have hb : __eo_to_bin (Term.Numeral (w : Int)) (Term.Numeral 0) ≠ Term.Stuck := by
      intro hs; rw [hs] at h; exact hN h
    rw [to_bin_zero hb] at h
    rw [bvVal_of_eval (t := t) (n := w) (x := 0) (by rw [h]; rfl)]
    exact orF_zero hx
  tys := fun hTy => op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  val := fun {M} hM {a b w} ha hb => by
    obtain ⟨hEa, hCa⟩ := eval_bv hM ha
    obtain ⟨hEb, hCb⟩ := eval_bv hM hb
    rw [← sem_or hCa hCb]
    exact bvVal_of_eval (n := w)
      (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvor])

theorem bitOp_xor : BitOp UserOp.bvxor xorF where
  cint := fun {x y X Y} hx hy w h => by
    obtain ⟨h1, h2⟩ := apply_binary_ne (ne_stuck_of_translation h)
    have h' := h
    rw [bv_intblast_apply_binary_bvxor_eq _ _ _ h1 h2 (by simp)] at h'
    obtain ⟨-, h3, -⟩ := tr_mk2 (by simp [Plain]) h'
    obtain ⟨-, h4, -⟩ := tr_mk2 (by simp [Plain]) h3
    obtain ⟨h5, h6, hw⟩ := or_tr h4
    exact intT_apply_xor (hx h5) (hy h6) w hw
  canon := canon_xor
  assoc := xorF_assoc
  shape := nil_bvxor_shape
  nil := fun {t w} hTy h M x hx => by
    have hN := ne_stuck_of_bv hTy
    rw [eo_typeof_bv hTy, nil_bvxor_eq _ (by simp)] at h
    simp only [__eo_nil_bvxor] at h
    have hb : __eo_to_bin (Term.Numeral (w : Int)) (Term.Numeral 0) ≠ Term.Stuck := by
      intro hs; rw [hs] at h; exact hN h
    rw [to_bin_zero hb] at h
    rw [bvVal_of_eval (t := t) (n := w) (x := 0) (by rw [h]; rfl)]
    exact xorF_zero hx
  tys := fun hTy => op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  val := fun {M} hM {a b w} ha hb => by
    obtain ⟨hEa, hCa⟩ := eval_bv hM ha
    obtain ⟨hEb, hCb⟩ := eval_bv hM hb
    rw [← sem_xor hCa hCb]
    exact bvVal_of_eval (n := w)
      (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvxor])

theorem bitwise_ne {bf t ac : Term} (h : __bv_mk_intblast_step_bitwise bf t ac ≠ Term.Stuck) :
    ac ≠ Term.Stuck := by
  rintro rfl; apply h; rw [__bv_mk_intblast_step_bitwise.eq_def]; split <;> first | contradiction | rfl

theorem bitwise_l1 {op : UserOp} {t ac : Term} (ht : t ≠ Term.Stuck) (hac : ac ≠ Term.Stuck) :
    __eo_l_1___bv_mk_intblast_step_bitwise (Term.UOp op) t ac =
      __eo_requires t (__eo_nil (Term.UOp op) (__eo_typeof t)) ac := by
  rw [__eo_l_1___bv_mk_intblast_step_bitwise.eq_def]; split <;> first | contradiction | rfl

theorem bitwise_spec {op : UserOp} {F : Int → Int → Nat → Int} (B : BitOp op F) :
    ∀ (n : Nat) (t : Term), sizeOf t < n → (∀ s, sizeOf s < sizeOf t → TermGoal s) →
    ∀ (w : Nat) (ac : Term) (A : SmtModel → Int), ty t = SmtType.BitVec w → CInt ac A →
      (∀ M, model_wf M → Canon w (A M)) →
      Tr (__bv_mk_intblast_step_bitwise (Term.UOp op) t ac) →
      IntT (__bv_mk_intblast_step_bitwise (Term.UOp op) t ac) (fun M => F (A M) (bvVal M t) w)
  | 0, _, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, hn, ih, w, ac, A, hTy, hac, hA, hTr => by
      have hNe := ne_stuck_of_translation hTr
      have hacN := bitwise_ne hNe
      have htN := ne_stuck_of_bv hTy
      have nilCase : __bv_mk_intblast_step_bitwise (Term.UOp op) t ac =
          __eo_l_1___bv_mk_intblast_step_bitwise (Term.UOp op) t ac →
          IntT (__bv_mk_intblast_step_bitwise (Term.UOp op) t ac)
            (fun M => F (A M) (bvVal M t) w) := fun he => by
        rw [he, bitwise_l1 htN hacN] at hTr hNe ⊢
        have hz := eo_requires_arg_eq_of_ne_stuck hNe
        rw [requires_eq hNe] at hTr ⊢
        exact (hac hTr).congr_wf (fun M hM => (B.nil hTy hz M (hA M hM)).symm)
      by_cases hs : ∃ h a b, t = Term.Apply (Term.Apply h a) b
      · obtain ⟨h, a, b, rfl⟩ := hs
        by_cases hh : h = Term.UOp op
        · subst hh
          obtain ⟨ha, hb⟩ := B.tys hTy
          have he : __bv_mk_intblast_step_bitwise (Term.UOp op)
              (Term.Apply (Term.Apply (Term.UOp op) a) b) ac =
              __bv_mk_intblast_step_bitwise (Term.UOp op) b
                (__bv_intblast_apply_binary (Term.UOp op) ac (__bv_mk_intblast_step_term a)
                  (Term.Numeral w)) := by
            rw [bv_mk_intblast_step_bitwise_cons_eq _ _ _ _ _ (by simp) hacN, bitwidth_eq ha]
            simp [__eo_eq, __eo_ite, native_ite, native_teq]
          rw [he] at hTr ⊢
          refine (bitwise_spec B n b (by simp at hn; omega) (fun s hs => ih s (by simp; omega)) w _
            _ hb (B.cint hac (ih a (by simp; omega) w ha) w)
            (fun M hM => B.canon (hA M hM) (eval_bv hM ha).2) hTr).congr_wf (fun M hM => ?_)
          rw [B.val hM ha hb]
          exact B.assoc (hA M hM) (eval_bv hM ha).2 (eval_bv hM hb).2
        · refine absurd ?_ hNe
          rw [bv_mk_intblast_step_bitwise_cons_eq _ _ _ _ _ (by simp) hacN, bitwise_l1 htN hacN]
          have hreq : __eo_requires (Term.Apply (Term.Apply h a) b)
              (__eo_nil (Term.UOp op) (__eo_typeof (Term.Apply (Term.Apply h a) b))) ac =
              Term.Stuck := by
            by_contra hc
            exact (apply_ne_nil (B.shape _)).2 (eo_requires_arg_eq_of_ne_stuck hc)
          rw [hreq]
          by_cases hS : h = Term.Stuck
          · subst hS; simp [__eo_eq, native_ite, native_teq]
          · have : __eo_eq (Term.UOp op) h = Term.Boolean false := by
              cases h <;> simp_all [__eo_eq, native_teq]
            simp [this, native_ite, native_teq]
      · refine nilCase ?_
        rw [__bv_mk_intblast_step_bitwise.eq_def]
        split <;> first | contradiction | rfl | exact absurd ⟨_, _, _, rfl⟩ hs

theorem termGoal_bitop {op : UserOp} {F : Int → Int → Nat → Int} (B : BitOp op F) {a b : Term}
    (he : __bv_mk_intblast_step_term (Term.Apply (Term.Apply (Term.UOp op) a) b) =
      __bv_mk_intblast_step_bitwise (Term.UOp op) b (__bv_mk_intblast_step_term a))
    (ih : ∀ s, sizeOf s < sizeOf (Term.Apply (Term.Apply (Term.UOp op) a) b) → TermGoal s) :
    TermGoal (Term.Apply (Term.Apply (Term.UOp op) a) b) := by
  intro w hTy hTr
  obtain ⟨ha, hb⟩ := B.tys hTy
  rw [he] at hTr ⊢
  refine (bitwise_spec B _ b (Nat.lt_succ_self _) (fun s hs => ih s (by simp; omega)) w _ _ hb
    (ih a (by simp; omega) w ha) (fun M hM => (eval_bv hM ha).2) hTr).congr_wf (fun M hM => ?_)
  rw [B.val hM ha hb]

/-! ## Shifts -/

theorem shift_rec_ne {x y L l z ac : Term}
    (h : __bv_intblast_shift_rec x y L l z ac ≠ Term.Stuck) :
    x ≠ Term.Stuck ∧ y ≠ Term.Stuck ∧ ac ≠ Term.Stuck := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;> rw [__bv_intblast_shift_rec.eq_def] <;>
    (split <;> first | contradiction | rfl)

theorem shift_rec_tr {x y : Term} (isLeft : Bool) (w : Nat) (hw : w < 4294967296) :
    ∀ (n k : Nat) (ac : Term), k + n < 4294967296 →
    Tr (__bv_intblast_shift_rec x y (Term.Boolean isLeft) (rangeT k n) (Term.Numeral w) ac) →
    Tr ac ∧ (0 < n → Tr x ∧ Tr y)
  | 0, k, ac, _, h => by
      obtain ⟨hx, hy, ha⟩ := shift_rec_ne (ne_stuck_of_translation h)
      rw [rangeT, bv_intblast_shift_rec_nil_eq _ _ _ _ _ hx hy (by simp) (by simp) ha] at h
      exact ⟨h, fun h0 => absurd h0 (Nat.lt_irrefl _)⟩
  | n + 1, k, ac, hk, h => by
      obtain ⟨hx, hy, ha⟩ := shift_rec_ne (ne_stuck_of_translation h)
      rw [rangeT, bv_intblast_shift_rec_cons_eq _ _ _ _ _ _ _ hx hy (by simp) (by simp) ha,
        pow2T_num (k : Int) _ (by omega), pow2T_num (w : Int) _ (by omega)] at h
      rw [show (k : Int) + 1 = ((k + 1 : Nat) : Int) by push_cast; rfl] at h
      obtain ⟨h1, -⟩ := shift_rec_tr isLeft w hw n (k + 1) _ (by omega) h
      have hN := ne_stuck_of_translation h1
      have e1 := mk_apply_eq hN
      have e2 := mk_apply_eq (mk_apply_left_ne hN)
      rw [e1, e2] at h1
      obtain ⟨h2, h3, h4⟩ := tr_app3 (op := UserOp.ite) (by simp [Plain]) h1
      refine ⟨h4, fun _ => ⟨?_, (tr_app2 (by simp [Plain]) h2).1⟩⟩
      cases isLeft
      · simp only [__eo_ite, native_ite, native_teq, Term.Boolean.injEq, Bool.false_eq_true,
          decide_false, ↓reduceIte, decide_true] at h3
        rw [mk_apply_eq (ne_stuck_of_translation h3)] at h3
        exact (tr_app2 (by simp [Plain]) h3).1
      · simp only [__eo_ite, native_ite, native_teq, decide_true, ↓reduceIte] at h3
        obtain ⟨-, h5, -⟩ := tr_mk2 (by simp [Plain]) h3
        rw [mk_apply_eq (ne_stuck_of_translation h5)] at h5
        exact (tr_app2 (by simp [Plain]) h5).1

theorem cint_shift {x y : Term} {X Y : SmtModel → Int} (hx : CInt x X) (hy : CInt y Y)
    (isLeft : Bool) (w : Nat) :
    CInt (__bv_intblast_shift x y (Term.Boolean isLeft) (Term.Numeral w))
      (fun M => shiftSum isLeft (X M) (Y M) w w 0) := by
  intro h
  have hN := ne_stuck_of_translation h
  have hxN : x ≠ Term.Stuck := by
    rintro rfl; apply hN; rw [__bv_intblast_shift.eq_def]
  have hyN : y ≠ Term.Stuck := by
    rintro rfl; apply hN; rw [__bv_intblast_shift.eq_def]; split <;> first | contradiction | rfl
  by_cases hw : (w : Int) < 4294967296
  · have hw' : w < 4294967296 := by omega
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · rw [bv_intblast_shift_main_eq _ _ _ _ hxN hyN (by simp) (by simp), iotaT_eq 0 (by omega),
        rangeT, bv_intblast_shift_rec_nil_eq _ _ _ _ _ hxN hyN (by simp) (by simp) (by simp)]
      exact (intT_num 0).congr (fun M => by simp [shiftSum])
    · have h' := h
      rw [bv_intblast_shift_main_eq _ _ _ _ hxN hyN (by simp) (by simp), iotaT_eq w hw'] at h'
      obtain ⟨-, h2⟩ := shift_rec_tr isLeft w hw' w 0 _ (by omega) h'
      obtain ⟨h3, h4⟩ := h2 hpos
      exact intT_shift (hx h3) (hy h4) isLeft w hw'
  · refine absurd ?_ hN
    rw [bv_intblast_shift_main_eq _ _ _ _ hxN hyN (by simp) (by simp), iotaT_big w hw]
    rw [__bv_intblast_shift_rec.eq_def]; split <;> first | contradiction | rfl

theorem termGoal_bvshl {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    TermGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvshl) a) b) := by
  intro w hTy hTr
  obtain ⟨ha, hb⟩ : ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
    op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_bvshl_eq, bitwidth_eq ha] at hTr ⊢
  refine (cint_shift (iha w ha) (ihb w hb) true w hTr).congr_wf (fun M hM => ?_)
  obtain ⟨hEa, hCa⟩ := eval_bv hM ha
  obtain ⟨hEb, hCb⟩ := eval_bv hM hb
  rw [← sem_shl hCa hCb]
  symm
  exact bvVal_of_eval (n := w)
    (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvshl])

theorem termGoal_bvlshr {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    TermGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvlshr) a) b) := by
  intro w hTy hTr
  obtain ⟨ha, hb⟩ : ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
    op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_bvlshr_eq, bitwidth_eq ha] at hTr ⊢
  refine (cint_shift (iha w ha) (ihb w hb) false w hTr).congr_wf (fun M hM => ?_)
  obtain ⟨hEa, hCa⟩ := eval_bv hM ha
  obtain ⟨hEb, hCb⟩ := eval_bv hM hb
  rw [← sem_lshr hCa hCb]
  symm
  exact bvVal_of_eval (n := w)
    (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_bvlshr])

theorem canon_lshr {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    Canon w (shiftSum false x y w w 0) := by
  rw [← sem_lshr hx hy]
  simp only [native_mod_total, pow2_nat]
  have := pow2_pos w
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ this⟩

/-- The semantics of `bvashr` on values. -/
theorem eval_bvashr {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    __smtx_model_eval_bvashr (SmtValue.Binary (w : Int) x) (SmtValue.Binary (w : Int) y) =
      SmtValue.Binary (w : Int) (ashrF x y w) := by
  have hl : __smtx_model_eval_bvlshr (SmtValue.Binary (w : Int) x) (SmtValue.Binary (w : Int) y) =
      SmtValue.Binary (w : Int) (shiftSum false x y w w 0) := by
    simp only [__smtx_model_eval_bvlshr, sem_lshr hx hy]
  have hn : __smtx_model_eval_bvnot (__smtx_model_eval_bvlshr
      (__smtx_model_eval_bvnot (SmtValue.Binary (w : Int) x)) (SmtValue.Binary (w : Int) y)) =
      SmtValue.Binary (w : Int) (2 ^ w - 1 - shiftSum false (2 ^ w - 1 - x) y w w 0) := by
    simp only [__smtx_model_eval_bvnot, __smtx_model_eval_bvlshr, sem_not hx,
      sem_lshr (canon_not hx) hy, sem_not (canon_lshr (canon_not hx) hy)]
  simp only [__smtx_model_eval_bvashr, hl, hn]
  cases w with
  | zero =>
      have h0 : x = 0 := by have h1 := hx.1; have h2 := hx.2; simp at h2; omega
      subst h0
      have hp : native_int_pow2 (-1) = 0 := pow2_neg (by omega)
      simp [__smtx_bv_sizeof_value, __smtx_model_eval__, __smtx_model_eval_extract, native_zplus,
        native_zneg, native_mod_total, native_binary_extract, native_div_total,
        __smtx_model_eval_eq, native_veq, __smtx_model_eval_ite, ashrF, shiftSum, hp]
  | succ w =>
      have hs := sign_bit hx
      have hz : (((w + 1 : Nat) : Int) + -1) = (w : Int) := by push_cast; ring
      have h1 : native_int_pow2 1 = 2 := by have := pow2_nat 1; simpa using this
      simp only [__smtx_bv_sizeof_value, __smtx_model_eval__, __smtx_model_eval_extract,
        native_zplus, native_zneg, native_mod_total, native_binary_extract, native_div_total, hz,
        show (w : Int) + 1 + -(w : Int) = 1 by ring, h1, pow2_nat, hs, ashrF, pow2_pred]
      by_cases h : x < 2 ^ w <;>
        simp [h, __smtx_model_eval_eq, native_veq, __smtx_model_eval_ite]

theorem termGoal_bvashr {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    TermGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvashr) a) b) := by
  intro w hTy hTr
  obtain ⟨ha, hb⟩ : ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w :=
    op2_inv (by simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy)
  rw [bv_mk_intblast_step_term_bvashr_eq, bitwidth_eq ha] at hTr ⊢
  obtain ⟨e, h1, h2, h3⟩ := tr_mk3 (by simp [Plain]) hTr
  rw [e]
  by_cases hw : (w : Int) < 4294967296
  · rw [pow2T_num (w : Int) _ hw] at h3 ⊢
    simp only [__eo_add, native_zplus] at h1 h3 ⊢
    rw [pow2T_num ((w : Int) + -1) _ (by omega)] at h1 ⊢
    obtain ⟨e1, h4, -⟩ := tr_mk2 (by simp [Plain]) h1
    obtain ⟨e2, -, h5⟩ := tr_mk2 (by simp [Plain]) h3
    rw [e1, e2]
    have Ha := iha w ha h4
    have Hm := intT_num (native_int_pow2 (w : Int) + -1)
    have Hn : CInt (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg)
        (Term.Numeral (native_int_pow2 (w : Int) + -1))) (__bv_mk_intblast_step_term a))
        (fun M => native_int_pow2 (w : Int) + -1 - bvVal M a) := fun h => by
      obtain ⟨e3, -, -⟩ := tr_mk2 (by simp [Plain]) h
      rw [e3]; exact intT_neg Hm Ha
    refine (intT_ite (boolT_lt Ha (intT_num _)) (cint_shift (iha w ha) (ihb w hb) false w h2)
      (intT_neg Hm (cint_shift Hn (ihb w hb) false w h5))).congr_wf (fun M hM => ?_)
    obtain ⟨hEa, hCa⟩ := eval_bv hM ha
    obtain ⟨hEb, hCb⟩ := eval_bv hM hb
    rw [bvVal_of_eval (t := Term.Apply (Term.Apply (Term.UOp UserOp.bvashr) a) b) (n := w)
      (x := ashrF (bvVal M a) (bvVal M b) w)
      (by simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, eval_bvashr hCa hCb])]
    simp only [ashrF, pow2_nat, decide_eq_true_eq, Int.sub_eq_add_neg]
  · rw [pow2T_big _ _ hw] at h3
    exact absurd rfl (ne_stuck_of_translation h3)

/-! ## `sign_extend` -/

theorem eo_ite_bool (b : Bool) (A B : Term) :
    __eo_ite (Term.Boolean b) A B = if b then A else B := by
  cases b <;> simp [__eo_ite, native_ite, native_teq]

theorem sign_extend_ty {u a : Term} {w : Nat}
    (hTy : ty (Term.Apply (Term.UOp1 UserOp1.sign_extend u) a) = SmtType.BitVec w) :
    ∃ k n : Nat, u = Term.Numeral (k : Int) ∧ ty a = SmtType.BitVec n := by
  have h : __smtx_typeof_sign_extend (__eo_to_smt u) (ty a) = SmtType.BitVec w := by
    simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy
  unfold __smtx_typeof_sign_extend at h
  split at h
  · rename_i i n hu ha
    by_cases h0 : (0 : Int) ≤ i
    · exact ⟨i.toNat, n, by
        rw [TranslationProofs.eo_to_smt_eq_numeral u _ hu, Int.toNat_of_nonneg h0], ha⟩
    · simp [native_ite, native_zleq, h0] at h
  · simp at h

theorem sign_extend_val {M : SmtModel} (hM : model_wf M) {a : Term} {k n : Nat}
    (ha : ty a = SmtType.BitVec n) :
    bvVal M (Term.Apply (Term.UOp1 UserOp1.sign_extend (Term.Numeral (k : Int))) a) =
      native_mod_total (native_binary_uts (n : Int) (bvVal M a))
        (native_int_pow2 ((k + n : Nat) : Int)) := by
  obtain ⟨hE, -⟩ := eval_bv hM ha
  refine bvVal_of_eval (n := (k : Int) + n) ?_
  simp only [__eo_to_smt, __smtx_model_eval, hE, __smtx_model_eval_sign_extend, native_zplus]
  rw [show ((k + n : Nat) : Int) = (k : Int) + n by push_cast; rfl]

theorem eo_eq_zero (j : Nat) : __eo_eq (Term.Numeral (j : Int)) (Term.Numeral 0) =
    Term.Boolean (decide (j = 0)) := by
  have hj : (Term.Numeral 0 = Term.Numeral (j : Int)) ↔ j = 0 := by
    rw [Term.Numeral.injEq]
    exact ⟨fun h => by have h' : (0 : Int) = (j : Int) := h; omega, fun h => by rw [h]; rfl⟩
  simp only [__eo_eq, native_teq, hj]

/-- `sign_extend` by 0, or of a bit-vector of width 0, keeps the value. -/
theorem sign_extend_trivial {k n : Nat} {x : Int} (hC : Canon n x) (h0 : k = 0 ∨ n = 0) :
    native_mod_total (native_binary_uts (n : Int) x) (native_int_pow2 ((k + n : Nat) : Int)) =
      x := by
  cases n with
  | zero =>
      have hx : x = 0 := by have h1 := hC.1; have h2 := hC.2; simp at h2; omega
      subst hx
      show native_mod_total (native_binary_uts 0 0) _ = 0
      rw [uts_zero]; exact Int.zero_emod _
  | succ n =>
      have hk : k = 0 := by omega
      subst hk
      rw [sem_sign_extend hC]
      split <;> simp

theorem sign_extend_main {a : Term} {k m : Nat} (ih : TermGoal a)
    (ha : ty a = SmtType.BitVec (m + 1))
    (hTr : Tr (__eo_mk_apply (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.ite)
      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a))
        (Term.Numeral (native_int_pow2 (m : Int))))) (__bv_mk_intblast_step_term a))
      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus)
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mult)
          (Term.Numeral (native_int_pow2 (k : Int) + -1)))
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mult)
            (Term.Numeral (native_int_pow2 ((m + 1 : Nat) : Int)))) (Term.Numeral 1))))
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus) (__bv_mk_intblast_step_term a))
          (Term.Numeral 0))))) :
    IntT (__eo_mk_apply (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.ite)
      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a))
        (Term.Numeral (native_int_pow2 (m : Int))))) (__bv_mk_intblast_step_term a))
      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus)
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mult)
          (Term.Numeral (native_int_pow2 (k : Int) + -1)))
          (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mult)
            (Term.Numeral (native_int_pow2 ((m + 1 : Nat) : Int)))) (Term.Numeral 1))))
        (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus) (__bv_mk_intblast_step_term a))
          (Term.Numeral 0))))
      (fun M => bvVal M
        (Term.Apply (Term.UOp1 UserOp1.sign_extend (Term.Numeral (k : Int))) a)) := by
  obtain ⟨e, h1, h2, h3⟩ := tr_mk3 (by simp [Plain]) hTr
  obtain ⟨e1, -, -⟩ := tr_mk2 (by simp [Plain]) h1
  obtain ⟨e2, h6, h7⟩ := tr_mk2 (by simp [Plain]) h3
  obtain ⟨e3, -, h9⟩ := tr_mk2 (by simp [Plain]) h6
  obtain ⟨e4, -, -⟩ := tr_mk2 (by simp [Plain]) h9
  obtain ⟨e5, -, -⟩ := tr_mk2 (by simp [Plain]) h7
  rw [e, e1, e2, e3, e4, e5]
  have Ha := ih _ ha h2
  refine (intT_ite (boolT_lt Ha (intT_num _)) Ha (intT_plus (intT_mult (intT_num _)
    (intT_mult (intT_num _) (intT_num 1))) (intT_plus Ha (intT_num 0)))).congr_wf
    (fun M hM => ?_)
  obtain ⟨-, hC⟩ := eval_bv hM ha
  rw [sign_extend_val hM ha, sem_sign_extend hC]
  simp only [pow2_nat, decide_eq_true_eq, mul_one, add_zero, Int.sub_eq_add_neg]

theorem eo_add_num (a b : Int) :
    __eo_add (Term.Numeral a) (Term.Numeral b) = Term.Numeral (a + b) := by
  simp only [__eo_add, native_zplus]

theorem termGoal_sign_extend {u a : Term} (ih : TermGoal a) :
    TermGoal (Term.Apply (Term.UOp1 UserOp1.sign_extend u) a) := by
  intro w hTy hTr
  obtain ⟨k, n, rfl, ha⟩ := sign_extend_ty hTy
  rw [bv_mk_intblast_step_term_sign_extend_eq, bitwidth_eq ha, eo_eq_zero, eo_eq_zero] at hTr ⊢
  rw [show __eo_or (Term.Boolean (decide (k = 0))) (Term.Boolean (decide (n = 0))) =
    Term.Boolean (decide (k = 0 ∨ n = 0)) by
      simp only [__eo_or, native_or, Bool.decide_or], eo_ite_bool] at hTr ⊢
  by_cases h0 : k = 0 ∨ n = 0
  · simp only [h0, decide_true, ↓reduceIte] at hTr ⊢
    refine (ih n ha hTr).congr_wf (fun M hM => ?_)
    rw [sign_extend_val hM ha, sign_extend_trivial (eval_bv hM ha).2 h0]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hTr ⊢
    have hz : (((m + 1 : Nat) : Int) + -1) = (m : Int) := by push_cast; ring
    rw [eo_add_num (((m + 1 : Nat) : Int)) (-1), hz] at hTr ⊢
    obtain ⟨-, -, -, h3⟩ := tr_mk3 (by simp [Plain]) hTr
    obtain ⟨-, h6, -⟩ := tr_mk2 (by simp [Plain]) h3
    obtain ⟨-, h8, h9⟩ := tr_mk2 (by simp [Plain]) h6
    obtain ⟨-, h10, -⟩ := tr_mk2 (by simp [Plain]) h9
    have hn' : ((m + 1 : Nat) : Int) < 4294967296 := by
      by_contra hw
      rw [pow2T_big _ _ hw] at h10
      exact ne_stuck_of_translation h10 rfl
    have hk' : (k : Int) < 4294967296 := by
      by_contra hw
      rw [pow2T_big _ _ hw] at h8
      exact ne_stuck_of_translation h8 rfl
    have hm' : (m : Int) < 4294967296 := by push_cast at hn'; omega
    rw [pow2T_num _ _ hn', pow2T_num _ _ hk', pow2T_num _ _ hm', eo_add_num] at hTr ⊢
    exact sign_extend_main ih ha hTr

/-! ## Atoms -/

theorem eqValid_of_boolT {f g : Term} (hf : ty f = SmtType.Bool)
    (h : BoolT g (fun M => boolVal M f)) : EqValid f g := by
  refine eqValid_of_eval_eq ?_ ?_ (fun M hM => ?_)
  · rw [show __smtx_typeof (__eo_to_smt f) = SmtType.Bool from hf]; simp
  · rw [show __smtx_typeof (__eo_to_smt f) = SmtType.Bool from hf, h.1]
  · rw [eval_boolVal hM hf, h.2 M hM]

theorem boolVal_of_eval {M : SmtModel} {t : Term} {b : Bool}
    (h : __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean b) : boolVal M t = b := by
  simp [boolVal, h]

theorem mk_stuck_left (x : Term) : __eo_mk_apply Term.Stuck x = Term.Stuck := by
  simp only [__eo_mk_apply]

theorem mk_stuck_right (f : Term) : __eo_mk_apply f Term.Stuck = Term.Stuck := by
  cases f <;> rfl

theorem not_tr_stuck : ¬ Tr Term.Stuck := fun h => ne_stuck_of_translation h rfl

theorem native_veq_binary (w x y : Int) :
    native_veq (SmtValue.Binary w x) (SmtValue.Binary w y) = decide (x = y) := by
  simp [native_veq]

/-- An equality between bit-vectors. -/
theorem stepGoal_eq_bv {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) {w : Nat}
    (ha : ty a = SmtType.BitVec w) (hb : ty b = SmtType.BitVec w)
    (hf : ty (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b) = SmtType.Bool)
    (hTr : Tr (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.eq) (__bv_mk_intblast_step_term a))
      (__bv_mk_intblast_step_term b))) :
    EqValid (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b)
      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.eq) (__bv_mk_intblast_step_term a))
        (__bv_mk_intblast_step_term b)) := by
  obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) hTr
  rw [e]
  refine eqValid_of_boolT hf ((boolT_eq_int (iha w ha h1) (ihb w hb h2)).congr_wf
    (fun M hM => ?_))
  obtain ⟨hEa, -⟩ := eval_bv hM ha
  obtain ⟨hEb, -⟩ := eval_bv hM hb
  symm
  refine boolVal_of_eval ?_
  simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, __smtx_model_eval_eq, native_veq_binary]

theorem cmp_ty {a b : Term} (h : ∃ T U, ty a = T ∧ ty b = U ∧
    __smtx_typeof_bv_op_2_ret T U SmtType.Bool = SmtType.Bool) :
    ∃ w, ty a = SmtType.BitVec w ∧ ty b = SmtType.BitVec w := by
  obtain ⟨T, U, rfl, rfl, h⟩ := h
  exact op2_ret_inv (V := SmtType.Bool) (by rw [h]; simp)

theorem stepGoal_lt {a b f : Term} (iha : TermGoal a) (ihb : TermGoal b) {w : Nat}
    (ha : ty a = SmtType.BitVec w) (hb : ty b = SmtType.BitVec w) (hf : ty f = SmtType.Bool)
    (hv : ∀ M, model_wf M → boolVal M f = decide (bvVal M a < bvVal M b))
    (hTr : Tr (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) (__bv_mk_intblast_step_term a))
      (__bv_mk_intblast_step_term b))) :
    EqValid f (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt)
      (__bv_mk_intblast_step_term a)) (__bv_mk_intblast_step_term b)) := by
  obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) hTr
  rw [e]
  exact eqValid_of_boolT hf ((boolT_lt (iha w ha h1) (ihb w hb h2)).congr_wf
    (fun M hM => (hv M hM).symm))

/-! ### Signed values -/

/-- The term that `$bv_intblast_uts` builds. -/
abbrev utsT (x : Term) (w : Nat) : Term :=
  __eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.neg) x)
    (__eo_mk_apply (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.ite)
      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) x)
        (Term.Numeral (native_int_pow2 ((w : Int) + -1))))) (Term.Numeral 0))
      (Term.Numeral (native_int_pow2 (w : Int))))

theorem cint_uts {x : Term} {X : SmtModel → Int} (hx : CInt x X) (w : Nat) :
    CInt (utsT x w) (fun M => utsF (X M) w) := fun h => by
  obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) h
  obtain ⟨e1, h3, -, -⟩ := tr_mk3 (by simp [Plain]) h2
  obtain ⟨e2, -, -⟩ := tr_mk2 (by simp [Plain]) h3
  rw [utsT, e, e1, e2]
  refine (intT_neg (hx h1) (intT_ite (boolT_lt (hx h1) (intT_num _)) (intT_num 0)
    (intT_num _))).congr (fun M => ?_)
  simp only [utsF, pow2_nat, decide_eq_true_eq, Int.sub_eq_add_neg]

theorem utsF_of_zero {x : Int} (hx : Canon 0 x) : x = 0 ∧ utsF x 0 = -1 := by
  have h0 : x = 0 := by have h1 := hx.1; have h2 := hx.2; simp at h2; omega
  subst h0; exact ⟨rfl, utsF_zero⟩

/-- The semantics of `bvslt` on values. -/
theorem eval_bvslt {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    __smtx_model_eval_bvslt (SmtValue.Binary (w : Int) x) (SmtValue.Binary (w : Int) y) =
      SmtValue.Boolean (decide (utsF x w < utsF y w)) := by
  simp only [__smtx_model_eval_bvslt, __smtx_model_eval_bvsgt, __smtx_model_eval_bvugt]
  cases w with
  | zero =>
      obtain ⟨rfl, hu⟩ := utsF_of_zero hx
      obtain ⟨rfl, -⟩ := utsF_of_zero hy
      have hp : native_int_pow2 (-1) = 0 := pow2_neg (by omega)
      simp [__smtx_bv_sizeof_value, __smtx_model_eval__, __smtx_model_eval_extract, native_zplus,
        native_zneg, native_mod_total, native_binary_extract, native_div_total,
        __smtx_model_eval_eq, native_veq, __smtx_model_eval_not, __smtx_model_eval_and,
        __smtx_model_eval_or, native_not, native_and, native_or, native_zlt, hp]
  | succ w =>
      have hz : (((w + 1 : Nat) : Int) + -1) = (w : Int) := by push_cast; ring
      have h1 : native_int_pow2 1 = 2 := by have := pow2_nat 1; simpa using this
      have key := utsF_lt hx hy
      simp only [__smtx_bv_sizeof_value, __smtx_model_eval__, __smtx_model_eval_extract,
        native_zplus, native_zneg, native_mod_total, native_binary_extract, native_div_total, hz,
        show (w : Int) + 1 + -(w : Int) = 1 by ring, h1, pow2_nat, sign_bit hx, sign_bit hy, key]
      by_cases hx1 : x < 2 ^ w <;> by_cases hy1 : y < 2 ^ w <;>
        simp [hx1, hy1, __smtx_model_eval_eq, native_veq, __smtx_model_eval_not,
          __smtx_model_eval_and, __smtx_model_eval_or, native_not, native_and, native_or,
          native_zlt]

/-- The overflow check on the program's signed values. -/
noncomputable def ovfB (s : Int) (w : Nat) : Bool :=
  decide (native_int_pow2 ((w : Int) + -1) ≤ s) || decide (s < -native_int_pow2 ((w : Int) + -1))

theorem ovfB_succ (s : Int) (w : Nat) : ovfB s (w + 1) = true ↔ ovfF s w := by
  have hz : (((w + 1 : Nat) : Int) + -1) = (w : Int) := by push_cast; ring
  simp only [ovfB, hz, pow2_nat, Bool.or_eq_true, decide_eq_true_eq, ovfF]

theorem eval_bvsaddo {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    __smtx_model_eval_bvsaddo (SmtValue.Binary (w : Int) x) (SmtValue.Binary (w : Int) y) =
      SmtValue.Boolean (ovfB (utsF x w + utsF y w) w) := by
  cases w with
  | zero =>
      obtain ⟨rfl, hu⟩ := utsF_of_zero hx
      obtain ⟨rfl, -⟩ := utsF_of_zero hy
      have hp : native_int_pow2 (-1) = 0 := pow2_neg (by omega)
      have hu0 : native_binary_uts 0 0 = 0 := uts_zero
      simp [__smtx_model_eval_bvsaddo, native_zplus, native_zneg, native_or, native_zleq,
        native_zlt, hp, hu0, hu, ovfB]
  | succ w =>
      simp only [__smtx_model_eval_bvsaddo, native_zplus, native_zneg, native_or, native_zleq,
        native_zlt, ← utsF_eq hx, ← utsF_eq hy, ovfB]

theorem eval_bvsmulo {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    __smtx_model_eval_bvsmulo (SmtValue.Binary (w : Int) x) (SmtValue.Binary (w : Int) y) =
      SmtValue.Boolean (ovfB (utsF x w * utsF y w) w) := by
  cases w with
  | zero =>
      obtain ⟨rfl, hu⟩ := utsF_of_zero hx
      obtain ⟨rfl, -⟩ := utsF_of_zero hy
      have hp : native_int_pow2 (-1) = 0 := pow2_neg (by omega)
      have hu0 : native_binary_uts 0 0 = 0 := uts_zero
      simp [__smtx_model_eval_bvsmulo, native_zplus, native_zmult, native_zneg, native_or,
        native_zleq, native_zlt, hp, hu0, hu, ovfB]
  | succ w =>
      simp only [__smtx_model_eval_bvsmulo, native_zplus, native_zmult, native_zneg, native_or,
        native_zleq, native_zlt, ← utsF_eq hx, ← utsF_eq hy, ovfB]

theorem eval_bvssubo {w : Nat} {x y : Int} (hx : Canon w x) (hy : Canon w y) :
    __smtx_model_eval_bvssubo (SmtValue.Binary (w : Int) x) (SmtValue.Binary (w : Int) y) =
      SmtValue.Boolean (ovfB (utsF x w - utsF y w) w) := by
  have hneg : __smtx_model_eval_bvneg (SmtValue.Binary (w : Int) y) =
      SmtValue.Binary (w : Int) ((-y) % 2 ^ w) := by
    simp only [__smtx_model_eval_bvneg, native_mod_total, native_zneg, pow2_nat]
  have hnc : Canon w ((-y) % 2 ^ w) :=
    ⟨Int.emod_nonneg _ (by have := pow2_pos w; omega), Int.emod_lt_of_pos _ (pow2_pos w)⟩
  have hsge : __smtx_model_eval_bvsge (SmtValue.Binary (w : Int) x) (SmtValue.Binary (w : Int) 0) =
      SmtValue.Boolean (decide (utsF 0 w < utsF x w) || decide (x = 0)) := by
    have h := eval_bvslt (canon_zero w) hx
    simp only [__smtx_model_eval_bvslt] at h
    simp only [__smtx_model_eval_bvsge, h, __smtx_model_eval_eq, native_veq_binary,
      __smtx_model_eval_or, native_or]
  simp only [__smtx_model_eval_bvssubo, __smtx_bv_sizeof_value, hsge, hneg, eval_bvsaddo hx hnc,
    __smtx_model_eval_bvnego, native_zplus, native_zneg, native_zeq]
  cases w with
  | zero =>
      obtain ⟨rfl, hu⟩ := utsF_of_zero hx
      obtain ⟨rfl, -⟩ := utsF_of_zero hy
      have hp : native_int_pow2 (-1) = 0 := pow2_neg (by omega)
      simp [__smtx_model_eval_ite, hp, ovfB]
  | succ w =>
      have hz : (((w + 1 : Nat) : Int) + -1) = (w : Int) := by push_cast; ring
      simp only [hz, pow2_nat]
      by_cases hy1 : y = 2 ^ w
      · subst hy1
        simp only [decide_true, __smtx_model_eval_ite]
        congr 1
        rw [Bool.eq_iff_iff, ovfB_succ, ovfF_sub_min hx]
        have h2 := hx.2
        have h1 := hx.1
        have hp := pow2_pos w
        rw [pow_succ_half] at h2
        rw [utsF_succ, utsF_succ]
        simp only [hp, ↓reduceIte, sub_zero, Bool.or_eq_true, decide_eq_true_eq]
        split <;> omega
      · simp only [hy1, decide_false, __smtx_model_eval_ite]
        congr 1
        rw [Bool.eq_iff_iff, ovfB_succ, ovfB_succ, ← ovfF_sub hy hy1]

/-! ### Overflow checks -/

theorem intT_uneg {a : Term} {f : SmtModel → Int} (ha : IntT a f) :
    IntT (Term.Apply (Term.UOp UserOp.__eoo_neg_2) a) (fun M => -f M) := by
  refine ⟨?_, fun M hM => ?_⟩
  · change __smtx_typeof (SmtTerm.uneg _) = _
    simp [__smtx_typeof, ha.1, __smtx_typeof_arith_overload_op_1]
  · change __smtx_model_eval M (SmtTerm.uneg _) = _
    simp [__smtx_model_eval, ha.2 M hM, __smtx_model_eval_uneg, native_zneg]

theorem boolT_false : BoolT (Term.Boolean false) (fun _ => false) := ⟨rfl, fun _ _ => rfl⟩

/-- The term that `$bv_intblast_signed_overflow` builds. -/
abbrev ovfT (s : Term) (w : Nat) : Term :=
  __eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.or)
    (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.geq) s)
      (Term.Numeral (native_int_pow2 ((w : Int) + -1)))))
    (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.or)
      (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.lt) s)
        (__eo_mk_apply (Term.UOp UserOp.__eoo_neg_2)
          (Term.Numeral (native_int_pow2 ((w : Int) + -1)))))) (Term.Boolean false))

theorem boolT_ovf {s : Term} {V : SmtModel → Int} (hs : CInt s V) (w : Nat)
    (h : Tr (ovfT s w)) : BoolT (ovfT s w) (fun M => ovfB (V M) w) := by
  obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) h
  obtain ⟨e1, h3, -⟩ := tr_mk2 (by simp [Plain]) h1
  obtain ⟨e2, h4, -⟩ := tr_mk2 (by simp [Plain]) h2
  obtain ⟨e3, -, -⟩ := tr_mk2 (by simp [Plain]) h4
  rw [ovfT, e, e1, e2, e3, mk_apply_of (f := Term.UOp UserOp.__eoo_neg_2) (by simp) (by simp)]
  refine (boolT_or (boolT_geq (hs h3) (intT_num _)) (boolT_or (boolT_lt (hs h3)
    (intT_uneg (intT_num _))) boolT_false)).congr (fun M => ?_)
  simp only [ovfB, Bool.or_false]

theorem eval_bvult_val {M : SmtModel} (hM : model_wf M) {a b : Term} {w : Nat}
    (ha : ty a = SmtType.BitVec w) (hb : ty b = SmtType.BitVec w) :
    __smtx_model_eval_bvult (__smtx_model_eval M (__eo_to_smt a))
      (__smtx_model_eval M (__eo_to_smt b)) =
      SmtValue.Boolean (decide (bvVal M a < bvVal M b)) := by
  rw [(eval_bv hM ha).1, (eval_bv hM hb).1]
  simp only [__smtx_model_eval_bvult, __smtx_model_eval_bvugt, native_zlt]

theorem stepGoal_bvult {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    StepGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvult) a) b) := by
  intro hf hTr
  obtain ⟨w, ha, hb⟩ := cmp_ty (a := a) (b := b) ⟨_, _, rfl, rfl,
    by simpa only [ty, __eo_to_smt, __smtx_typeof] using hf⟩
  rw [bv_mk_intblast_step_bvult_eq] at hTr ⊢
  refine stepGoal_lt iha ihb ha hb hf (fun M hM => boolVal_of_eval ?_) hTr
  simp only [__eo_to_smt, __smtx_model_eval, eval_bvult_val hM ha hb]

theorem stepGoal_bvusubo {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    StepGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvusubo) a) b) := by
  intro hf hTr
  obtain ⟨w, ha, hb⟩ := cmp_ty (a := a) (b := b) ⟨_, _, rfl, rfl,
    by simpa only [ty, __eo_to_smt, __smtx_typeof] using hf⟩
  rw [bv_mk_intblast_step_bvusubo_eq] at hTr ⊢
  refine stepGoal_lt iha ihb ha hb hf (fun M hM => boolVal_of_eval ?_) hTr
  simp only [__eo_to_smt, __smtx_model_eval, __smtx_model_eval_bvusubo, eval_bvult_val hM ha hb]

theorem stepGoal_bvslt {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    StepGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvslt) a) b) := by
  intro hf hTr
  obtain ⟨w, ha, hb⟩ := cmp_ty (a := a) (b := b) ⟨_, _, rfl, rfl,
    by simpa only [ty, __eo_to_smt, __smtx_typeof] using hf⟩
  rw [bv_mk_intblast_step_bvslt_eq, bitwidth_eq ha, bitwidth_eq hb, eo_add_num] at hTr ⊢
  by_cases hw : (w : Int) < 4294967296
  · rw [pow2T_num (w : Int) _ hw, pow2T_num ((w : Int) + -1) _ (by omega)] at hTr ⊢
    obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) hTr
    rw [e]
    refine eqValid_of_boolT hf ((boolT_lt (cint_uts (iha w ha) w h1)
      (cint_uts (ihb w hb) w h2)).congr_wf (fun M hM => ?_))
    obtain ⟨hEa, hCa⟩ := eval_bv hM ha
    obtain ⟨hEb, hCb⟩ := eval_bv hM hb
    symm
    refine boolVal_of_eval ?_
    simp only [__eo_to_smt, __smtx_model_eval, hEa, hEb, eval_bvslt hCa hCb]
  · rw [pow2T_big (w : Int) _ hw] at hTr
    simp only [mk_stuck_right] at hTr
    exact absurd hTr not_tr_stuck

theorem stepGoal_bvuaddo {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    StepGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvuaddo) a) b) := by
  intro hf hTr
  obtain ⟨w, ha, hb⟩ := cmp_ty (a := a) (b := b) ⟨_, _, rfl, rfl,
    by simpa only [ty, __eo_to_smt, __smtx_typeof] using hf⟩
  rw [bv_mk_intblast_step_bvuaddo_eq, bitwidth_eq ha] at hTr ⊢
  by_cases hw : (w : Int) < 4294967296
  · rw [pow2T_num (w : Int) _ hw] at hTr ⊢
    obtain ⟨e, h1, -⟩ := tr_mk2 (by simp [Plain]) hTr
    obtain ⟨e1, h2, h3⟩ := tr_mk2 (by simp [Plain]) h1
    obtain ⟨e2, h4, -⟩ := tr_mk2 (by simp [Plain]) h3
    rw [e, e1, e2]
    refine eqValid_of_boolT hf ((boolT_geq (intT_plus (iha w ha h2) (intT_plus (ihb w hb h4)
      (intT_num 0))) (intT_num _)).congr_wf (fun M hM => ?_))
    symm
    refine boolVal_of_eval ?_
    simp only [__eo_to_smt, __smtx_model_eval, (eval_bv hM ha).1, (eval_bv hM hb).1,
      __smtx_model_eval_bvuaddo, native_zleq, native_zplus, add_zero]
    rfl
  · rw [pow2T_big (w : Int) _ hw] at hTr
    simp only [mk_stuck_right] at hTr
    exact absurd hTr not_tr_stuck

theorem stepGoal_bvumulo {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    StepGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvumulo) a) b) := by
  intro hf hTr
  obtain ⟨w, ha, hb⟩ := cmp_ty (a := a) (b := b) ⟨_, _, rfl, rfl,
    by simpa only [ty, __eo_to_smt, __smtx_typeof] using hf⟩
  rw [bv_mk_intblast_step_bvumulo_eq, bitwidth_eq ha] at hTr ⊢
  by_cases hw : (w : Int) < 4294967296
  · rw [pow2T_num (w : Int) _ hw] at hTr ⊢
    obtain ⟨e, h1, -⟩ := tr_mk2 (by simp [Plain]) hTr
    obtain ⟨e1, h2, h3⟩ := tr_mk2 (by simp [Plain]) h1
    obtain ⟨e2, h4, -⟩ := tr_mk2 (by simp [Plain]) h3
    rw [e, e1, e2]
    refine eqValid_of_boolT hf ((boolT_geq (intT_mult (iha w ha h2) (intT_mult (ihb w hb h4)
      (intT_num 1))) (intT_num _)).congr_wf (fun M hM => ?_))
    symm
    refine boolVal_of_eval ?_
    simp only [__eo_to_smt, __smtx_model_eval, (eval_bv hM ha).1, (eval_bv hM hb).1,
      __smtx_model_eval_bvumulo, native_zleq, native_zmult, mul_one]
    rfl
  · rw [pow2T_big (w : Int) _ hw] at hTr
    simp only [mk_stuck_right] at hTr
    exact absurd hTr not_tr_stuck

theorem stepGoal_bvsaddo {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    StepGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvsaddo) a) b) := by
  intro hf hTr
  obtain ⟨w, ha, hb⟩ := cmp_ty (a := a) (b := b) ⟨_, _, rfl, rfl,
    by simpa only [ty, __eo_to_smt, __smtx_typeof] using hf⟩
  rw [bv_mk_intblast_step_bvsaddo_eq, bitwidth_eq ha, bitwidth_eq hb, eo_add_num] at hTr ⊢
  by_cases hw : (w : Int) < 4294967296
  · rw [pow2T_num (w : Int) _ hw, pow2T_num ((w : Int) + -1) _ (by omega)] at hTr ⊢
    refine eqValid_of_boolT hf ((boolT_ovf (V := fun M => utsF (bvVal M a) w +
      utsF (bvVal M b) w) (fun h => ?_) w hTr).congr_wf (fun M hM => ?_))
    · obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) h
      obtain ⟨e1, h3, -⟩ := tr_mk2 (by simp [Plain]) h2
      rw [e, e1]
      exact (intT_plus (cint_uts (iha w ha) w h1) (intT_plus (cint_uts (ihb w hb) w h3)
        (intT_num 0))).congr (fun M => by rw [add_zero])
    · symm
      refine boolVal_of_eval ?_
      simp only [__eo_to_smt, __smtx_model_eval, (eval_bv hM ha).1, (eval_bv hM hb).1,
        eval_bvsaddo (eval_bv hM ha).2 (eval_bv hM hb).2]
  · rw [pow2T_big (w : Int) _ hw] at hTr
    simp only [mk_stuck_right, mk_stuck_left] at hTr
    exact absurd hTr not_tr_stuck

theorem stepGoal_bvsmulo {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    StepGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmulo) a) b) := by
  intro hf hTr
  obtain ⟨w, ha, hb⟩ := cmp_ty (a := a) (b := b) ⟨_, _, rfl, rfl,
    by simpa only [ty, __eo_to_smt, __smtx_typeof] using hf⟩
  rw [bv_mk_intblast_step_bvsmulo_eq, bitwidth_eq ha, bitwidth_eq hb, eo_add_num] at hTr ⊢
  by_cases hw : (w : Int) < 4294967296
  · rw [pow2T_num (w : Int) _ hw, pow2T_num ((w : Int) + -1) _ (by omega)] at hTr ⊢
    refine eqValid_of_boolT hf ((boolT_ovf (V := fun M => utsF (bvVal M a) w *
      utsF (bvVal M b) w) (fun h => ?_) w hTr).congr_wf (fun M hM => ?_))
    · obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) h
      obtain ⟨e1, h3, -⟩ := tr_mk2 (by simp [Plain]) h2
      rw [e, e1]
      exact (intT_mult (cint_uts (iha w ha) w h1) (intT_mult (cint_uts (ihb w hb) w h3)
        (intT_num 1))).congr (fun M => by rw [mul_one])
    · symm
      refine boolVal_of_eval ?_
      simp only [__eo_to_smt, __smtx_model_eval, (eval_bv hM ha).1, (eval_bv hM hb).1,
        eval_bvsmulo (eval_bv hM ha).2 (eval_bv hM hb).2]
  · rw [pow2T_big (w : Int) _ hw] at hTr
    simp only [mk_stuck_right, mk_stuck_left] at hTr
    exact absurd hTr not_tr_stuck

theorem stepGoal_bvssubo {a b : Term} (iha : TermGoal a) (ihb : TermGoal b) :
    StepGoal (Term.Apply (Term.Apply (Term.UOp UserOp.bvssubo) a) b) := by
  intro hf hTr
  obtain ⟨w, ha, hb⟩ := cmp_ty (a := a) (b := b) ⟨_, _, rfl, rfl,
    by simpa only [ty, __eo_to_smt, __smtx_typeof] using hf⟩
  rw [bv_mk_intblast_step_bvssubo_eq, bitwidth_eq ha, bitwidth_eq hb, eo_add_num] at hTr ⊢
  by_cases hw : (w : Int) < 4294967296
  · rw [pow2T_num (w : Int) _ hw, pow2T_num ((w : Int) + -1) _ (by omega)] at hTr ⊢
    refine eqValid_of_boolT hf ((boolT_ovf (V := fun M => utsF (bvVal M a) w -
      utsF (bvVal M b) w) (fun h => ?_) w hTr).congr_wf (fun M hM => ?_))
    · obtain ⟨e, h1, h2⟩ := tr_mk2 (by simp [Plain]) h
      rw [e]
      exact intT_neg (cint_uts (iha w ha) w h1) (cint_uts (ihb w hb) w h2)
    · symm
      refine boolVal_of_eval ?_
      simp only [__eo_to_smt, __smtx_model_eval, (eval_bv hM ha).1, (eval_bv hM hb).1,
        eval_bvssubo (eval_bv hM ha).2 (eval_bv hM hb).2]
  · rw [pow2T_big (w : Int) _ hw] at hTr
    simp only [mk_stuck_right, mk_stuck_left] at hTr
    exact absurd hTr not_tr_stuck

/-! ## The induction hypotheses -/

/-- The induction hypotheses for the terms smaller than `t`. -/
structure IHyp (t : Term) : Prop where
  term : ∀ s, sizeOf s < sizeOf t → TermGoal s
  step : ∀ s, sizeOf s < sizeOf t → StepGoal s
  nonBv : ∀ s, sizeOf s < sizeOf t → NonBvGoal s

/-! ## Arguments of other operators -/

/-- How `$bv_mk_intblast_step_non_bv` int-blasts an argument. -/
def argT (t : Term) : Term :=
  __eo_ite (__eo_eq (__eo_typeof t) Term.Bool) (__bv_mk_intblast_step t)
    (__eo_requires (__bv_intblast_is_bv_type (__eo_typeof t)) (Term.Boolean false)
      (__bv_mk_intblast_step_non_bv t))

theorem argT_cases {t : Term} (h : argT t ≠ Term.Stuck) :
    (__eo_typeof t = Term.Bool ∧ argT t = __bv_mk_intblast_step t) ∨
      argT t = __bv_mk_intblast_step_non_bv t := by
  rcases eo_ite_cases rfl h with ⟨hc, hr⟩ | ⟨hc, hr⟩
  · exact Or.inl ⟨(eq_of_eo_eq_true _ _ hc).symm, hr.symm⟩
  · right
    have h' : __eo_requires (__bv_intblast_is_bv_type (__eo_typeof t)) (Term.Boolean false)
        (__bv_mk_intblast_step_non_bv t) ≠ Term.Stuck := by rw [hr]; exact h
    exact hr.symm.trans (requires_eq h')

theorem argT_valid {t : Term} (ih1 : StepGoal t) (ih2 : NonBvGoal t) (hT : Tr t)
    (hA : Tr (argT t)) : EqValid t (argT t) := by
  rcases argT_cases (ne_stuck_of_translation hA) with ⟨hB, h⟩ | h
  · rw [h] at hA ⊢
    exact ih1 (TranslationProofs.eo_to_smt_non_none_and_typeof_bool_implies_smt_bool t _ rfl hT hB)
      hA
  · rw [h] at hA ⊢
    exact ih2 hT hA

/-- A term that both programs keep is kept as an argument. -/
theorem argT_fixed {t : Term} (h1 : __bv_mk_intblast_step t = t ∨
    __bv_mk_intblast_step t = Term.Stuck) (h2 : __bv_mk_intblast_step_non_bv t = t ∨
    __bv_mk_intblast_step_non_bv t = Term.Stuck) (h : argT t ≠ Term.Stuck) : argT t = t := by
  rcases argT_cases h with ⟨-, he⟩ | he <;> rw [he] at h ⊢
  · exact h1.resolve_right h
  · exact h2.resolve_right h

theorem nb_app {F y : Term} (h1 : F ≠ Term.UOp UserOp.ubv_to_int)
    (h2 : F ≠ Term.UOp UserOp._at_purify) :
    __bv_mk_intblast_step_non_bv (Term.Apply F y) =
      __eo_mk_apply (__bv_mk_intblast_step_non_bv F) (argT y) := by
  rw [__bv_mk_intblast_step_non_bv.eq_def]
  split
  · rename_i heq; cases heq
  · rename_i heq; cases heq; exact absurd rfl h1
  · rename_i heq; cases heq; exact absurd rfl h2
  · rename_i heq; cases heq; rfl
  · rename_i heq; exact absurd rfl (heq _ _)

theorem nb_of_not_apply {h : Term} (hA : ∀ f x, h ≠ Term.Apply f x) :
    __bv_mk_intblast_step_non_bv h = h := by
  rw [__bv_mk_intblast_step_non_bv.eq_def]
  split <;> first | rfl | exact absurd rfl (hA _ _)

theorem nb_uop (op : UserOp) : __bv_mk_intblast_step_non_bv (Term.UOp op) = Term.UOp op :=
  nb_of_not_apply (by intro f x h; cases h)

theorem nb_nil : __bv_mk_intblast_step_non_bv Term.__eo_List_nil = Term.__eo_List_nil :=
  nb_of_not_apply (by intro f x h; cases h)

theorem nb_cons : __bv_mk_intblast_step_non_bv Term.__eo_List_cons = Term.__eo_List_cons :=
  nb_of_not_apply (by intro f x h; cases h)

theorem nb_var (s T : Term) : __bv_mk_intblast_step_non_bv (Term.Var s T) = Term.Var s T :=
  nb_of_not_apply (by intro f x h; cases h)

theorem step_of_not_apply {h : Term} (hA : ∀ f x, h ≠ Term.Apply f x) :
    __bv_mk_intblast_step h = h := by
  rw [__bv_mk_intblast_step.eq_def]
  split <;> first | rfl | exact absurd rfl (hA _ _) | exact nb_of_not_apply hA

theorem foldl_ne_uop {h : Term} {op : UserOp} (hh : h ≠ Term.UOp op) (ys : List Term) :
    ys.foldl Term.Apply h ≠ Term.UOp op := by
  cases ys using List.reverseRecOn with
  | nil => exact hh
  | append_singleton zs z =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; simp

/-- Int-blasting an application argument by argument. -/
theorem nb_foldl {h : Term} (hB : __bv_mk_intblast_step_non_bv h = h)
    (h1 : h ≠ Term.UOp UserOp.ubv_to_int) (h2 : h ≠ Term.UOp UserOp._at_purify) :
    ∀ xs : List Term, __bv_mk_intblast_step_non_bv (xs.foldl Term.Apply h) ≠ Term.Stuck →
      __bv_mk_intblast_step_non_bv (xs.foldl Term.Apply h) =
        (xs.map argT).foldl Term.Apply h := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _; exact hB
  | append_singleton ys y ih =>
      intro hNe
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hNe ⊢
      rw [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rw [nb_app (foldl_ne_uop h1 ys) (foldl_ne_uop h2 ys)] at hNe ⊢
      rw [mk_apply_eq hNe, ih (mk_apply_left_ne hNe)]

theorem nb_foldl_stuck : ∀ xs : List Term, xs ≠ [] →
    __bv_mk_intblast_step_non_bv (xs.foldl Term.Apply Term.Stuck) = Term.Stuck := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton ys y ih =>
      intro _
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        nb_app (foldl_ne_uop (by simp) ys) (foldl_ne_uop (by simp) ys)]
      by_cases hys : ys = []
      · subst hys
        rw [List.foldl_nil, nb_of_not_apply (h := Term.Stuck) (by intro f x h; cases h)]
        exact mk_stuck_left _
      · rw [ih hys]; exact mk_stuck_left _

/-! ## `ubv_to_int` -/

theorem ubv_facts (a : Term) :
    ty (Term.Apply (Term.UOp UserOp.ubv_to_int) a) = SmtType.Int ∨
      ty (Term.Apply (Term.UOp UserOp.ubv_to_int) a) = SmtType.None := by
  have h : ty (Term.Apply (Term.UOp UserOp.ubv_to_int) a) =
      __smtx_typeof_bv_op_1_ret (ty a) SmtType.Int := by
    simp only [ty, __eo_to_smt, __smtx_typeof]
  rw [h]
  cases ty a <;> simp [__smtx_typeof_bv_op_1_ret]

theorem ubv_spine_long_none : ∀ (n : Nat) (t : Term), sizeOf t < n →
    (appSpineRev t).1 = Term.UOp UserOp.ubv_to_int → 2 ≤ (appSpineRev t).2.length →
    (∃ F Y, __eo_to_smt t = SmtTerm.Apply F Y) ∧ __smtx_typeof (__eo_to_smt t) = SmtType.None
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, hn, hHead, hLen => by
      cases t with
      | Apply t1 y =>
          cases t1 with
          | Apply t2 b =>
              cases t2 with
              | UOp op =>
                  simp [appSpineRev] at hHead
                  subst hHead
                  have hTr : __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.ubv_to_int) b) y) =
                      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.UOp UserOp.ubv_to_int) b))
                        (__eo_to_smt y) := rfl
                  refine ⟨⟨_, _, hTr⟩, ?_⟩
                  rw [hTr, generic_apply_type_of_non_datatype_head
                    (by intro s d i j h; cases h) (by intro s d i h; cases h)]
                  rcases ubv_facts b with h | h <;> rw [show __smtx_typeof (__eo_to_smt
                    (Term.Apply (Term.UOp UserOp.ubv_to_int) b)) = _ from h] <;> rfl
              | Apply t3 a =>
                  have ih := ubv_spine_long_none n (Term.Apply (Term.Apply t3 a) b)
                    (by simp at hn ⊢; omega) (by simpa [appSpineRev] using hHead)
                    (by simp [appSpineRev] at hLen ⊢ <;> omega)
                  rcases ih with ⟨⟨F, Y, hFY⟩, hNone⟩
                  have hTr : __eo_to_smt (Term.Apply (Term.Apply (Term.Apply t3 a) b) y) =
                      SmtTerm.Apply (__eo_to_smt (Term.Apply (Term.Apply t3 a) b))
                        (__eo_to_smt y) := by
                    cases t3 with
                    | UOp op =>
                        simp [appSpineRev] at hHead
                        subst hHead; rfl
                    | Apply t4 z =>
                        cases t4 with
                        | UOp op =>
                            simp [appSpineRev] at hHead
                            subst hHead; rfl
                        | Apply _ _ => rfl
                        | _ => simp [appSpineRev] at hHead
                    | _ => simp [appSpineRev] at hHead
                  refine ⟨⟨_, _, hTr⟩, ?_⟩
                  rw [hTr, hFY]
                  change __smtx_typeof_apply (__smtx_typeof (SmtTerm.Apply F Y)) _ = _
                  rw [← hFY, hNone]
                  rfl
              | _ => simp [appSpineRev] at hHead
          | _ => simp [appSpineRev] at hLen
      | _ => simp [appSpineRev] at hLen

theorem nonBvGoal_ubv {a : Term} (ih : TermGoal a) :
    NonBvGoal (Term.Apply (Term.UOp UserOp.ubv_to_int) a) := by
  intro hT hR
  have hTy : ty (Term.Apply (Term.UOp UserOp.ubv_to_int) a) = SmtType.Int :=
    (ubv_facts a).resolve_right hT
  obtain ⟨w, ha⟩ : ∃ w, ty a = SmtType.BitVec w := by
    have h : __smtx_typeof_bv_op_1_ret (ty a) SmtType.Int = SmtType.Int := by
      simpa only [ty, __eo_to_smt, __smtx_typeof] using hTy
    revert h
    cases ty a <;> simp [__smtx_typeof_bv_op_1_ret]
  rw [bv_mk_intblast_step_non_bv_ubv_to_int_eq] at hR ⊢
  have H := ih w ha hR
  refine eqValid_of_eval_eq hT ?_ (fun M hM => ?_)
  · rw [show __smtx_typeof (__eo_to_smt (Term.Apply (Term.UOp UserOp.ubv_to_int) a)) = _ from hTy,
      H.1]
  · rw [H.2 M hM]
    simp only [__eo_to_smt, __smtx_model_eval, (eval_bv hM ha).1, __smtx_model_eval_ubv_to_int]

/-! ## Quantifiers -/

/-- A list of bound variables is kept, or makes the program fail. -/
theorem nb_var_list {xs : Term} {vars : List EoVarKey} (h : EoVarEnv xs vars) :
    (__bv_mk_intblast_step_non_bv xs = xs ∨ __bv_mk_intblast_step_non_bv xs = Term.Stuck) ∧
      (__bv_mk_intblast_step xs = xs ∨ __bv_mk_intblast_step xs = Term.Stuck) := by
  induction h with
  | nil => exact ⟨Or.inl nb_nil, Or.inl (step_of_not_apply (by intro f x h; cases h))⟩
  | @cons s T env vars hEnv ih =>
      have hs : __bv_mk_intblast_step (Term.Apply (Term.Apply Term.__eo_List_cons
          (Term.Var (Term.String s) T)) env) =
          __bv_mk_intblast_step_non_bv (Term.Apply (Term.Apply Term.__eo_List_cons
          (Term.Var (Term.String s) T)) env) := by
        rw [__bv_mk_intblast_step.eq_def]
      rw [hs, and_self]
      by_cases hN : __bv_mk_intblast_step_non_bv (Term.Apply (Term.Apply Term.__eo_List_cons
          (Term.Var (Term.String s) T)) env) = Term.Stuck
      · exact Or.inr hN
      · left
        have he := nb_foldl (h := Term.__eo_List_cons) nb_cons (by simp) (by simp)
          [Term.Var (Term.String s) T, env] hN
        rw [show __bv_mk_intblast_step_non_bv (Term.Apply (Term.Apply Term.__eo_List_cons
          (Term.Var (Term.String s) T)) env) = _ from he] at hN ⊢
        have h2 := nb_app (F := Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) T))
          (y := env) (by simp) (by simp)
        have hN' : __eo_mk_apply (__eo_mk_apply Term.__eo_List_cons
            (argT (Term.Var (Term.String s) T))) (argT env) ≠ Term.Stuck := by
          rw [nb_app (F := Term.__eo_List_cons) (by simp) (by simp)] at h2
          rw [nb_cons] at h2
          rw [← h2]
          rw [show __bv_mk_intblast_step_non_bv (Term.Apply (Term.Apply Term.__eo_List_cons
            (Term.Var (Term.String s) T)) env) = _ from he]
          exact hN
        have e1 := argT_fixed (t := env) ih.2 ih.1 (mk_apply_right_ne hN')
        have e2 := argT_fixed (t := Term.Var (Term.String s) T)
          (Or.inl (step_of_not_apply (by intro f x h; cases h))) (Or.inl (nb_var _ _))
          (mk_apply_right_ne (mk_apply_left_ne hN'))
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, e1, e2]

theorem nonBvGoal_binder (q : UserOp)
    (hq : q = UserOp.forall ∨ q = UserOp.exists ∨ q = UserOp.lambda)
    (xs : List Term) (ih : IHyp (xs.foldl Term.Apply (Term.UOp q))) :
    NonBvGoal (xs.foldl Term.Apply (Term.UOp q)) := by
  intro hTrans hRTrans
  match xs, ih, hTrans, hRTrans with
  | [], _, hTrans, _ =>
      show EqValid (Term.UOp q) (__bv_mk_intblast_step_non_bv (Term.UOp q))
      rw [nb_uop]
      exact eqValid_refl hTrans
  | [vs], _, hTrans, _ =>
      exact absurd (by rcases hq with rfl | rfl | rfl <;> rfl) hTrans
  | vs :: G :: rest, ih, hTrans, hRTrans =>
      rcases hq with hq | hq | hq
      rotate_left 2
      · subst hq
        exact absurd (TranslationProofs.LamSpine.smtx_typeof_none
          (lamSpine_foldl vs G rest)) hTrans
      all_goals
        have hq' : q = UserOp.forall ∨ q = UserOp.exists := by
          first | exact Or.inl hq | exact Or.inr hq
        cases rest with
        | cons a rest' =>
            exfalso
            have hSp := appSpineRev_of_foldl (h := Term.UOp q) (by intro f x h; cases h)
              (vs :: G :: a :: rest')
            exact hTrans (op_spine_long_none q (quant_h3 q hq') (quant_h4 q hq')
              (fun a b => (quant_facts q hq' a b).1) (fun a b => (quant_facts q hq' a b).2)
              _ _ (Nat.lt_succ_self _) (by rw [hSp]) (by rw [hSp]; simp)).2
        | nil =>
            have hEnv : ∃ vars, EoVarEnv vs vars := by
              rcases hq' with rfl | rfl
              · exact eo_var_env_of_forall_has_smt_translation hTrans
              · exact eo_var_env_of_exists_has_smt_translation hTrans
            rcases hEnv with ⟨vars, hEnv⟩
            have hq1 : Term.UOp q ≠ Term.UOp UserOp.ubv_to_int := by
              rcases hq' with rfl | rfl <;> simp
            have hq2 : Term.UOp q ≠ Term.UOp UserOp._at_purify := by
              rcases hq' with rfl | rfl <;> simp
            have he := nb_foldl (h := Term.UOp q) (nb_uop q) hq1 hq2 [vs, G]
              (ne_stuck_of_translation hRTrans)
            have hNe := ne_stuck_of_translation hRTrans
            have h2 : __bv_mk_intblast_step_non_bv ([vs, G].foldl Term.Apply (Term.UOp q)) =
                __eo_mk_apply (__eo_mk_apply (Term.UOp q) (argT vs)) (argT G) := by
              show __bv_mk_intblast_step_non_bv (Term.Apply (Term.Apply (Term.UOp q) vs) G) = _
              rw [nb_app (by simp) (by simp), nb_app hq1 hq2, nb_uop]
            rw [h2] at hNe
            have hv : argT vs = vs := argT_fixed (nb_var_list hEnv).2 (nb_var_list hEnv).1
              (mk_apply_right_ne (mk_apply_left_ne hNe))
            rw [he] at hRTrans ⊢
            simp only [List.map_cons, List.map_nil, hv] at hRTrans ⊢
            have hBody : ∀ H, Tr (Term.Apply (Term.Apply (Term.UOp q) vs) H) → Tr H := by
              intro H hG
              rcases hq' with rfl | rfl
              · exact SubstituteTranslatabilitySupport.forall_body_has_smt_translation_of_has_smt_translation
                  vs H hG
              · exact SpineArgsSupport.exists_body_has_smt_translation_of_has_smt_translation
                  vs H hG
            have hVF := argT_valid (ih.step G (by simp <;> omega)) (ih.nonBv G (by simp <;> omega))
              (hBody G hTrans) (hBody _ hRTrans)
            exact eqValid_spine (Term.Apply (Term.UOp q) vs) [G] [argT G] hTrans
              (List.Forall₂.cons hVF List.Forall₂.nil)

/-! ## `distinct` -/

/-- A typed list, as an argument, is int-blasted by `$bv_mk_intblast_step_non_bv`. -/
theorem argT_list {L : Term} (hs : __bv_mk_intblast_step L = __bv_mk_intblast_step_non_bv L)
    (h : argT L ≠ Term.Stuck) : argT L = __bv_mk_intblast_step_non_bv L := by
  rcases argT_cases h with ⟨-, he⟩ | he
  · rw [he, hs]
  · exact he

theorem distinct_rel (t : Term) (ih : IHyp t) :
    ∀ (n : Nat) (L : Term), sizeOf L < n → sizeOf L < sizeOf t →
      __eo_to_smt_typed_list_elem_type L ≠ SmtType.None →
      __eo_to_smt_typed_list_elem_type (argT L) ≠ SmtType.None →
      ∀ M, model_wf M → ListRelLift M L (argT L)
  | 0, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, L, hn, hSize, hElem, hElemL, M, hM => by
      have hANe : argT L ≠ Term.Stuck := by
        intro h; rw [h] at hElemL; exact hElemL rfl
      generalize hE : __eo_to_smt_typed_list_elem_type L = E at hElem
      rw [__eo_to_smt_typed_list_elem_type.eq_def] at hE
      split at hE
      · rename_i T
        have hs : __bv_mk_intblast_step (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T) =
            __bv_mk_intblast_step_non_bv
              (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T) := by
          rw [__bv_mk_intblast_step.eq_def]
        have he := argT_list hs hANe
        rw [nb_app (by simp) (by simp), nb_uop] at he
        rw [he] at hANe ⊢
        rw [mk_apply_eq hANe]
        exact ListRelLift.nil T _
      · rename_i x xs
        have hElem' : __eo_to_smt_typed_list_elem_type
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) ≠
            SmtType.None := by
          intro h
          apply hElem
          rw [← hE]
          change __eo_to_smt_typed_list_elem_type
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) = _ at h
          rw [__eo_to_smt_typed_list_elem_type.eq_def] at h
          exact h
        have hs : __bv_mk_intblast_step
            (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) =
            __bv_mk_intblast_step_non_bv
              (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) := by
          rw [__bv_mk_intblast_step.eq_def]
        have he := argT_list hs hANe
        rw [nb_app (by simp) (by simp), nb_app (by simp) (by simp),
          nb_uop] at he
        rw [he] at hANe hElemL ⊢
        have hInner := mk_apply_left_ne hANe
        rw [mk_apply_eq hANe] at hElemL ⊢
        rw [mk_apply_eq hInner] at hElemL ⊢
        rcases elem_type_cons hElem' with ⟨hX, hXs⟩
        rcases elem_type_cons hElemL with ⟨hLX, hLXs⟩
        have hV := argT_valid (ih.step x (by simp at hSize ⊢; omega))
          (ih.nonBv x (by simp at hSize ⊢; omega)) hX hLX
        exact ListRelLift.cons (((eqValid_iff _ _).1 hV).2 M hM)
          (distinct_rel t ih n xs (by simp at hn ⊢; omega) (by simp at hSize ⊢; omega)
            hXs hLXs M hM)
      · exact absurd hE.symm hElem

theorem nonBvGoal_distinct (xs : List Term)
    (ih : IHyp (xs.foldl Term.Apply (Term.UOp UserOp.distinct))) :
    NonBvGoal (xs.foldl Term.Apply (Term.UOp UserOp.distinct)) := by
  intro hTrans hRTrans
  match xs, ih, hTrans, hRTrans with
  | [], _, hTrans, _ =>
      show EqValid (Term.UOp UserOp.distinct)
        (__bv_mk_intblast_step_non_bv (Term.UOp UserOp.distinct))
      rw [nb_uop]
      exact eqValid_refl hTrans
  | [L], ih, hTrans, hRTrans =>
      have he := nb_foldl (h := Term.UOp UserOp.distinct) (nb_uop _) (by simp) (by simp) [L]
        (ne_stuck_of_translation hRTrans)
      rw [he] at hRTrans ⊢
      change Tr (Term.Apply (Term.UOp UserOp.distinct) L) at hTrans
      change Tr (Term.Apply (Term.UOp UserOp.distinct) (argT L)) at hRTrans
      change EqValid (Term.Apply (Term.UOp UserOp.distinct) L)
        (Term.Apply (Term.UOp UserOp.distinct) (argT L))
      have hBool := distinct_has_bool_type_of_translation L hTrans
      have hBoolL := distinct_has_bool_type_of_translation _ hRTrans
      refine (eqValid_iff _ _).2 ⟨⟨hTrans, ?_⟩, fun M hM => ?_⟩
      · exact (show __smtx_typeof _ = SmtType.Bool from hBool).trans
          (show __smtx_typeof _ = SmtType.Bool from hBoolL).symm
      · rw [eo_to_smt_distinct_eq_of_translation L hTrans,
          eo_to_smt_distinct_eq_of_translation _ hRTrans]
        exact listRelLift_distinct M (distinct_rel _ ih _ L (Nat.lt_succ_self _)
          (by simp <;> omega) (elem_type_ne_none_of_distinct hTrans)
          (elem_type_ne_none_of_distinct hRTrans) M hM)
  | L :: a :: rest, _, hTrans, _ =>
      exfalso
      have hSp := appSpineRev_of_foldl (h := Term.UOp UserOp.distinct) (by intro f x h; cases h)
        (L :: a :: rest)
      exact hTrans (distinct_spine_long_none _ _ (Nat.lt_succ_self _) (by rw [hSp])
        (by rw [hSp]; simp)).2

/-! ## `$bv_mk_intblast_step_non_bv` -/

theorem nb_purify (y0 : Term) : ∀ ys : List Term,
    __bv_mk_intblast_step_non_bv
      (ys.foldl Term.Apply (Term.Apply (Term.UOp UserOp._at_purify) y0)) ≠ Term.Stuck →
    __bv_mk_intblast_step_non_bv
      (ys.foldl Term.Apply (Term.Apply (Term.UOp UserOp._at_purify) y0)) =
      (ys.map argT).foldl Term.Apply (Term.Apply (Term.UOp UserOp._at_purify) y0) :=
  nb_foldl (bv_mk_intblast_step_non_bv_purify_eq y0) (by simp) (by simp)

theorem nonBvGoal_step (t : Term) (ih : IHyp t) : NonBvGoal t := by
  have hFold := appSpineRev_foldl_lt _ t (Nat.lt_succ_self _)
  have hA := appSpineRev_head_not_apply_lt _ t (Nat.lt_succ_self _)
  generalize (appSpineRev t).1 = h at hFold hA
  generalize (appSpineRev t).2.reverse = xs at hFold
  subst hFold
  by_cases hB : h = Term.UOp UserOp.forall ∨ h = Term.UOp UserOp.exists ∨
      h = Term.UOp UserOp.lambda
  · rcases hB with rfl | rfl | rfl
    · exact nonBvGoal_binder UserOp.forall (Or.inl rfl) xs ih
    · exact nonBvGoal_binder UserOp.exists (Or.inr (Or.inl rfl)) xs ih
    · exact nonBvGoal_binder UserOp.lambda (Or.inr (Or.inr rfl)) xs ih
  by_cases hD : h = Term.UOp UserOp.distinct
  · subst hD; exact nonBvGoal_distinct xs ih
  have hSpecial : h ≠ Term.UOp UserOp.forall ∧ h ≠ Term.UOp UserOp.exists ∧
      h ≠ Term.UOp UserOp.lambda ∧ h ≠ Term.UOp UserOp.distinct :=
    ⟨fun e => hB (Or.inl e), fun e => hB (Or.inr (Or.inl e)),
      fun e => hB (Or.inr (Or.inr e)), hD⟩
  intro hTrans hRTrans
  have hNe := ne_stuck_of_translation hRTrans
  have hArgs := spine_args_translatable h xs hA hSpecial hTrans
  have hArg : ∀ y ∈ xs, Tr (argT y) → EqValid y (argT y) := fun y hy hT =>
    argT_valid (ih.step y (sizeOf_lt_foldl h xs y hy)) (ih.nonBv y (sizeOf_lt_foldl h xs y hy))
      (hArgs y hy) hT
  by_cases hU : h = Term.UOp UserOp.ubv_to_int
  · subst hU
    match xs, ih, hTrans, hRTrans with
    | [], _, hTrans, _ =>
        show EqValid (Term.UOp UserOp.ubv_to_int)
          (__bv_mk_intblast_step_non_bv (Term.UOp UserOp.ubv_to_int))
        rw [nb_uop]; exact eqValid_refl hTrans
    | [a], ih, hTrans, hRTrans => exact nonBvGoal_ubv (ih.term a (by simp <;> omega)) hTrans hRTrans
    | a :: b :: rest, _, hTrans, _ =>
        exfalso
        have hSp := appSpineRev_of_foldl (h := Term.UOp UserOp.ubv_to_int)
          (by intro f x h; cases h) (a :: b :: rest)
        exact hTrans (ubv_spine_long_none _ _ (Nat.lt_succ_self _) (by rw [hSp])
          (by rw [hSp]; simp)).2
  by_cases hP : h = Term.UOp UserOp._at_purify
  · subst hP
    cases xs with
    | nil =>
        show EqValid (Term.UOp UserOp._at_purify)
          (__bv_mk_intblast_step_non_bv (Term.UOp UserOp._at_purify))
        rw [nb_uop]; exact eqValid_refl hTrans
    | cons y0 ys =>
        have he := nb_purify y0 ys hNe
        change Tr (__bv_mk_intblast_step_non_bv (ys.foldl Term.Apply
          (Term.Apply (Term.UOp UserOp._at_purify) y0))) at hRTrans
        change EqValid _ (__bv_mk_intblast_step_non_bv (ys.foldl Term.Apply
          (Term.Apply (Term.UOp UserOp._at_purify) y0)))
        rw [he] at hRTrans ⊢
        have hR := spine_args_translatable (Term.UOp UserOp._at_purify) (y0 :: ys.map argT)
          hA hSpecial hRTrans
        refine eqValid_spine (Term.UOp UserOp._at_purify) (y0 :: ys) (y0 :: ys.map argT) hTrans
          (List.Forall₂.cons (eqValid_refl (hArgs y0 (by simp))) ?_)
        exact forall2_map_of_mem ys (fun y hy => hArg y (by simp [hy])
          (hR _ (by simp only [List.mem_cons, List.mem_map]; exact Or.inr ⟨y, hy, rfl⟩)))
  by_cases hS : h = Term.Stuck
  · subst hS
    by_cases hx : xs = []
    · subst hx; exact absurd hTrans not_tr_stuck
    · exact absurd (nb_foldl_stuck xs hx) hNe
  have he := nb_foldl (nb_of_not_apply hA) hU hP xs hNe
  rw [he] at hRTrans ⊢
  have hR := spine_args_translatable h (xs.map argT) hA hSpecial hRTrans
  exact eqValid_spine h xs _ hTrans (forall2_map_of_mem xs (fun y hy =>
    hArg y hy (hR _ (List.mem_map_of_mem hy))))

/-! ## `$bv_mk_intblast_step` -/

theorem ty_of_is_bv {a : Term} (hT : Tr a)
    (h : __bv_intblast_is_bv_type (__eo_typeof a) = Term.Boolean true) :
    ∃ w, ty a = SmtType.BitVec w := by
  have hb := TranslationProofs.eo_to_smt_type_typeof_of_smt_type a rfl hT
  obtain ⟨n, hn⟩ : ∃ n, __eo_typeof a = Term.Apply (Term.UOp UserOp.BitVec) n := by
    rw [__bv_intblast_is_bv_type.eq_def] at h
    split at h
    · simp at h
    · rename_i heq; exact ⟨_, heq⟩
    · simp at h
  rw [hn] at hb
  have hNN : __eo_to_smt_type (Term.Apply (Term.UOp UserOp.BitVec) n) ≠ SmtType.None := by
    rw [hb]; exact hT
  cases n with
  | Numeral k =>
      rw [TranslationProofs.eo_to_smt_type_bitvec] at hb hNN
      unfold native_ite at hb hNN
      split at hb
      · exact ⟨_, hb.symm⟩
      · rename_i hk; simp [hk] at hNN
  | _ => exact absurd (by simp [__eo_to_smt_type]) hNN

theorem stepGoal_step (t : Term) (ih : IHyp t) (hN : NonBvGoal t) : StepGoal t := by
  by_cases h1 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b
  · obtain ⟨a, b, rfl⟩ := h1
    intro hf hTr
    have hT : Tr (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b) := by
      show __smtx_typeof _ ≠ SmtType.None
      rw [show __smtx_typeof (__eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b)) = _
        from hf]; simp
    obtain ⟨hab, hNN⟩ := inv_eq hT
    rw [bv_mk_intblast_step_eq_eq] at hTr ⊢
    rcases eo_ite_cases rfl (ne_stuck_of_translation hTr) with ⟨hc, hr⟩ | ⟨-, hr⟩
    · obtain ⟨w, ha⟩ := ty_of_is_bv hNN hc
      rw [← hr] at hTr ⊢
      exact stepGoal_eq_bv (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega)) ha
        (hab ▸ ha) hf hTr
    · rw [← hr] at hTr ⊢
      exact hN hT hTr
  by_cases h2 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvult) a) b
  · obtain ⟨a, b, rfl⟩ := h2
    exact stepGoal_bvult (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h3 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvslt) a) b
  · obtain ⟨a, b, rfl⟩ := h3
    exact stepGoal_bvslt (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h4 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvuaddo) a) b
  · obtain ⟨a, b, rfl⟩ := h4
    exact stepGoal_bvuaddo (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h5 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvsaddo) a) b
  · obtain ⟨a, b, rfl⟩ := h5
    exact stepGoal_bvsaddo (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h6 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvumulo) a) b
  · obtain ⟨a, b, rfl⟩ := h6
    exact stepGoal_bvumulo (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h7 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvsmulo) a) b
  · obtain ⟨a, b, rfl⟩ := h7
    exact stepGoal_bvsmulo (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h8 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvusubo) a) b
  · obtain ⟨a, b, rfl⟩ := h8
    exact stepGoal_bvusubo (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h9 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvssubo) a) b
  · obtain ⟨a, b, rfl⟩ := h9
    exact stepGoal_bvssubo (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  intro hf hTr
  have hT : Tr t := by
    show __smtx_typeof _ ≠ SmtType.None
    rw [show __smtx_typeof (__eo_to_smt t) = _ from hf]; simp
  have he := bv_mk_intblast_step_other_eq t (ne_stuck_of_translation hT) (not_app2_inv h1)
    (not_app2_inv h2) (not_app2_inv h3) (not_app2_inv h4) (not_app2_inv h5) (not_app2_inv h6)
    (not_app2_inv h7) (not_app2_inv h8) (not_app2_inv h9)
  rw [he] at hTr ⊢
  exact hN hT hTr

/-! ## `$bv_mk_intblast_step_term` -/

theorem termGoal_step (t : Term) (ih : IHyp t) : TermGoal t := by
  by_cases h1 : ∃ a, t = Term.Apply (Term.UOp UserOp.bvnot) a
  · obtain ⟨a, rfl⟩ := h1; exact termGoal_bvnot (ih.term a (by simp))
  by_cases h2 : ∃ u l a, t = Term.Apply (Term.UOp2 UserOp2.extract u l) a
  · obtain ⟨u, l, a, rfl⟩ := h2; exact termGoal_extract (ih.term a (by simp <;> omega))
  by_cases h3 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.concat) a) b
  · obtain ⟨a, b, rfl⟩ := h3; exact termGoal_concat ih.term
  by_cases h4 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvor) a) b
  · obtain ⟨a, b, rfl⟩ := h4
    exact termGoal_bitop bitOp_or (bv_mk_intblast_step_term_bvor_eq a b) ih.term
  by_cases h5 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) a) b
  · obtain ⟨a, b, rfl⟩ := h5
    exact termGoal_bitop bitOp_xor (bv_mk_intblast_step_term_bvxor_eq a b) ih.term
  by_cases h6 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvand) a) b
  · obtain ⟨a, b, rfl⟩ := h6
    exact termGoal_bitop bitOp_and (bv_mk_intblast_step_term_bvand_eq a b) ih.term
  by_cases h7 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvshl) a) b
  · obtain ⟨a, b, rfl⟩ := h7
    exact termGoal_bvshl (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h8 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvlshr) a) b
  · obtain ⟨a, b, rfl⟩ := h8
    exact termGoal_bvlshr (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h9 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvashr) a) b
  · obtain ⟨a, b, rfl⟩ := h9
    exact termGoal_bvashr (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h10 : ∃ c a b, t =
      Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.bvite) c) a) b
  · obtain ⟨c, a, b, rfl⟩ := h10
    exact termGoal_bvite (ih.term c (by simp <;> omega)) (ih.term a (by simp <;> omega))
      (ih.term b (by simp <;> omega))
  by_cases h11 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvcomp) a) b
  · obtain ⟨a, b, rfl⟩ := h11
    exact termGoal_bvcomp (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h12 : ∃ u a, t = Term.Apply (Term.UOp1 UserOp1.sign_extend u) a
  · obtain ⟨u, a, rfl⟩ := h12; exact termGoal_sign_extend (ih.term a (by simp <;> omega))
  by_cases h13 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) a) b
  · obtain ⟨a, b, rfl⟩ := h13; exact termGoal_bvadd ih.term
  by_cases h14 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) a) b
  · obtain ⟨a, b, rfl⟩ := h14; exact termGoal_bvmul ih.term
  by_cases h15 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvudiv) a) b
  · obtain ⟨a, b, rfl⟩ := h15
    exact termGoal_bvudiv (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h16 : ∃ a b, t = Term.Apply (Term.Apply (Term.UOp UserOp.bvurem) a) b
  · obtain ⟨a, b, rfl⟩ := h16
    exact termGoal_bvurem (ih.term a (by simp <;> omega)) (ih.term b (by simp <;> omega))
  by_cases h17 : ∃ a, t = Term.Apply (Term.UOp UserOp.bvneg) a
  · obtain ⟨a, rfl⟩ := h17; exact termGoal_bvneg (ih.term a (by simp))
  by_cases h18 : ∃ c a b, t = Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) a) b
  · obtain ⟨c, a, b, rfl⟩ := h18
    exact termGoal_ite (ih.step c (by simp <;> omega)) (ih.term a (by simp <;> omega))
      (ih.term b (by simp <;> omega))
  by_cases h19 : ∃ u i, t = Term.Apply (Term.UOp1 UserOp1.int_to_bv u) i
  · obtain ⟨u, i, rfl⟩ := h19; exact termGoal_int_to_bv (ih.nonBv i (by simp <;> omega))
  intro w hTy hTr
  exact termGoal_leaf (bv_mk_intblast_step_term_other_eq t (ne_stuck_of_bv hTy)
    (fun a h => h1 ⟨a, h⟩) (fun u l a h => h2 ⟨u, l, a, h⟩) (fun a b h => h3 ⟨a, b, h⟩)
    (fun a b h => h4 ⟨a, b, h⟩) (fun a b h => h5 ⟨a, b, h⟩) (fun a b h => h6 ⟨a, b, h⟩)
    (fun a b h => h7 ⟨a, b, h⟩) (fun a b h => h8 ⟨a, b, h⟩) (fun a b h => h9 ⟨a, b, h⟩)
    (fun c a b h => h10 ⟨c, a, b, h⟩) (fun a b h => h11 ⟨a, b, h⟩) (fun u a h => h12 ⟨u, a, h⟩)
    (fun a b h => h13 ⟨a, b, h⟩) (fun a b h => h14 ⟨a, b, h⟩) (fun a b h => h15 ⟨a, b, h⟩)
    (fun a b h => h16 ⟨a, b, h⟩) (fun a h => h17 ⟨a, h⟩) (fun c a b h => h18 ⟨c, a, b, h⟩)
    (fun u i h => h19 ⟨u, i, h⟩)) w hTy hTr

/-! ## The induction -/

theorem intblast_goals : ∀ (n : Nat) (t : Term), sizeOf t < n →
    TermGoal t ∧ StepGoal t ∧ NonBvGoal t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => by
      have ih : IHyp t :=
        { term := fun x hx => (intblast_goals n x (by omega)).1
          step := fun x hx => (intblast_goals n x (by omega)).2.1
          nonBv := fun x hx => (intblast_goals n x (by omega)).2.2 }
      have hN := nonBvGoal_step t ih
      exact ⟨termGoal_step t ih, stepGoal_step t ih hN, hN⟩

theorem op2_ret_bool {T U : SmtType}
    (h : __smtx_typeof_bv_op_2_ret T U SmtType.Bool ≠ SmtType.None) :
    __smtx_typeof_bv_op_2_ret T U SmtType.Bool = SmtType.Bool := by
  obtain ⟨w, rfl, rfl⟩ := op2_ret_inv h
  simp [__smtx_typeof_bv_op_2_ret, native_ite, native_nateq]

/-- Int-blasting a well-typed term does not change its value. The rule does not
check that the term is a formula, so this holds for any term. -/
theorem step_valid (a : Term) (hT : Tr a) (hR : Tr (__bv_mk_intblast_step a)) :
    EqValid a (__bv_mk_intblast_step a) := by
  obtain ⟨-, hS, hN⟩ := intblast_goals (sizeOf a + 1) a (Nat.lt_succ_self _)
  by_cases hTy : ty a = SmtType.Bool
  · exact hS hTy hR
  have hEq : (∃ x y, a = Term.Apply (Term.Apply (Term.UOp UserOp.eq) x) y) → False := by
    rintro ⟨x, y, rfl⟩
    exact hTy (eq_bool_of_translation hT)
  have hCmp : ∀ op : UserOp, (∀ x y, ty (Term.Apply (Term.Apply (Term.UOp op) x) y) =
      __smtx_typeof_bv_op_2_ret (ty x) (ty y) SmtType.Bool) →
      ∀ x y, a = Term.Apply (Term.Apply (Term.UOp op) x) y → False := by
    rintro op hop x y rfl
    refine hTy ?_
    rw [hop]
    refine op2_ret_bool ?_
    rw [← hop]; exact hT
  have he := bv_mk_intblast_step_other_eq a (ne_stuck_of_translation hT)
    (fun x y h => hEq ⟨x, y, h⟩)
    (hCmp _ (fun x y => by simp only [ty, __eo_to_smt, __smtx_typeof]))
    (hCmp _ (fun x y => by simp only [ty, __eo_to_smt, __smtx_typeof]))
    (hCmp _ (fun x y => by simp only [ty, __eo_to_smt, __smtx_typeof]))
    (hCmp _ (fun x y => by simp only [ty, __eo_to_smt, __smtx_typeof]))
    (hCmp _ (fun x y => by simp only [ty, __eo_to_smt, __smtx_typeof]))
    (hCmp _ (fun x y => by simp only [ty, __eo_to_smt, __smtx_typeof]))
    (hCmp _ (fun x y => by simp only [ty, __eo_to_smt, __smtx_typeof]))
    (hCmp _ (fun x y => by simp only [ty, __eo_to_smt, __smtx_typeof]))
  rw [he] at hR ⊢
  exact hN hT hR

end BvIntblastSupport
