module

public import CpcBags.Proofs.BagFilterMap
import all CpcBags.Proofs.BagFilterMap

/-!
# Soundness of the rewrite rules of bags

The RARE rules of bags in `proofs/eo/cpc/expert/rules/RewritesExpert.eo`
(cvc5), and the rewrite rule BAGS_TABLE_PROJECT_ELIM of
`proofs/eo/cpc/expert/rules/Bags.eo`, proven sound as the rules of
`BagRules.lean` are: each conclusion, translated to the SMT-LIB terms of the
embedding, evaluates to true in every model.

`bag.member`, `bag.subbag` and `table.project` are eliminated by the
semantics, the way the bags rewriter of cvc5 eliminates them:

```smt2
(bag.member x a)        ; becomes (>= (bag.count x a) 1)
(bag.subbag a b)        ; becomes (= (bag.difference_subtract a b) (as bag.empty (Bag T)))
(table.project L a)     ; becomes (bag.map (lambda ((@ T)) (tuple.project L @)) a)
```

so the two elimination rules are an equality of a term with itself, and
BAGS_TABLE_PROJECT_ELIM is one of two maps whose functions agree
(`bags_map_congr`).
-/

public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Smtm
namespace Bags

open SmtEval

/-- A term that does not evaluate to a regular language is equal to itself. -/
theorem eval_eq_self (M : SmtModel) (t : SmtTerm)
    (h : ∀ r, __smtx_model_eval M t ≠ SmtValue.RegLan r) :
    __smtx_model_eval M (SmtTerm.eq t t) = SmtValue.Boolean true := by
  show __smtx_model_eval_eq _ _ = _
  rw [eval_eq_of_not_reglan h]
  simp

theorem eval_geq_not_reglan (M : SmtModel) (x y : SmtTerm) :
    ∀ r, __smtx_model_eval M (SmtTerm.geq x y) ≠ SmtValue.RegLan r := by
  intro r
  show __smtx_model_eval_leq _ _ ≠ _
  generalize __smtx_model_eval M y = v
  generalize __smtx_model_eval M x = w
  cases v <;> cases w <;> simp [__smtx_model_eval_leq]

theorem eval_eq_not_reglan (M : SmtModel) (x y : SmtTerm) :
    ∀ r, __smtx_model_eval M (SmtTerm.eq x y) ≠ SmtValue.RegLan r := by
  intro r
  show __smtx_model_eval_eq _ _ ≠ _
  generalize __smtx_model_eval M x = v
  generalize __smtx_model_eval M y = w
  cases v <;> cases w <;> simp [__smtx_model_eval_eq]

/-! ## bags-member-elim -/

/-- `(= (bag.member x a) (>= (bag.count x a) 1))`, whose left side `bag.member`
is eliminated into its right side. -/
theorem bags_member_elim (M : SmtModel) (x a : SmtTerm) :
    __smtx_model_eval M
        (SmtTerm.eq (SmtTerm.geq (SmtTerm.bag_count x a) (SmtTerm.Numeral 1))
          (SmtTerm.geq (SmtTerm.bag_count x a) (SmtTerm.Numeral 1))) =
      SmtValue.Boolean true :=
  eval_eq_self M _ (eval_geq_not_reglan M _ _)

/-! ## bags-subbag-elim -/

/-- `(= (bag.subbag a b) (= (bag.difference_subtract a b) (as bag.empty (Bag T))))`,
whose left side `bag.subbag` is eliminated into its right side. -/
theorem bags_subbag_elim (M : SmtModel) (a b : SmtTerm) (T : SmtType) :
    __smtx_model_eval M
        (SmtTerm.eq
          (SmtTerm.eq (SmtTerm.bag_difference_subtract a b) (SmtTerm.bag_empty T))
          (SmtTerm.eq (SmtTerm.bag_difference_subtract a b) (SmtTerm.bag_empty T))) =
      SmtValue.Boolean true :=
  eval_eq_self M _ (eval_eq_not_reglan M _ _)

/-! ## bags-count-empty -/

/-- `(= a (as bag.empty (Bag T)))` implies `(= (bag.count x a) 0)`. -/
theorem bags_count_empty (M : SmtModel) (x a : SmtTerm) (T : SmtType)
    (hprem : __smtx_model_eval M (SmtTerm.eq a (SmtTerm.bag_empty T)) =
      SmtValue.Boolean true) :
    __smtx_model_eval M (SmtTerm.eq (SmtTerm.bag_count x a) (SmtTerm.Numeral 0)) =
      SmtValue.Boolean true := by
  have ha : __smtx_model_eval M a = SmtValue.Bag (SmtMap.default T (SmtValue.Numeral 0)) := by
    have h : __smtx_model_eval_eq (__smtx_model_eval M a)
        (SmtValue.Bag (SmtMap.default T (SmtValue.Numeral 0))) = SmtValue.Boolean true := hprem
    generalize __smtx_model_eval M a = v at h ⊢
    cases v <;> simp_all [__smtx_model_eval_eq, native_veq]
  show __smtx_model_eval_eq (__smtx_model_eval_bag_count _ _) (SmtValue.Numeral 0) = _
  rw [ha]
  simp [__smtx_model_eval_bag_count, __smtx_bag_count, lookup_default, eval_eq_numeral]

/-! ## bags-count-bag-make -/

/-- `(= (> c 0) true)` implies `(= (bag.count x (bag x c)) c)`. -/
theorem bags_count_bag_make (M : SmtModel) (x c : SmtTerm) {n : Int}
    (hc : __smtx_model_eval M c = SmtValue.Numeral n)
    (hprem : __smtx_model_eval M
      (SmtTerm.eq (SmtTerm.gt c (SmtTerm.Numeral 0)) (SmtTerm.Boolean true)) =
        SmtValue.Boolean true) :
    __smtx_model_eval M (SmtTerm.eq (SmtTerm.bag_count x (SmtTerm.bag x c)) c) =
      SmtValue.Boolean true := by
  have hn : 0 < n := by
    have h : __smtx_model_eval_eq (__smtx_model_eval_gt (__smtx_model_eval M c)
        (SmtValue.Numeral 0)) (SmtValue.Boolean true) = SmtValue.Boolean true := hprem
    rw [hc] at h
    simpa [__smtx_model_eval_gt, __smtx_model_eval_lt, __smtx_model_eval_eq, native_veq,
      native_zlt] using h
  show __smtx_model_eval_eq (__smtx_model_eval_bag_count _
    (__smtx_model_eval_bag _ _)) _ = _
  rw [hc]
  simp [__smtx_model_eval_bag_count, __smtx_model_eval_bag, __smtx_bag_make, native_ite,
    native_zlt, hn, __smtx_bag_count, lookup_cons, eval_eq_numeral]

/-! ## BAGS_TABLE_PROJECT_ELIM -/

/-- Two maps of `a` by lambdas whose bodies evaluate to the same function `G`
are equal. The lambdas are of variables `s1` and `s2` and bodies `F1` and
`F2`, of one type. -/
theorem bags_map_congr (M : SmtModel) (T : SmtType) (s1 s2 : native_String)
    (F1 F2 a : SmtTerm) {m : SmtMap} (G : SmtValue → SmtValue)
    (ha : __smtx_model_eval M a = SmtValue.Bag m)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hF : __smtx_typeof F1 = __smtx_typeof F2)
    (hU : __smtx_typeof F1 ≠ SmtType.RegLan)
    (hs1 : s1 ≠ nX ∨ T ≠ __smtx_typeof F1) (hs2 : s2 ≠ nX ∨ T ≠ __smtx_typeof F1)
    (hG1 : ∀ B y C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T (__smtx_typeof F1) s1 (SmtValue.Bag m) B y C w) F1 =
        G w)
    (hG2 : ∀ B y C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T (__smtx_typeof F1) s2 (SmtValue.Bag m) B y C w) F2 =
        G w)
    (hGelem : ∀ w, Elem M.usortDom T w → Elem M.usortDom (__smtx_typeof F1) (G w))
    (hT : ∃ x, Elem M.usortDom T x) :
    __smtx_model_eval M
        (SmtTerm.eq (__eo_to_smt_bags_map T (SmtTerm.lam s1 T F1) a)
          (__eo_to_smt_bags_map T (SmtTerm.lam s2 T F2) a)) =
      SmtValue.Boolean true := by
  obtain ⟨hel1, hc1⟩ := eval_bags_map M T s1 F1 a G ha hac haty hU hs1 hG1 hGelem hT
  have hU2 : __smtx_typeof F2 ≠ SmtType.RegLan := hF ▸ hU
  have hs2' : s2 ≠ nX ∨ T ≠ __smtx_typeof F2 := hF ▸ hs2
  have hG2' : ∀ B y C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T (__smtx_typeof F2) s2 (SmtValue.Bag m) B y C w) F2 =
        G w := hF ▸ hG2
  have hGelem2 : ∀ w, Elem M.usortDom T w → Elem M.usortDom (__smtx_typeof F2) (G w) :=
    hF ▸ hGelem
  obtain ⟨hel2, hc2⟩ := eval_bags_map M T s2 F2 a G ha hac haty hU2 hs2' hG2' hGelem2 hT
  rw [← hF] at hel2 hc2
  obtain ⟨x, hx⟩ := hT
  obtain ⟨mc1, h1⟩ := bag_of_count_numeral (hc1 _ (hGelem x hx))
  obtain ⟨mc2, h2⟩ := bag_of_count_numeral (hc2 _ (hGelem x hx))
  rw [h1] at hel1 hc1
  rw [h2] at hel2 hc2
  obtain ⟨hcc1, hcd1, _, hct1⟩ := bag_facts hel1
  obtain ⟨hcc2, hcd2, _, hct2⟩ := bag_facts hel2
  have hEq : mc1 = mc2 := by
    refine map_ext M.usortDom mc1 mc2 (__smtx_typeof F1) SmtType.Int hcc1 hcc2 hct1 hct2
      (hcd1.trans hcd2.symm) ?_
    intro i hit hic
    have e1 := hc1 i ⟨hit, hic⟩
    have e2 := hc2 i ⟨hit, hic⟩
    simp only [__smtx_bag_count] at e1 e2
    rw [e1, e2]
  subst hEq
  show __smtx_model_eval_eq _ _ = _
  rw [h1, h2]
  simp [__smtx_model_eval_eq, native_veq]

/-- `(= (table.project L a) (bag.map (lambda ((t T)) (tuple.project L t)) a))`.
The left side is the map of the lambda of variable `@` and body `P1`, the
projection of `@` on `L`, and the right side the map of the lambda of
variable `t` and body `P2`, the projection of `t`. Both bodies evaluate to the
projection `G` of the element their variable is bound to. -/
theorem bags_table_project_elim (M : SmtModel) (T : SmtType) (t : native_String)
    (P1 P2 a : SmtTerm) {m : SmtMap} (G : SmtValue → SmtValue)
    (ha : __smtx_model_eval M a = SmtValue.Bag m)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hP : __smtx_typeof P1 = __smtx_typeof P2)
    (hU : __smtx_typeof P1 ≠ SmtType.RegLan)
    (ht : t ≠ nX ∨ T ≠ __smtx_typeof P1)
    (hG1 : ∀ B y C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T (__smtx_typeof P1) nA (SmtValue.Bag m) B y C w) P1 =
        G w)
    (hG2 : ∀ B y C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T (__smtx_typeof P1) t (SmtValue.Bag m) B y C w) P2 =
        G w)
    (hGelem : ∀ w, Elem M.usortDom T w → Elem M.usortDom (__smtx_typeof P1) (G w))
    (hT : ∃ x, Elem M.usortDom T x) :
    __smtx_model_eval M
        (SmtTerm.eq (__eo_to_smt_bags_map T (SmtTerm.lam nA T P1) a)
          (__eo_to_smt_bags_map T (SmtTerm.lam t T P2) a)) =
      SmtValue.Boolean true :=
  bags_map_congr M T nA t P1 P2 a G ha hac haty hP hU (Or.inl nA_ne_nX) ht hG1 hG2 hGelem hT

end Bags
end Smtm
