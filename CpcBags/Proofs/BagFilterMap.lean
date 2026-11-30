module

public import CpcBags.Proofs.BagExt
import all CpcBags.Proofs.BagExt
public import CpcBags.Proofs.BagRules
import all CpcBags.Proofs.BagRules
public import CpcBags.SmtTranslate
import all CpcBags.SmtTranslate

/-!
# Soundness of the filter and map rules of bags

`install/defs/bags/Cpc.eos.patch` gives `bag.filter` and `bag.map` the
meaning their defining property says, as a `choice` of a bag over a `forall`
of its elements (see `__eo_to_smt_bags_filter` and `__eo_to_smt_bags_map`):

```smt2
(bag.filter p a)   ; the bag b with (= (bag.count x b) (ite (p x) (bag.count x a) 0))
(bag.map f a)      ; the bag b with (= (bag.count y b) (bag.card (bag.filter (= (f x) y) a)))
```

This file shows that such a bag exists, by building it from the map of `a`
(`filterMap` and `mapMap`), so that the `choice` picks a bag with the
property, and proves the rules BAGS_FILTER_UP, BAGS_FILTER_DOWN and
BAGS_MAP_UP sound against it, as `BagRules.lean` does for the other rules.

The rules apply the function by substitution, so that their conclusions are
first-order: `(P e)` is the body of `P` with `e` for its variable. A
hypothesis of each theorem says that this term evaluates to what the body
does with its variable bound to `e`, which is what substitution preserves.
-/

public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Smtm
namespace Bags

open SmtEval

/-! ## Evaluating the binders of the encodings -/

theorem eval_bind_eq (M : SmtModel) (bs : SmtBindings) (x : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bind bs x) =
      __smtx_model_eval (__smtx_model_eval.push_bindings M M bs) x := by
  rw [__smtx_model_eval.eq_def]

theorem push_bindings_nil (M N : SmtModel) :
    __smtx_model_eval.push_bindings M N SmtBindings.nil = N := by
  rw [__smtx_model_eval.push_bindings.eq_def]

theorem push_bindings_cons (M N : SmtModel) (s : native_String) (T : SmtType)
    (v : SmtTerm) (bs : SmtBindings) :
    __smtx_model_eval.push_bindings M N (SmtBindings.cons s T v bs) =
      __smtx_model_eval.push_bindings M (native_model_push N s T (__smtx_model_eval M v)) bs := by
  rw [__smtx_model_eval.push_bindings.eq_def]

theorem eval_bind_single (M : SmtModel) (s : native_String) (T : SmtType) (t b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.bind (SmtBindings.cons s T t SmtBindings.nil) b) =
      __smtx_model_eval (native_model_push M s T (__smtx_model_eval M t)) b := by
  rw [eval_bind_eq, push_bindings_cons, push_bindings_nil]

theorem eval_choice (M : SmtModel) (s : native_String) (T : SmtType) (b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.choice s T b) = native_eval_choice M s T b := rfl

theorem eval_forall (M : SmtModel) (s : native_String) (T : SmtType) (b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.forall s T b) = native_eval_forall M s T b := rfl

theorem eval_var (M : SmtModel) (s : native_String) (T : SmtType) :
    __smtx_model_eval M (SmtTerm.Var s T) = native_model_var_lookup M s T := rfl

theorem lookup_push_same (M : SmtModel) (s : native_String) (T : SmtType) (v : SmtValue) :
    native_model_var_lookup (native_model_push M s T v) s T = v := by
  simp [native_model_var_lookup, native_model_push]

theorem lookup_push_other (M : SmtModel) (s s' : native_String) (T T' : SmtType)
    (v : SmtValue) (h : s ≠ s' ∨ T ≠ T') :
    native_model_var_lookup (native_model_push M s' T' v) s T =
      native_model_var_lookup M s T := by
  simp only [native_model_var_lookup, native_model_push]
  rw [ite_f]
  intro hk
  simp only [SmtModelKey.mk.injEq, true_and] at hk
  rcases h with h | h
  · exact h hk.1
  · exact h hk.2

theorem push_usortDom (M : SmtModel) (s : native_String) (T : SmtType) (v : SmtValue) :
    (native_model_push M s T v).usortDom = M.usortDom := rfl

/-- Whether a value is a canonical value of type `T` in the sort domains `uc`. -/
def Elem (uc : SmtUSortDom) (T : SmtType) (v : SmtValue) : Prop :=
  __smtx_typeof_value v = T ∧ __smtx_value_canonical uc v = true

/-- If the body of a choice holds for some value, the choice is such a value. -/
theorem choice_spec_of_exists (M : SmtModel) (s : native_String) (T : SmtType) (b : SmtTerm)
    (h : ∃ v, Elem M.usortDom T v ∧
      __smtx_model_eval (native_model_push M s T v) b = SmtValue.Boolean true) :
    Elem M.usortDom T (native_eval_choice M s T b) ∧
      __smtx_model_eval (native_model_push M s T (native_eval_choice M s T b)) b =
        SmtValue.Boolean true := by
  classical
  have hSat : ∃ v : SmtValue, __smtx_typeof_value v = T ∧
      __smtx_value_canonical M.usortDom v = true ∧
      __smtx_model_eval (native_model_push M s T v) b = SmtValue.Boolean true := by
    obtain ⟨v, ⟨hty, hc⟩, hb⟩ := h
    exact ⟨v, hty, hc, hb⟩
  have hc : native_eval_choice M s T b = Classical.choose hSat := by
    rw [dite_eq_left hSat]
  rw [hc]
  exact ⟨⟨(Classical.choose_spec hSat).1, (Classical.choose_spec hSat).2.1⟩,
    (Classical.choose_spec hSat).2.2⟩

/-- A forall is true exactly when its body holds for every canonical value of the type. -/
theorem forall_true_iff (M : SmtModel) (s : native_String) (T : SmtType) (b : SmtTerm) :
    native_eval_forall M s T b = SmtValue.Boolean true ↔
      ∀ v, Elem M.usortDom T v →
        __smtx_model_eval (native_model_push M s T v) b = SmtValue.Boolean true := by
  classical
  constructor
  · intro h v ⟨hty, hc⟩
    by_cases hAll : ∀ v : SmtValue, __smtx_typeof_value v = T →
        __smtx_value_canonical M.usortDom v = true →
        __smtx_model_eval (native_model_push M s T v) b = SmtValue.Boolean true
    · exact hAll v hty hc
    · rw [dite_eq_right hAll] at h; cases h
  · intro h
    have hAll : ∀ v : SmtValue, __smtx_typeof_value v = T →
        __smtx_value_canonical M.usortDom v = true →
        __smtx_model_eval (native_model_push M s T v) b = SmtValue.Boolean true :=
      fun v hty hc => h v ⟨hty, hc⟩
    rw [dite_eq_left hAll]

/-! ## The map of a filter -/

/-- The entries of `m` whose key satisfies `p`. -/
def filterMap (p : SmtValue → Bool) : SmtMap → SmtMap
  | .cons i e m => if p i then .cons i e (filterMap p m) else filterMap p m
  | .default T d => .default T d

theorem get_default_filter (p : SmtValue → Bool) :
    ∀ m, __smtx_map_get_default (filterMap p m) = __smtx_map_get_default m
  | .cons i e m => by
      by_cases h : p i
      · simp [filterMap, h, get_default_cons, get_default_filter p m]
      · simp [filterMap, h, get_default_cons, get_default_filter p m]
  | .default T d => by simp [filterMap]

theorem lookup_filter (p : SmtValue → Bool) : ∀ (m : SmtMap) (i : SmtValue),
    __smtx_map_lookup (filterMap p m) i =
      if p i then __smtx_map_lookup m i else __smtx_map_get_default m
  | .cons j e m, i => by
      have ih := lookup_filter p m i
      by_cases hj : p j
      · simp only [filterMap, hj, ite_true, lookup_cons, get_default_cons]
        by_cases hji : j = i
        · subst hji; simp [hj]
        · simp [hji, ih]
      · simp only [filterMap, hj, Bool.false_eq_true, ite_false, get_default_cons, ih,
          lookup_cons]
        by_cases hji : j = i
        · subst hji; simp [hj]
        · simp [hji]
  | .default T d, i => by simp [filterMap, lookup_default, __smtx_map_get_default]

theorem keys_filter (p : SmtValue → Bool) :
    ∀ (m : SmtMap) (k : SmtValue), k ∈ keys (filterMap p m) → k ∈ keys m
  | .cons i e m, k, h => by
      by_cases hi : p i
      · simp only [filterMap, hi, ite_true, keys, List.mem_cons] at h ⊢
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (keys_filter p m k h)
      · simp only [filterMap, hi, Bool.false_eq_true, ite_false] at h
        simp only [keys, List.mem_cons]
        exact Or.inr (keys_filter p m k h)
  | .default T d, k, h => by simp [filterMap, keys] at h

theorem counts_pos_filter (p : SmtValue → Bool) :
    ∀ (m : SmtMap), __smtx_bag_counts_pos m = true →
      __smtx_bag_counts_pos (filterMap p m) = true
  | .cons i e m, h => by
      cases e with
      | Numeral n =>
          simp only [__smtx_bag_counts_pos, native_and, Bool.and_eq_true] at h
          by_cases hi : p i
          · simp only [filterMap, hi, ite_true, __smtx_bag_counts_pos, native_and,
              Bool.and_eq_true]
            exact ⟨h.1, counts_pos_filter p m h.2⟩
          · simp only [filterMap, hi, Bool.false_eq_true, ite_false]
            exact counts_pos_filter p m h.2
      | _ => simp [__smtx_bag_counts_pos] at h
  | .default T d, _ => by simp [filterMap, __smtx_bag_counts_pos]

theorem typeof_filter (p : SmtValue → Bool) :
    ∀ (m : SmtMap) (T U : SmtType), __smtx_typeof_map_value m = SmtType.Map T U →
      __smtx_typeof_map_value (filterMap p m) = SmtType.Map T U
  | .cons i e m, T, U, h => by
      have hrest : __smtx_typeof_map_value m = SmtType.Map T U := (typeof_cons h).2
      have ih := typeof_filter p m T U hrest
      by_cases hi : p i
      · simp only [filterMap, hi, ite_true]
        simp only [__smtx_typeof_map_value, native_ite, native_Teq] at h ⊢
        rw [hrest] at h
        rw [ih]
        exact h
      · simp only [filterMap, hi, Bool.false_eq_true, ite_false]
        exact ih
  | .default T' d, T, U, h => by simpa [filterMap] using h

/-- The value canonical facts of an entry. -/
theorem canonical_cons_full {uc : SmtUSortDom} {i e : SmtValue} {m : SmtMap}
    (h : __smtx_map_canonical uc (.cons i e m) = true) :
    __smtx_value_canonical uc i = true ∧ __smtx_value_canonical uc e = true ∧
      __smtx_map_canonical uc m = true ∧
      __smtx_map_entries_ordered_after i m = true ∧ e ≠ __smtx_map_get_default m := by
  simp only [__smtx_map_canonical, native_and, native_not, native_veq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem canonical_of_cons {uc : SmtUSortDom} {i e : SmtValue} {m : SmtMap}
    (hi : __smtx_value_canonical uc i = true) (he : __smtx_value_canonical uc e = true)
    (hm : __smtx_map_canonical uc m = true)
    (hord : __smtx_map_entries_ordered_after i m = true)
    (hne : e ≠ __smtx_map_get_default m) :
    __smtx_map_canonical uc (.cons i e m) = true := by
  simp only [__smtx_map_canonical, native_and, native_not, native_veq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨hi, he⟩, hm⟩, hord⟩, hne⟩

/-- In a sorted map, a map whose keys are among those after `i` is ordered after `i`. -/
theorem ordered_after_of_keys {i : SmtValue} {m : SmtMap}
    (h : ∀ k ∈ keys m, native_vcmp k i = true) : __smtx_map_entries_ordered_after i m = true := by
  cases m with
  | cons j e m => simp only [__smtx_map_entries_ordered_after]; exact h j (by simp [keys])
  | default T d => simp [__smtx_map_entries_ordered_after]

theorem canonical_filter (uc : SmtUSortDom) (p : SmtValue → Bool) :
    ∀ (m : SmtMap), __smtx_map_canonical uc m = true →
      __smtx_map_canonical uc (filterMap p m) = true
  | .cons i e m, h => by
      obtain ⟨hi, he, hm, hord, hne⟩ := canonical_cons_full h
      have hs := sorted_of_canonical uc (.cons i e m) h
      have ih := canonical_filter uc p m hm
      by_cases hp : p i
      · simp only [filterMap, hp, ite_true]
        refine canonical_of_cons hi he ih ?_ ?_
        · exact ordered_after_of_keys (fun k hk => hs.1 k (keys_filter p m k hk))
        · rw [get_default_filter]; exact hne
      · simp only [filterMap, hp, Bool.false_eq_true, ite_false]
        exact ih
  | .default T d, h => by simpa [filterMap] using h

/-- The filter of a canonical bag is a canonical bag of the same type. -/
theorem filter_bag (uc : SmtUSortDom) (p : SmtValue → Bool) {m : SmtMap} {T : SmtType}
    (hc : __smtx_value_canonical uc (SmtValue.Bag m) = true)
    (hty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T) :
    Elem uc (SmtType.Bag T) (SmtValue.Bag (filterMap p m)) := by
  simp only [__smtx_value_canonical, native_and, native_veq, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨hmc, hd, hp⟩ := hc
  refine ⟨?_, ?_⟩
  · simp only [__smtx_typeof_value] at hty ⊢
    rw [typeof_filter p m T SmtType.Int (map_of_bag_type hty)]
    simp [__smtx_map_to_bag_type]
  · simp only [__smtx_value_canonical, native_and, native_veq, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨canonical_filter uc p m hmc, by rw [get_default_filter]; exact hd,
      counts_pos_filter p m hp⟩

/-! ## The filter encoding -/

/-- The reserved names the encodings bind. -/
abbrev nA : native_String := native_string_lit "@"
abbrev nB : native_String := native_string_lit "@Tuple"
abbrev nX : native_String := native_string_lit "@x"

theorem nA_ne_nB : nA ≠ nB := by decide
theorem nA_ne_nX : nA ≠ nX := by decide
theorem nB_ne_nX : nB ≠ nX := by decide

/-- The model the body of the filter encoding is evaluated in: the bag `A` let
bound to `@`, the bag `B` chosen for `@Tuple`, and the element `w` for `@x`. -/
def filterModel (M : SmtModel) (T : SmtType) (A B w : SmtValue) : SmtModel :=
  native_model_push (native_model_push (native_model_push M nA (SmtType.Bag T) A)
    nB (SmtType.Bag T) B) nX T w

theorem eval_eq_numeral_right (v : SmtValue) (n : native_Int) :
    __smtx_model_eval_eq v (SmtValue.Numeral n) =
      SmtValue.Boolean (decide (v = SmtValue.Numeral n)) := by
  cases v <;> simp [__smtx_model_eval_eq, native_veq]

/-- The body of the filter encoding, at the element `w`. -/
theorem eval_filter_body (M : SmtModel) (T : SmtType) (p : SmtTerm) (A B w : SmtValue)
    (b : Bool)
    (hpx : __smtx_model_eval (filterModel M T A B w)
      (__eo_to_smt_apply p (SmtTerm.Var nX T)) = SmtValue.Boolean b)
    (hA : ∃ n, __smtx_bag_count w A = SmtValue.Numeral n) :
    __smtx_model_eval (filterModel M T A B w)
      (SmtTerm.eq (SmtTerm.bag_count (SmtTerm.Var nX T) (SmtTerm.Var nB (SmtType.Bag T)))
        (SmtTerm.ite (__eo_to_smt_apply p (SmtTerm.Var nX T))
          (SmtTerm.bag_count (SmtTerm.Var nX T) (SmtTerm.Var nA (SmtType.Bag T)))
          (SmtTerm.Numeral 0))) =
      SmtValue.Boolean (decide (__smtx_bag_count w B =
        if b then __smtx_bag_count w A else SmtValue.Numeral 0)) := by
  have hx : native_model_var_lookup (filterModel M T A B w) nX T = w := by
    simp only [filterModel]; exact lookup_push_same _ _ _ _
  have hb : native_model_var_lookup (filterModel M T A B w) nB (SmtType.Bag T) = B := by
    simp only [filterModel]
    rw [lookup_push_other _ _ _ _ _ _ (Or.inl nB_ne_nX), lookup_push_same]
  have ha : native_model_var_lookup (filterModel M T A B w) nA (SmtType.Bag T) = A := by
    simp only [filterModel]
    rw [lookup_push_other _ _ _ _ _ _ (Or.inl nA_ne_nX),
      lookup_push_other _ _ _ _ _ _ (Or.inl nA_ne_nB), lookup_push_same]
  obtain ⟨n, hn⟩ := hA
  have e1 : __smtx_model_eval (filterModel M T A B w)
      (SmtTerm.bag_count (SmtTerm.Var nX T) (SmtTerm.Var nB (SmtType.Bag T))) =
        __smtx_bag_count w B := by
    show __smtx_model_eval_bag_count _ _ = _
    rw [eval_var, eval_var, hx, hb]; rfl
  have e2 : __smtx_model_eval (filterModel M T A B w)
      (SmtTerm.bag_count (SmtTerm.Var nX T) (SmtTerm.Var nA (SmtType.Bag T))) =
        SmtValue.Numeral n := by
    show __smtx_model_eval_bag_count _ _ = _
    rw [eval_var, eval_var, hx, ha]; exact hn
  show __smtx_model_eval_eq _ (__smtx_model_eval_ite _ _ _) = _
  rw [e1, hpx, e2]
  cases b
  · simp only [__smtx_model_eval_ite, Bool.false_eq_true, ite_false]
    exact eval_eq_numeral_right _ 0
  · simp only [__smtx_model_eval_ite, ite_true, hn]
    exact eval_eq_numeral_right _ n

/-- The body of the choice in the filter encoding. -/
abbrev filterBody (T : SmtType) (p : SmtTerm) : SmtTerm :=
  SmtTerm.forall nX T
    (SmtTerm.eq (SmtTerm.bag_count (SmtTerm.Var nX T) (SmtTerm.Var nB (SmtType.Bag T)))
      (SmtTerm.ite (__eo_to_smt_apply p (SmtTerm.Var nX T))
        (SmtTerm.bag_count (SmtTerm.Var nX T) (SmtTerm.Var nA (SmtType.Bag T)))
        (SmtTerm.Numeral 0)))

theorem bags_filter_unfold (T : SmtType) (p a : SmtTerm) :
    __eo_to_smt_bags_filter T p a =
      SmtTerm.bind (SmtBindings.cons nA (SmtType.Bag T) a SmtBindings.nil)
        (SmtTerm.choice nB (SmtType.Bag T) (filterBody T p)) := rfl

/-- What the filter encoding evaluates to: a canonical bag of type `(Bag T)` in
which each element `w` has the multiplicity it has in `a` if `P w` holds, and
zero otherwise. `P` is what the predicate applied to `w` evaluates to. -/
theorem eval_bags_filter (M : SmtModel) (T : SmtType) (p a : SmtTerm) {m : SmtMap}
    (P : SmtValue → Bool)
    (ha : __smtx_model_eval M a = SmtValue.Bag m)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hP : ∀ B w, Elem M.usortDom T w →
      __smtx_model_eval (filterModel M T (SmtValue.Bag m) B w)
        (__eo_to_smt_apply p (SmtTerm.Var nX T)) = SmtValue.Boolean (P w)) :
    Elem M.usortDom (SmtType.Bag T) (__smtx_model_eval M (__eo_to_smt_bags_filter T p a)) ∧
      ∀ w, Elem M.usortDom T w →
        __smtx_bag_count w (__smtx_model_eval M (__eo_to_smt_bags_filter T p a)) =
          if P w then __smtx_bag_count w (SmtValue.Bag m) else SmtValue.Numeral 0 := by
  have hbag : IsBag (SmtValue.Bag m) := isBag_of_canonical _ m hac
  have hd : __smtx_map_get_default m = SmtValue.Numeral 0 := by
    obtain ⟨m', hm', hd', _⟩ := hbag
    cases hm'; exact hd'
  let N := native_model_push M nA (SmtType.Bag T) (SmtValue.Bag m)
  have hNdom : N.usortDom = M.usortDom := rfl
  -- the body of the choice holds for B exactly when B has the counts above
  have hspec : ∀ B, __smtx_model_eval (native_model_push N nB (SmtType.Bag T) B)
        (filterBody T p) = SmtValue.Boolean true ↔
      ∀ w, Elem M.usortDom T w →
        __smtx_bag_count w B =
          if P w then __smtx_bag_count w (SmtValue.Bag m) else SmtValue.Numeral 0 := by
    intro B
    rw [filterBody, eval_forall, forall_true_iff]
    apply forall_congr'
    intro w
    apply imp_congr_right
    intro hw
    have hcount := count_numeral hbag w
    rw [show native_model_push (native_model_push N nB (SmtType.Bag T) B) nX T w =
      filterModel M T (SmtValue.Bag m) B w from rfl]
    rw [eval_filter_body M T p (SmtValue.Bag m) B w (P w) (hP B w hw)
      ⟨_, (Classical.choose_spec hcount).1⟩]
    simp
  rw [bags_filter_unfold, eval_bind_single, ha, eval_choice]
  have hex : ∃ B, Elem N.usortDom (SmtType.Bag T) B ∧
      __smtx_model_eval (native_model_push N nB (SmtType.Bag T) B) (filterBody T p) =
        SmtValue.Boolean true := by
    refine ⟨SmtValue.Bag (filterMap P m), filter_bag _ P hac haty, (hspec _).2 ?_⟩
    intro w hw
    simp only [__smtx_bag_count, lookup_filter, hd]
  obtain ⟨hel, htrue⟩ := choice_spec_of_exists N nB (SmtType.Bag T) (filterBody T p) hex
  exact ⟨hel, (hspec _).1 htrue⟩

/-! ## BAGS_FILTER_UP and BAGS_FILTER_DOWN

In both, `a` evaluates to a canonical bag of type `(Bag T)`, `e` to a canonical
element of type `T`, `P` is what the predicate `p` applied to an element
evaluates to, and `Pe` is the conclusion's `(P e)`, which the rule writes with
`e` substituted for the variable of `p`. -/

/-- `(or (and (P e) (= (bag.count e (bag.filter p a)) (bag.count e a)))
         (and (not (P e)) (= (bag.count e (bag.filter p a)) 0)))` -/
theorem bags_filter_up (M : SmtModel) (T : SmtType) (p a e Pe : SmtTerm) {m : SmtMap}
    (P : SmtValue → Bool)
    (ha : __smtx_model_eval M a = SmtValue.Bag m)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hP : ∀ B w, Elem M.usortDom T w →
      __smtx_model_eval (filterModel M T (SmtValue.Bag m) B w)
        (__eo_to_smt_apply p (SmtTerm.Var nX T)) = SmtValue.Boolean (P w))
    (he : Elem M.usortDom T (__smtx_model_eval M e))
    (hPe : __smtx_model_eval M Pe = SmtValue.Boolean (P (__smtx_model_eval M e))) :
    __smtx_model_eval M
      (SmtTerm.or
        (SmtTerm.and Pe
          (SmtTerm.and
            (SmtTerm.eq (SmtTerm.bag_count e (__eo_to_smt_bags_filter T p a))
              (SmtTerm.bag_count e a))
            (SmtTerm.Boolean true)))
        (SmtTerm.or
          (SmtTerm.and (SmtTerm.not Pe)
            (SmtTerm.and
              (SmtTerm.eq (SmtTerm.bag_count e (__eo_to_smt_bags_filter T p a))
                (SmtTerm.Numeral 0))
              (SmtTerm.Boolean true)))
          (SmtTerm.Boolean false))) =
      SmtValue.Boolean true := by
  obtain ⟨_, hcnt⟩ := eval_bags_filter M T p a P ha hac haty hP
  have hc := hcnt _ he
  obtain ⟨n, hn, _⟩ := count_numeral (isBag_of_canonical _ m hac) (__smtx_model_eval M e)
  simp only [__smtx_model_eval, __smtx_model_eval_bag_count, hPe, hc, ha]
  cases hb : P (__smtx_model_eval M e)
  · simp [hb, __smtx_model_eval_and, __smtx_model_eval_or, __smtx_model_eval_not,
      __smtx_model_eval_eq, native_and, native_or, native_not, native_veq]
  · simp [hb, hn, __smtx_model_eval_and, __smtx_model_eval_or, __smtx_model_eval_not,
      __smtx_model_eval_eq, native_and, native_or, native_not, native_veq]

/-- `(>= (bag.count e (bag.filter p a)) 1)` implies
`(and (P e) (= (bag.count e (bag.filter p a)) (bag.count e a)))` -/
theorem bags_filter_down (M : SmtModel) (T : SmtType) (p a e Pe : SmtTerm) {m : SmtMap}
    (P : SmtValue → Bool)
    (ha : __smtx_model_eval M a = SmtValue.Bag m)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hP : ∀ B w, Elem M.usortDom T w →
      __smtx_model_eval (filterModel M T (SmtValue.Bag m) B w)
        (__eo_to_smt_apply p (SmtTerm.Var nX T)) = SmtValue.Boolean (P w))
    (he : Elem M.usortDom T (__smtx_model_eval M e))
    (hPe : __smtx_model_eval M Pe = SmtValue.Boolean (P (__smtx_model_eval M e)))
    (hmem : __smtx_model_eval M
      (SmtTerm.geq (SmtTerm.bag_count e (__eo_to_smt_bags_filter T p a)) (SmtTerm.Numeral 1)) =
        SmtValue.Boolean true) :
    __smtx_model_eval M
      (SmtTerm.and Pe
        (SmtTerm.and
          (SmtTerm.eq (SmtTerm.bag_count e (__eo_to_smt_bags_filter T p a))
            (SmtTerm.bag_count e a))
          (SmtTerm.Boolean true))) =
      SmtValue.Boolean true := by
  obtain ⟨_, hcnt⟩ := eval_bags_filter M T p a P ha hac haty hP
  have hc := hcnt _ he
  obtain ⟨n, hn, _⟩ := count_numeral (isBag_of_canonical _ m hac) (__smtx_model_eval M e)
  simp only [__smtx_model_eval, __smtx_model_eval_bag_count, hc, ha] at hmem
  simp only [__smtx_model_eval, __smtx_model_eval_bag_count, hPe, hc, ha]
  cases hb : P (__smtx_model_eval M e)
  · simp [hb, __smtx_model_eval_geq, __smtx_model_eval_leq, native_zleq] at hmem
  · simp [hb, hn, __smtx_model_eval_and, __smtx_model_eval_eq, native_and, native_veq]

/-! ## The map of a bag.map -/

/-- The total multiplicity, in the bag map `m`, of the elements that `G` maps to `y`. -/
noncomputable def sumWhere (G : SmtValue → SmtValue) (y : SmtValue) : SmtMap → Int
  | .cons k e m => (if G k = y then __smtx_bag_mult e else 0) + sumWhere G y m
  | .default _ _ => 0

/-- Adds `c` to the multiplicity of `y` in the bag map `acc`. -/
noncomputable def addAt (acc : SmtMap) (y : SmtValue) (c : Int) : SmtMap :=
  __smtx_map_update_aux (SmtValue.Numeral 0) acc y
    (SmtValue.Numeral (__smtx_bag_mult (__smtx_map_lookup acc y) + c))

/-- The bag map of `(bag.map f a)`, for the bag map `m` of `a`, where `G` is
what `f` applied to an element evaluates to. -/
noncomputable def mapMap (G : SmtValue → SmtValue) (U : SmtType) : SmtMap → SmtMap
  | .cons k e m => addAt (mapMap G U m) (G k) (__smtx_bag_mult e)
  | .default _ _ => .default U (SmtValue.Numeral 0)

theorem bag_mult_numeral (n : native_Int) : __smtx_bag_mult (SmtValue.Numeral n) = n := rfl

theorem get_default_mapMap (G : SmtValue → SmtValue) (U : SmtType) :
    ∀ m, __smtx_map_get_default (mapMap G U m) = SmtValue.Numeral 0
  | .cons k e m => by rw [mapMap, addAt, get_default_update, get_default_mapMap G U m]
  | .default _ _ => by simp [mapMap, __smtx_map_get_default]

theorem sorted_mapMap (G : SmtValue → SmtValue) (U : SmtType) : ∀ m, Sorted (mapMap G U m)
  | .cons k e m => by
      rw [mapMap, addAt]; exact sorted_update _ _ _ _ (sorted_mapMap G U m)
  | .default _ _ => trivial

theorem lookup_mapMap (G : SmtValue → SmtValue) (U : SmtType) :
    ∀ m y, __smtx_map_lookup (mapMap G U m) y = SmtValue.Numeral (sumWhere G y m)
  | .cons k e m, y => by
      have hs := sorted_mapMap G U m
      have hd := get_default_mapMap G U m
      have hu := lookup_update hs (G k)
        (SmtValue.Numeral (__smtx_bag_mult (__smtx_map_lookup (mapMap G U m) (G k)) +
          __smtx_bag_mult e)) y
      rw [hd] at hu
      rw [mapMap, addAt, hu, lookup_mapMap G U m (G k), lookup_mapMap G U m y]
      simp only [sumWhere, bag_mult_numeral]
      by_cases hk : G k = y
      · subst hk
        rw [ite_t rfl, ite_t rfl]
        exact congrArg SmtValue.Numeral (Int.add_comm _ _)
      · rw [ite_f hk, ite_f hk]
        exact congrArg SmtValue.Numeral (Int.zero_add _).symm
  | .default _ _, y => by simp [mapMap, lookup_default, sumWhere]

theorem sumWhere_nonneg (G : SmtValue → SmtValue) (y : SmtValue) :
    ∀ (m : SmtMap), __smtx_bag_counts_pos m = true → 0 ≤ sumWhere G y m
  | .cons k e m, h => by
      cases e with
      | Numeral n =>
          simp only [__smtx_bag_counts_pos, native_and, native_zlt, Bool.and_eq_true,
            decide_eq_true_eq] at h
          obtain ⟨hn, hrest⟩ := h
          have ih := sumWhere_nonneg G y m hrest
          simp only [sumWhere, __smtx_bag_mult]
          split
          · exact Int.add_nonneg (Int.le_of_lt hn) ih
          · simpa using ih
      | _ => simp [__smtx_bag_counts_pos] at h
  | .default _ _, _ => by simp [sumWhere]

/-- What adding a positive multiplicity at a canonical key keeps. -/
def BagMapInv (uc : SmtUSortDom) (U : SmtType) (acc : SmtMap) : Prop :=
  __smtx_map_canonical uc acc = true ∧ __smtx_map_get_default acc = SmtValue.Numeral 0 ∧
    __smtx_bag_counts_pos acc = true ∧ __smtx_typeof_map_value acc = SmtType.Map U SmtType.Int

theorem numeral_canonical (uc : SmtUSortDom) (n : native_Int) :
    __smtx_value_canonical uc (SmtValue.Numeral n) = true := by
  simp [__smtx_value_canonical]

theorem update_inv (uc : SmtUSortDom) (U : SmtType) (y : SmtValue) (n : Int)
    (hy : __smtx_value_canonical uc y = true) (hyt : __smtx_typeof_value y = U) (hn : 0 < n) :
    ∀ acc, BagMapInv uc U acc →
      BagMapInv uc U (__smtx_map_update_aux (SmtValue.Numeral 0) acc y (SmtValue.Numeral n))
  | .cons j e1 m, ⟨hc, hd, hp, ht⟩ => by
      obtain ⟨hjc, he1c, hmc, hord, hne⟩ := canonical_cons_full hc
      have hs : Sorted (.cons j e1 m) := sorted_of_canonical uc _ hc
      rw [get_default_cons] at hd
      have hne0 : SmtValue.Numeral 0 ≠ SmtValue.Numeral n := by
        intro h; cases h; omega
      have hmt : __smtx_typeof_map_value m = SmtType.Map U SmtType.Int := (typeof_cons ht).2
      have hjt : __smtx_typeof_value j = U := (typeof_cons ht).1
      have hp' : __smtx_bag_counts_pos m = true := by
        cases e1 with
        | Numeral k =>
            simp only [__smtx_bag_counts_pos, native_and, Bool.and_eq_true] at hp; exact hp.2
        | _ => simp [__smtx_bag_counts_pos] at hp
      have hconsTy : ∀ (rest : SmtMap), __smtx_typeof_map_value rest =
          SmtType.Map U SmtType.Int →
          __smtx_typeof_map_value (.cons y (SmtValue.Numeral n) rest) =
            SmtType.Map U SmtType.Int := by
        intro rest hr
        simp [__smtx_typeof_map_value, native_ite, native_Teq, hr, hyt, __smtx_typeof_value]
      have hpos : __smtx_bag_counts_pos (.cons y (SmtValue.Numeral n) m) = true ↔
          __smtx_bag_counts_pos m = true := by
        simp [__smtx_bag_counts_pos, native_and, native_zlt, hn]
      rw [update_cons]
      by_cases hjy : j = y
      · rw [ite_t hjy, ite_f hne0]
        subst hjy
        refine ⟨canonical_of_cons hy (numeral_canonical uc n) hmc hord ?_, ?_, ?_,
          hconsTy m hmt⟩
        · rw [hd]; exact fun h => hne0 h.symm
        · rw [get_default_cons]; exact hd
        · exact hpos.2 hp'
      · rw [ite_f hjy]
        by_cases hv : native_vcmp j y = true
        · rw [ite_t hv, ite_f hne0]
          refine ⟨canonical_of_cons hy (numeral_canonical uc n) hc ?_ ?_, ?_, ?_, ?_⟩
          · simpa [__smtx_map_entries_ordered_after] using hv
          · rw [get_default_cons, hd]; exact fun h => hne0 h.symm
          · rw [get_default_cons, get_default_cons]; exact hd
          · simp only [__smtx_bag_counts_pos, native_and, native_zlt, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨hn, hp⟩
          · exact hconsTy _ ht
        · rw [ite_f hv]
          have ih := update_inv uc U y n hy hyt hn m ⟨hmc, hd, hp', hmt⟩
          obtain ⟨ihc, ihd, ihp, iht⟩ := ih
          have hje : SmtType.Map (__smtx_typeof_value j) (__smtx_typeof_value e1) =
              SmtType.Map U SmtType.Int := by
            simp only [__smtx_typeof_map_value, native_ite, native_Teq, hmt] at ht
            by_cases h : SmtType.Map (__smtx_typeof_value j) (__smtx_typeof_value e1) =
                SmtType.Map U SmtType.Int
            · exact h
            · simp [h] at ht
          refine ⟨canonical_of_cons hjc he1c ihc ?_ ?_, ?_, ?_, ?_⟩
          · apply ordered_after_of_keys
            intro k hk
            rcases keys_update _ m y _ k hk with hk | hk
            · subst hk
              cases hvf : native_vcmp j k
              · exact vcmp_flip hjy hvf
              · exact absurd hvf hv
            · exact hs.1 k hk
          · rw [get_default_update]; exact hne
          · rw [get_default_cons, get_default_update]; exact hd
          · cases e1 with
            | Numeral k =>
                simp only [__smtx_bag_counts_pos, native_and, Bool.and_eq_true] at hp ⊢
                exact ⟨hp.1, ihp⟩
            | _ => simp [__smtx_bag_counts_pos] at hp
          · simp [__smtx_typeof_map_value, native_ite, native_Teq, iht, hje]
  | .default T d, ⟨hc, hd, hp, ht⟩ => by
      have hne0 : SmtValue.Numeral 0 ≠ SmtValue.Numeral n := by
        intro h; cases h; omega
      simp only [__smtx_map_get_default] at hd
      subst hd
      rw [update_default, ite_f hne0]
      refine ⟨canonical_of_cons hy (numeral_canonical uc n) hc ?_ ?_, ?_, ?_, ?_⟩
      · simp [__smtx_map_entries_ordered_after]
      · simp only [__smtx_map_get_default]; exact fun h => hne0 h.symm
      · simp [__smtx_map_get_default]
      · simp [__smtx_bag_counts_pos, native_and, native_zlt, hn]
      · simp only [__smtx_typeof_map_value, __smtx_typeof_value] at ht ⊢
        simp [native_ite, native_Teq, ht, hyt]

theorem default_canonical (uc : SmtUSortDom) (U : SmtType) :
    __smtx_map_canonical uc (.default U (SmtValue.Numeral 0)) = true := by
  simp only [__smtx_map_canonical, __smtx_map_default_canonical, native_and, native_ite,
    native_veq, numeral_canonical, Bool.and_true]
  split
  · simp [__smtx_typeof_value, __smtx_type_default]
  · rfl

theorem mapMap_inv (uc : SmtUSortDom) (G : SmtValue → SmtValue) (U : SmtType) :
    ∀ (m : SmtMap), __smtx_bag_counts_pos m = true →
      (∀ k ∈ keys m, __smtx_value_canonical uc (G k) = true ∧ __smtx_typeof_value (G k) = U) →
      BagMapInv uc U (mapMap G U m)
  | .cons k e m, hp, hG => by
      cases e with
      | Numeral c =>
          simp only [__smtx_bag_counts_pos, native_and, native_zlt, Bool.and_eq_true,
            decide_eq_true_eq] at hp
          obtain ⟨hc, hp'⟩ := hp
          have ih := mapMap_inv uc G U m hp' (fun k' hk' => hG k' (by simp [keys, hk']))
          have hk := hG k (by simp [keys])
          rw [mapMap, addAt, lookup_mapMap, bag_mult_numeral, bag_mult_numeral]
          refine update_inv uc U (G k) _ hk.1 hk.2 ?_ _ ih
          exact Int.add_pos_of_nonneg_of_pos (sumWhere_nonneg G (G k) m hp') hc
      | _ => simp [__smtx_bag_counts_pos] at hp
  | .default T d, _, _ => by
      refine ⟨default_canonical uc U, by simp [mapMap, __smtx_map_get_default], ?_, ?_⟩
      · simp [mapMap, __smtx_bag_counts_pos]
      · simp [mapMap, __smtx_typeof_map_value, __smtx_typeof_value]

theorem map_card_filter (G : SmtValue → SmtValue) (y : SmtValue) :
    ∀ (m : SmtMap), __smtx_map_card (filterMap (fun w => decide (G w = y)) m) = sumWhere G y m
  | .cons k e m => by
      have ih := map_card_filter G y m
      by_cases hk : G k = y
      · simp [filterMap, hk, __smtx_map_card, sumWhere, ih, native_zplus]
      · simp [filterMap, hk, sumWhere, ih]
  | .default T d => by simp [filterMap, __smtx_map_card, sumWhere]

theorem sumWhere_ge (G : SmtValue → SmtValue) (x : SmtValue) :
    ∀ (m : SmtMap), __smtx_bag_counts_pos m = true →
      __smtx_map_get_default m = SmtValue.Numeral 0 →
      __smtx_bag_mult (__smtx_map_lookup m x) ≤ sumWhere G (G x) m
  | .cons k e m, hp, hd => by
      rw [get_default_cons] at hd
      cases e with
      | Numeral c =>
          simp only [__smtx_bag_counts_pos, native_and, native_zlt, Bool.and_eq_true,
            decide_eq_true_eq] at hp
          obtain ⟨hc, hp'⟩ := hp
          have ih := sumWhere_ge G x m hp' hd
          have hnn := sumWhere_nonneg G (G x) m hp'
          rw [lookup_cons]
          simp only [sumWhere, bag_mult_numeral]
          by_cases hkx : k = x
          · subst hkx
            rw [ite_t rfl, ite_t rfl, bag_mult_numeral]
            exact Int.le_add_of_nonneg_right hnn
          · rw [ite_f hkx]
            split
            · exact Int.le_trans ih (Int.le_add_of_nonneg_left (Int.le_of_lt hc))
            · simpa using ih
      | _ => simp [__smtx_bag_counts_pos] at hp
  | .default T d, _, hd => by
      simp only [__smtx_map_get_default] at hd
      subst hd
      simp [lookup_default, sumWhere, __smtx_bag_mult]

theorem bag_ne (T : SmtType) : T ≠ SmtType.Bag T := by
  intro h
  have := congrArg sizeOf h
  simp at this

theorem eval_eq_right (v w : SmtValue) (hw : ∀ r, w ≠ SmtValue.RegLan r) :
    __smtx_model_eval_eq v w = SmtValue.Boolean (decide (v = w)) := by
  cases v <;> cases w <;> simp_all [__smtx_model_eval_eq, native_veq]

theorem bag_of_count_numeral {w v : SmtValue} {n : native_Int}
    (h : __smtx_bag_count w v = SmtValue.Numeral n) : ∃ mc, v = SmtValue.Bag mc := by
  cases v <;> simp [__smtx_bag_count] at h
  exact ⟨_, rfl⟩

/-- The facts of a canonical bag value of type `(Bag T)` that the proofs use. -/
theorem bag_facts {uc : SmtUSortDom} {mc : SmtMap} {T : SmtType}
    (h : Elem uc (SmtType.Bag T) (SmtValue.Bag mc)) :
    __smtx_map_canonical uc mc = true ∧ __smtx_map_get_default mc = SmtValue.Numeral 0 ∧
      __smtx_bag_counts_pos mc = true ∧
      __smtx_typeof_map_value mc = SmtType.Map T SmtType.Int := by
  obtain ⟨hty, hc⟩ := h
  simp only [__smtx_value_canonical, native_and, native_veq, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  simp only [__smtx_typeof_value] at hty
  exact ⟨hc.1, hc.2.1, hc.2.2, map_of_bag_type hty⟩

theorem elem_of_inv {uc : SmtUSortDom} {U : SmtType} {mc : SmtMap} (h : BagMapInv uc U mc) :
    Elem uc (SmtType.Bag U) (SmtValue.Bag mc) := by
  obtain ⟨hc, hd, hp, ht⟩ := h
  refine ⟨?_, ?_⟩
  · simp [__smtx_typeof_value, ht, __smtx_map_to_bag_type]
  · simp [__smtx_value_canonical, native_and, native_veq, hc, hd, hp]

/-- The keys of a canonical bag of type `(Bag T)` are canonical elements of type `T`. -/
theorem keys_elem (uc : SmtUSortDom) (T : SmtType) :
    ∀ (mc : SmtMap), __smtx_map_canonical uc mc = true →
      __smtx_typeof_map_value mc = SmtType.Map T SmtType.Int →
      ∀ k ∈ keys mc, Elem uc T k
  | .cons i e mc, hc, ht, k, hk => by
      obtain ⟨hic, _, hmc, _, _⟩ := canonical_cons_full hc
      obtain ⟨hit, hmt⟩ := typeof_cons ht
      simp only [keys, List.mem_cons] at hk
      rcases hk with hk | hk
      · subst hk; exact ⟨hit, hic⟩
      · exact keys_elem uc T mc hmc hmt k hk
  | .default _ _, _, _, k, hk => by simp [keys] at hk

/-! ## The map encoding -/

/-- The body of the choice of the filter inside the map encoding. -/
abbrev innerBody (s : native_String) (T U : SmtType) (F : SmtTerm) : SmtTerm :=
  SmtTerm.forall s T
    (SmtTerm.eq (SmtTerm.bag_count (SmtTerm.Var s T) (SmtTerm.Var nB (SmtType.Bag T)))
      (SmtTerm.ite (SmtTerm.eq F (SmtTerm.Var nX U))
        (SmtTerm.bag_count (SmtTerm.Var s T) (SmtTerm.Var nA (SmtType.Bag T)))
        (SmtTerm.Numeral 0)))

/-- The body of the choice of the map encoding. -/
abbrev outerBody (s : native_String) (T U : SmtType) (F : SmtTerm) : SmtTerm :=
  SmtTerm.forall nX U
    (SmtTerm.eq (SmtTerm.bag_count (SmtTerm.Var nX U) (SmtTerm.Var nB (SmtType.Bag U)))
      (SmtTerm.bag_card (SmtTerm.choice nB (SmtType.Bag T) (innerBody s T U F))))

theorem bags_map_unfold (T : SmtType) (s : native_String) (F a : SmtTerm) :
    __eo_to_smt_bags_map T (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) a =
      SmtTerm.bind (SmtBindings.cons nA (SmtType.Bag T) a SmtBindings.nil)
        (SmtTerm.choice nB (SmtType.Bag (__smtx_typeof F))
          (outerBody s T (__smtx_typeof F) F)) := by
  simp [__eo_to_smt_bags_map, native_ite, native_Teq]

/-- The model the body `F` of the lambda is evaluated in, in the map encoding:
`a` bound to `@`, the bag chosen for `@Tuple`, the element `y` of the map, the
bag chosen for the filter inside it, and the element `w` for the variable `s`
of the lambda. -/
def mapModel (M : SmtModel) (T U : SmtType) (s : native_String) (A B y C w : SmtValue) :
    SmtModel :=
  native_model_push (native_model_push (native_model_push (native_model_push
    (native_model_push M nA (SmtType.Bag T) A) nB (SmtType.Bag U) B) nX U y)
    nB (SmtType.Bag T) C) s T w

/-- The filter inside the map encoding, for the element `y` of the map. -/
theorem eval_inner_choice (M : SmtModel) (T U : SmtType) (s : native_String) (F : SmtTerm)
    {m : SmtMap} (G : SmtValue → SmtValue) (B y : SmtValue)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hy : Elem M.usortDom U y) (hU : U ≠ SmtType.RegLan) (hs : s ≠ nX ∨ T ≠ U)
    (hG : ∀ C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T U s (SmtValue.Bag m) B y C w) F = G w) :
    let N := native_model_push (native_model_push
      (native_model_push M nA (SmtType.Bag T) (SmtValue.Bag m)) nB (SmtType.Bag U) B) nX U y
    Elem M.usortDom (SmtType.Bag T) (native_eval_choice N nB (SmtType.Bag T) (innerBody s T U F)) ∧
      ∀ w, Elem M.usortDom T w →
        __smtx_bag_count w (native_eval_choice N nB (SmtType.Bag T) (innerBody s T U F)) =
          if G w = y then __smtx_bag_count w (SmtValue.Bag m) else SmtValue.Numeral 0 := by
  intro N
  have hbag : IsBag (SmtValue.Bag m) := isBag_of_canonical _ m hac
  have hd : __smtx_map_get_default m = SmtValue.Numeral 0 := by
    obtain ⟨m', hm', hd', _⟩ := hbag
    cases hm'; exact hd'
  have hyr : ∀ r, y ≠ SmtValue.RegLan r := by
    intro r h; subst h; exact hU (by simpa [Elem, __smtx_typeof_value] using hy.1.symm)
  have hTB : T ≠ SmtType.Bag T := bag_ne T
  have hspec : ∀ C, __smtx_model_eval (native_model_push N nB (SmtType.Bag T) C)
        (innerBody s T U F) = SmtValue.Boolean true ↔
      ∀ w, Elem M.usortDom T w →
        __smtx_bag_count w C =
          if G w = y then __smtx_bag_count w (SmtValue.Bag m) else SmtValue.Numeral 0 := by
    intro C
    rw [innerBody, eval_forall, forall_true_iff]
    apply forall_congr'
    intro w
    apply imp_congr_right
    intro hw
    rw [show native_model_push (native_model_push N nB (SmtType.Bag T) C) s T w =
      mapModel M T U s (SmtValue.Bag m) B y C w from rfl]
    have lw : native_model_var_lookup (mapModel M T U s (SmtValue.Bag m) B y C w) s T = w := by
      simp only [mapModel]; exact lookup_push_same _ _ _ _
    have lC : native_model_var_lookup (mapModel M T U s (SmtValue.Bag m) B y C w)
        nB (SmtType.Bag T) = C := by
      simp only [mapModel]
      rw [lookup_push_other _ _ _ _ _ _ (Or.inr (fun h => hTB h.symm)), lookup_push_same]
    have ly : native_model_var_lookup (mapModel M T U s (SmtValue.Bag m) B y C w) nX U = y := by
      simp only [mapModel]
      rw [lookup_push_other _ _ _ _ _ _ (by
            rcases hs with h | h
            · exact Or.inl (fun h' => h h'.symm)
            · exact Or.inr (fun h' => h h'.symm)),
        lookup_push_other _ _ _ _ _ _ (Or.inl nB_ne_nX.symm), lookup_push_same]
    have lA : native_model_var_lookup (mapModel M T U s (SmtValue.Bag m) B y C w)
        nA (SmtType.Bag T) = SmtValue.Bag m := by
      simp only [mapModel]
      rw [lookup_push_other _ _ _ _ _ _ (Or.inr (fun h => hTB h.symm)),
        lookup_push_other _ _ _ _ _ _ (Or.inl nA_ne_nB),
        lookup_push_other _ _ _ _ _ _ (Or.inl nA_ne_nX),
        lookup_push_other _ _ _ _ _ _ (Or.inl nA_ne_nB), lookup_push_same]
    obtain ⟨n, hn, _⟩ := count_numeral hbag w
    show __smtx_model_eval_eq (__smtx_model_eval_bag_count _ _)
      (__smtx_model_eval_ite (__smtx_model_eval_eq _ _) (__smtx_model_eval_bag_count _ _) _) =
        _ ↔ _
    rw [eval_var, eval_var, eval_var, eval_var, lw, lC, ly, lA, hG C w hw,
      eval_eq_right _ _ hyr]
    simp only [__smtx_model_eval_bag_count]
    by_cases hg : G w = y
    · simp only [hg, decide_true, __smtx_model_eval_ite, ite_true, hn]
      rw [eval_eq_numeral_right]; simp
    · simp only [hg, decide_false, __smtx_model_eval_ite, ite_false]
      rw [show __smtx_model_eval (mapModel M T U s (SmtValue.Bag m) B y C w)
          (SmtTerm.Numeral 0) = SmtValue.Numeral 0 from rfl, eval_eq_numeral_right]
      simp
  have hex : ∃ C, Elem N.usortDom (SmtType.Bag T) C ∧
      __smtx_model_eval (native_model_push N nB (SmtType.Bag T) C) (innerBody s T U F) =
        SmtValue.Boolean true := by
    refine ⟨SmtValue.Bag (filterMap (fun w => decide (G w = y)) m),
      filter_bag _ _ hac haty, (hspec _).2 ?_⟩
    intro w hw
    simp only [__smtx_bag_count, lookup_filter, hd, decide_eq_true_eq]
  obtain ⟨hel, htrue⟩ := choice_spec_of_exists N nB (SmtType.Bag T) (innerBody s T U F) hex
  exact ⟨hel, (hspec _).1 htrue⟩

/-- What the map encoding evaluates to: a canonical bag of type `(Bag U)`, `U`
the type of the body `F`, in which each element `y` has the total multiplicity
of the elements of `a` that `G` maps to `y`. `G` is what `F` evaluates to with
the variable `s` of the lambda bound to an element. -/
theorem eval_bags_map (M : SmtModel) (T : SmtType) (s : native_String) (F a : SmtTerm)
    {m : SmtMap} (G : SmtValue → SmtValue)
    (ha : __smtx_model_eval M a = SmtValue.Bag m)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hU : __smtx_typeof F ≠ SmtType.RegLan) (hs : s ≠ nX ∨ T ≠ __smtx_typeof F)
    (hG : ∀ B y C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T (__smtx_typeof F) s (SmtValue.Bag m) B y C w) F = G w)
    (hGelem : ∀ w, Elem M.usortDom T w → Elem M.usortDom (__smtx_typeof F) (G w))
    (hT : ∃ x, Elem M.usortDom T x) :
    Elem M.usortDom (SmtType.Bag (__smtx_typeof F)) (__smtx_model_eval M
        (__eo_to_smt_bags_map T (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) a)) ∧
      ∀ y, Elem M.usortDom (__smtx_typeof F) y →
        __smtx_bag_count y (__smtx_model_eval M
          (__eo_to_smt_bags_map T (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) a)) =
          SmtValue.Numeral (sumWhere G y m) := by
  have hbag : IsBag (SmtValue.Bag m) := isBag_of_canonical _ m hac
  obtain ⟨hmc, hd, hp, hmt⟩ := bag_facts ⟨haty, hac⟩
  obtain ⟨x, hx⟩ := hT
  let U := __smtx_typeof F
  let N := native_model_push M nA (SmtType.Bag T) (SmtValue.Bag m)
  -- the card of the filter inside the map, at y
  have hcard : ∀ B y, Elem M.usortDom U y →
      __smtx_bag_card (native_eval_choice (native_model_push (native_model_push N nB
        (SmtType.Bag U) B) nX U y) nB (SmtType.Bag T) (innerBody s T U F)) =
        SmtValue.Numeral (sumWhere G y m) := by
    intro B y hy
    obtain ⟨hel, hcnt⟩ := eval_inner_choice M T U s F G B y hac haty hy hU hs
      (fun C w hw => hG B y C w hw)
    obtain ⟨n, hn, _⟩ := count_numeral hbag x
    have hcx := hcnt x hx
    have hnum : ∃ k, __smtx_bag_count x (native_eval_choice (native_model_push
        (native_model_push N nB (SmtType.Bag U) B) nX U y) nB (SmtType.Bag T)
        (innerBody s T U F)) = SmtValue.Numeral k := by
      rw [hcx]; split
      · exact ⟨n, hn⟩
      · exact ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := hnum
    obtain ⟨mc, hmcEq⟩ := bag_of_count_numeral hk
    rw [hmcEq] at hel hcnt ⊢
    obtain ⟨hcc, hcd, _, hct⟩ := bag_facts hel
    have hEq : mc = filterMap (fun w => decide (G w = y)) m := by
      refine map_ext M.usortDom mc _ T SmtType.Int hcc (canonical_filter _ _ m hmc) hct
        (typeof_filter _ m T SmtType.Int hmt) (by rw [hcd, get_default_filter, hd]) ?_
      intro i hit hic
      have := hcnt i ⟨hit, hic⟩
      simp only [__smtx_bag_count] at this
      rw [this, lookup_filter, hd]
      simp
    subst hEq
    simp [__smtx_bag_card, map_card_filter]
  have hspec : ∀ B, __smtx_model_eval (native_model_push N nB (SmtType.Bag U) B)
        (outerBody s T U F) = SmtValue.Boolean true ↔
      ∀ y, Elem M.usortDom U y → __smtx_bag_count y B = SmtValue.Numeral (sumWhere G y m) := by
    intro B
    rw [outerBody, eval_forall, forall_true_iff]
    apply forall_congr'
    intro y
    apply imp_congr_right
    intro hy
    have ly : native_model_var_lookup (native_model_push (native_model_push N nB
        (SmtType.Bag U) B) nX U y) nX U = y := lookup_push_same _ _ _ _
    have lB : native_model_var_lookup (native_model_push (native_model_push N nB
        (SmtType.Bag U) B) nX U y) nB (SmtType.Bag U) = B := by
      rw [lookup_push_other _ _ _ _ _ _ (Or.inl nB_ne_nX), lookup_push_same]
    show __smtx_model_eval_eq (__smtx_model_eval_bag_count _ _)
      (__smtx_model_eval_bag_card (native_eval_choice (native_model_push (native_model_push N
        nB (SmtType.Bag U) B) nX U y) nB (SmtType.Bag T) (innerBody s T U F))) = _ ↔ _
    rw [eval_var, eval_var, ly, lB]
    simp only [__smtx_model_eval_bag_count, __smtx_model_eval_bag_card]
    rw [hcard B y hy, eval_eq_numeral_right]
    simp
  rw [bags_map_unfold, eval_bind_single, ha, eval_choice]
  have hex : ∃ B, Elem N.usortDom (SmtType.Bag U) B ∧
      __smtx_model_eval (native_model_push N nB (SmtType.Bag U) B) (outerBody s T U F) =
        SmtValue.Boolean true := by
    refine ⟨SmtValue.Bag (mapMap G U m), elem_of_inv (mapMap_inv _ G U m hp ?_), (hspec _).2 ?_⟩
    · intro k hk
      have := hGelem k (keys_elem _ T m hmc hmt k hk)
      exact ⟨this.2, this.1⟩
    · intro y hy
      simp only [__smtx_bag_count, lookup_mapMap]
  obtain ⟨hel, htrue⟩ := choice_spec_of_exists N nB (SmtType.Bag U) (outerBody s T U F) hex
  exact ⟨hel, (hspec _).1 htrue⟩

/-! ## BAGS_MAP_UP -/

/-- `(<= (bag.count x a) (bag.count (f x) (bag.map f a)))`, for the lambda `f`
of variable `s` and body `F`. `fx` is the conclusion's `(f x)`, which the rule
writes with `x` substituted for `s`, and which evaluates to what `F` does with
`s` bound to `x`. -/
theorem bags_map_up (M : SmtModel) (T : SmtType) (s : native_String) (F a x fx : SmtTerm)
    {m : SmtMap} (G : SmtValue → SmtValue)
    (ha : __smtx_model_eval M a = SmtValue.Bag m)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hU : __smtx_typeof F ≠ SmtType.RegLan) (hs : s ≠ nX ∨ T ≠ __smtx_typeof F)
    (hG : ∀ B y C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T (__smtx_typeof F) s (SmtValue.Bag m) B y C w) F = G w)
    (hGelem : ∀ w, Elem M.usortDom T w → Elem M.usortDom (__smtx_typeof F) (G w))
    (hx : Elem M.usortDom T (__smtx_model_eval M x))
    (hfx : __smtx_model_eval M fx = G (__smtx_model_eval M x)) :
    __smtx_model_eval M
      (SmtTerm.leq (SmtTerm.bag_count x a)
        (SmtTerm.bag_count fx
          (__eo_to_smt_bags_map T (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) a))) =
      SmtValue.Boolean true := by
  obtain ⟨_, hcnt⟩ := eval_bags_map M T s F a G ha hac haty hU hs hG hGelem ⟨_, hx⟩
  have hc := hcnt _ (hGelem _ hx)
  obtain ⟨hmc, hd, hp, hmt⟩ := bag_facts ⟨haty, hac⟩
  obtain ⟨n, hn, _⟩ := count_numeral (isBag_of_canonical _ m hac) (__smtx_model_eval M x)
  have hge := sumWhere_ge G (__smtx_model_eval M x) m hp hd
  simp only [__smtx_bag_count] at hn
  rw [hn, bag_mult_numeral] at hge
  show __smtx_model_eval_leq (__smtx_model_eval_bag_count _ _)
    (__smtx_model_eval_bag_count _ _) = _
  rw [ha, hfx]
  simp only [__smtx_model_eval_bag_count]
  rw [hc]
  simp only [__smtx_bag_count, hn, __smtx_model_eval_leq, native_zleq]
  simp [hge]

/-! ## BAGS_MAP_UP_INJECTIVE and BAGS_MAP_DOWN_INJECTIVE

Both have the injectivity of the function as a premise, which cvc5 proves
with a subsolver:

```smt2
(forall ((x T) (y T)) (=> (= (f x) (f y)) (= x y)))
```

Its translation is `injPremise`, where `Fx` and `Fy` are `(f x)` and `(f y)`,
written by substitution. -/

theorem eval_exists (M : SmtModel) (s : native_String) (T : SmtType) (b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.exists s T b) = native_eval_exists M s T b := rfl

/-- An exists is true exactly when its body holds for some canonical value. -/
theorem exists_true_iff (M : SmtModel) (s : native_String) (T : SmtType) (b : SmtTerm) :
    native_eval_exists M s T b = SmtValue.Boolean true ↔
      ∃ v, Elem M.usortDom T v ∧
        __smtx_model_eval (native_model_push M s T v) b = SmtValue.Boolean true := by
  classical
  by_cases hEx : ∃ v : SmtValue, __smtx_typeof_value v = T ∧
      __smtx_value_canonical M.usortDom v = true ∧
      __smtx_model_eval (native_model_push M s T v) b = SmtValue.Boolean true
  · rw [dite_eq_left hEx]
    constructor
    · intro _
      obtain ⟨v, hty, hc, hb⟩ := hEx
      exact ⟨v, ⟨hty, hc⟩, hb⟩
    · intro _; rfl
  · rw [dite_eq_right hEx]
    constructor
    · intro h; cases h
    · intro h
      obtain ⟨v, ⟨hty, hc⟩, hb⟩ := h
      exact absurd ⟨v, hty, hc, hb⟩ hEx

/-- The translation of `(forall ((x T) (y T)) (=> (= Fx Fy) (= x y)))`. -/
abbrev injPremise (xs ys : native_String) (T : SmtType) (Fx Fy : SmtTerm) : SmtTerm :=
  SmtTerm.not (SmtTerm.exists xs T (SmtTerm.exists ys T
    (SmtTerm.not (SmtTerm.imp (SmtTerm.eq Fx Fy)
      (SmtTerm.eq (SmtTerm.Var xs T) (SmtTerm.Var ys T))))))

theorem not_reglan_of_elem {uc : SmtUSortDom} {T : SmtType} {v : SmtValue}
    (h : Elem uc T v) (hT : T ≠ SmtType.RegLan) : ∀ r, v ≠ SmtValue.RegLan r := by
  intro r hv
  subst hv
  exact hT (by simpa [Elem, __smtx_typeof_value] using h.1.symm)

/-- The premise makes `G`, what the function evaluates to, injective. -/
theorem injective_of_premise (M : SmtModel) (xs ys : native_String) (T U : SmtType)
    (Fx Fy : SmtTerm) (G : SmtValue → SmtValue)
    (hinj : __smtx_model_eval M (injPremise xs ys T Fx Fy) = SmtValue.Boolean true)
    (hxy : xs ≠ ys) (hT : T ≠ SmtType.RegLan) (hU : U ≠ SmtType.RegLan)
    (hGelem : ∀ w, Elem M.usortDom T w → Elem M.usortDom U (G w))
    (hF : ∀ v1 v2, Elem M.usortDom T v1 → Elem M.usortDom T v2 →
      __smtx_model_eval (native_model_push (native_model_push M xs T v1) ys T v2) Fx = G v1 ∧
      __smtx_model_eval (native_model_push (native_model_push M xs T v1) ys T v2) Fy = G v2) :
    ∀ v1 v2, Elem M.usortDom T v1 → Elem M.usortDom T v2 → G v1 = G v2 → v1 = v2 := by
  intro v1 v2 h1 h2 hg
  by_contra hne
  have hex : native_eval_exists M xs T (SmtTerm.exists ys T
      (SmtTerm.not (SmtTerm.imp (SmtTerm.eq Fx Fy)
        (SmtTerm.eq (SmtTerm.Var xs T) (SmtTerm.Var ys T))))) = SmtValue.Boolean true := by
    rw [exists_true_iff]
    refine ⟨v1, h1, ?_⟩
    rw [eval_exists, exists_true_iff]
    refine ⟨v2, h2, ?_⟩
    obtain ⟨e1, e2⟩ := hF v1 v2 h1 h2
    have l2 : native_model_var_lookup (native_model_push (native_model_push M xs T v1) ys T v2)
        ys T = v2 := lookup_push_same _ _ _ _
    have l1 : native_model_var_lookup (native_model_push (native_model_push M xs T v1) ys T v2)
        xs T = v1 := by
      rw [lookup_push_other _ _ _ _ _ _ (Or.inl hxy), lookup_push_same]
    show __smtx_model_eval_not (__smtx_model_eval_imp (__smtx_model_eval_eq _ _)
      (__smtx_model_eval_eq _ _)) = _
    rw [e1, e2, eval_var, eval_var, l1, l2,
      eval_eq_right _ _ (not_reglan_of_elem (hGelem v2 h2) hU),
      eval_eq_right _ _ (not_reglan_of_elem h2 hT)]
    simp [hg, hne, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not,
      native_or, native_not]
  have := hinj
  simp only [injPremise] at this
  rw [show __smtx_model_eval M (SmtTerm.not _) = __smtx_model_eval_not
      (__smtx_model_eval M (SmtTerm.exists xs T _)) from rfl, eval_exists, hex] at this
  simp [__smtx_model_eval_not, native_not] at this

theorem sumWhere_zero (G : SmtValue → SmtValue) (y : SmtValue) :
    ∀ (m : SmtMap), (∀ k ∈ keys m, G k ≠ y) → sumWhere G y m = 0
  | .cons k e m, h => by
      have ih := sumWhere_zero G y m (fun k' hk' => h k' (by simp [keys, hk']))
      simp [sumWhere, h k (by simp [keys]), ih]
  | .default _ _, _ => by simp [sumWhere]

/-- For an injective `G`, the elements `G` maps to `(G x)` are `x` alone. -/
theorem sumWhere_inj (G : SmtValue → SmtValue) (x : SmtValue) :
    ∀ (m : SmtMap), Sorted m → __smtx_map_get_default m = SmtValue.Numeral 0 →
      (∀ k ∈ keys m, G k = G x → k = x) →
      sumWhere G (G x) m = __smtx_bag_mult (__smtx_map_lookup m x)
  | .cons k e m, ⟨hall, hs⟩, hd, hinj => by
      rw [get_default_cons] at hd
      rw [lookup_cons]
      simp only [sumWhere]
      by_cases hk : G k = G x
      · have hkx : k = x := hinj k (by simp [keys]) hk
        subst hkx
        have hz : sumWhere G (G k) m = 0 := by
          apply sumWhere_zero
          intro k' hk' hg
          have := hinj k' (by simp [keys, hk']) hg
          subst this
          have := hall k' hk'
          rw [vcmp_irrefl] at this
          cases this
        rw [ite_t rfl, ite_t rfl, hz]
        simp
      · have hkx : k ≠ x := fun h => hk (by rw [h])
        rw [ite_f hk, ite_f hkx]
        rw [sumWhere_inj G x m hs hd (fun k' hk' => hinj k' (by simp [keys, hk']))]
        simp
  | .default T d, _, hd, _ => by
      simp only [__smtx_map_get_default] at hd
      subst hd
      simp [sumWhere, lookup_default, __smtx_bag_mult]

/-- `(= (bag.count x a) (bag.count (f x) (bag.map f a)))`, given the
injectivity premise of `f`, for the lambda `f` of variable `s` and body `F`. -/
theorem bags_map_up_injective (M : SmtModel) (T : SmtType) (s : native_String)
    (F a x fx : SmtTerm) {m : SmtMap} (G : SmtValue → SmtValue)
    (xs ys : native_String) (Fx Fy : SmtTerm)
    (ha : __smtx_model_eval M a = SmtValue.Bag m)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hU : __smtx_typeof F ≠ SmtType.RegLan) (hs : s ≠ nX ∨ T ≠ __smtx_typeof F)
    (hG : ∀ B y C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T (__smtx_typeof F) s (SmtValue.Bag m) B y C w) F = G w)
    (hGelem : ∀ w, Elem M.usortDom T w → Elem M.usortDom (__smtx_typeof F) (G w))
    (hx : Elem M.usortDom T (__smtx_model_eval M x))
    (hfx : __smtx_model_eval M fx = G (__smtx_model_eval M x))
    (hT : T ≠ SmtType.RegLan) (hxy : xs ≠ ys)
    (hF : ∀ v1 v2, Elem M.usortDom T v1 → Elem M.usortDom T v2 →
      __smtx_model_eval (native_model_push (native_model_push M xs T v1) ys T v2) Fx = G v1 ∧
      __smtx_model_eval (native_model_push (native_model_push M xs T v1) ys T v2) Fy = G v2)
    (hinj : __smtx_model_eval M (injPremise xs ys T Fx Fy) = SmtValue.Boolean true) :
    __smtx_model_eval M
      (SmtTerm.eq (SmtTerm.bag_count x a)
        (SmtTerm.bag_count fx
          (__eo_to_smt_bags_map T (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) a))) =
      SmtValue.Boolean true := by
  have hG' := injective_of_premise M xs ys T (__smtx_typeof F) Fx Fy G hinj hxy hT hU hGelem hF
  obtain ⟨_, hcnt⟩ := eval_bags_map M T s F a G ha hac haty hU hs hG hGelem ⟨_, hx⟩
  have hc := hcnt _ (hGelem _ hx)
  obtain ⟨hmc, hd, hp, hmt⟩ := bag_facts ⟨haty, hac⟩
  have hsum := sumWhere_inj G (__smtx_model_eval M x) m (sorted_of_canonical _ m hmc) hd
    (fun k hk hk' => hG' k _ (keys_elem _ T m hmc hmt k hk) hx hk')
  obtain ⟨n, hn, _⟩ := count_numeral (isBag_of_canonical _ m hac) (__smtx_model_eval M x)
  simp only [__smtx_bag_count] at hn
  rw [hn, bag_mult_numeral] at hsum
  show __smtx_model_eval_eq (__smtx_model_eval_bag_count _ _)
    (__smtx_model_eval_bag_count _ _) = _
  rw [ha, hfx]
  simp only [__smtx_model_eval_bag_count]
  rw [hc, hsum]
  simp only [__smtx_bag_count, hn]
  exact eval_eq_numeral n n |>.trans (by simp)

/-- If `y` has a preimage under `G`, the skolem `@bags_map_preimage_injective`
evaluates to one. -/
theorem eval_preimage (M : SmtModel) (T U : SmtType) (f y : SmtTerm) (G : SmtValue → SmtValue)
    (hY : ∀ r, __smtx_model_eval M y ≠ SmtValue.RegLan r)
    (hPre : ∀ w, Elem M.usortDom T w →
      __smtx_model_eval (native_model_push (native_model_push M nA U (__smtx_model_eval M y))
        nX T w) (__eo_to_smt_apply f (SmtTerm.Var nX T)) = G w)
    (hex : ∃ w, Elem M.usortDom T w ∧ G w = __smtx_model_eval M y) :
    Elem M.usortDom T (__smtx_model_eval M (__eo_to_smt_bags_preimage T U f y)) ∧
      G (__smtx_model_eval M (__eo_to_smt_bags_preimage T U f y)) = __smtx_model_eval M y := by
  let N := native_model_push M nA U (__smtx_model_eval M y)
  have hbody : ∀ w, Elem M.usortDom T w →
      (__smtx_model_eval (native_model_push N nX T w)
        (SmtTerm.eq (__eo_to_smt_apply f (SmtTerm.Var nX T)) (SmtTerm.Var nA U)) =
          SmtValue.Boolean true ↔ G w = __smtx_model_eval M y) := by
    intro w hw
    have lA : native_model_var_lookup (native_model_push N nX T w) nA U =
        __smtx_model_eval M y := by
      rw [lookup_push_other _ _ _ _ _ _ (Or.inl nA_ne_nX), lookup_push_same]
    show __smtx_model_eval_eq _ _ = _ ↔ _
    rw [hPre w hw, eval_var, lA, eval_eq_right _ _ hY]
    simp
  have hunf : __eo_to_smt_bags_preimage T U f y =
      SmtTerm.bind (SmtBindings.cons nA U y SmtBindings.nil)
        (SmtTerm.choice nX T (SmtTerm.eq (__eo_to_smt_apply f (SmtTerm.Var nX T))
          (SmtTerm.Var nA U))) := rfl
  rw [hunf, eval_bind_single, eval_choice]
  obtain ⟨w, hw, hgw⟩ := hex
  obtain ⟨hel, htrue⟩ := choice_spec_of_exists N nX T _ ⟨w, hw, (hbody w hw).2 hgw⟩
  exact ⟨hel, (hbody _ hel).1 htrue⟩

/-- `(= (bag.count y (bag.map f a)) (ite (= y (f k)) (bag.count k a) 0))`,
given the injectivity premise of `f`, for the lambda `f` of variable `s` and
body `F`, where `k` is `(@bags_map_preimage_injective f a y)` and `fk` is the
conclusion's `(f k)`. -/
theorem bags_map_down_injective (M : SmtModel) (T : SmtType) (s : native_String)
    (F a y fk : SmtTerm) {m : SmtMap} (G : SmtValue → SmtValue)
    (xs ys : native_String) (Fx Fy : SmtTerm)
    (ha : __smtx_model_eval M a = SmtValue.Bag m)
    (hac : __smtx_value_canonical M.usortDom (SmtValue.Bag m) = true)
    (haty : __smtx_typeof_value (SmtValue.Bag m) = SmtType.Bag T)
    (hU : __smtx_typeof F ≠ SmtType.RegLan) (hs : s ≠ nX ∨ T ≠ __smtx_typeof F)
    (hG : ∀ B y C w, Elem M.usortDom T w →
      __smtx_model_eval (mapModel M T (__smtx_typeof F) s (SmtValue.Bag m) B y C w) F = G w)
    (hGelem : ∀ w, Elem M.usortDom T w → Elem M.usortDom (__smtx_typeof F) (G w))
    (hTinh : ∃ x, Elem M.usortDom T x)
    (hT : T ≠ SmtType.RegLan) (hxy : xs ≠ ys)
    (hF : ∀ v1 v2, Elem M.usortDom T v1 → Elem M.usortDom T v2 →
      __smtx_model_eval (native_model_push (native_model_push M xs T v1) ys T v2) Fx = G v1 ∧
      __smtx_model_eval (native_model_push (native_model_push M xs T v1) ys T v2) Fy = G v2)
    (hinj : __smtx_model_eval M (injPremise xs ys T Fx Fy) = SmtValue.Boolean true)
    (hy : Elem M.usortDom (__smtx_typeof F) (__smtx_model_eval M y))
    (hPre : ∀ w, Elem M.usortDom T w →
      __smtx_model_eval (native_model_push (native_model_push M nA (__smtx_typeof F)
        (__smtx_model_eval M y)) nX T w)
        (__eo_to_smt_apply (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F))
          (SmtTerm.Var nX T)) = G w)
    (hfk : __smtx_model_eval M fk = G (__smtx_model_eval M (__eo_to_smt_bags_preimage T
      (__smtx_typeof F) (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) y))) :
    __smtx_model_eval M
      (SmtTerm.eq
        (SmtTerm.bag_count y
          (__eo_to_smt_bags_map T (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) a))
        (SmtTerm.ite (SmtTerm.eq y fk)
          (SmtTerm.bag_count (__eo_to_smt_bags_preimage T (__smtx_typeof F)
            (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) y) a)
          (SmtTerm.Numeral 0))) =
      SmtValue.Boolean true := by
  have hG' := injective_of_premise M xs ys T (__smtx_typeof F) Fx Fy G hinj hxy hT hU hGelem hF
  obtain ⟨_, hcnt⟩ := eval_bags_map M T s F a G ha hac haty hU hs hG hGelem hTinh
  have hc := hcnt _ hy
  obtain ⟨hmc, hd, hp, hmt⟩ := bag_facts ⟨haty, hac⟩
  have hYnr := not_reglan_of_elem hy hU
  show __smtx_model_eval_eq (__smtx_model_eval_bag_count _ _)
    (__smtx_model_eval_ite (__smtx_model_eval_eq _ _) (__smtx_model_eval_bag_count _ _)
      (SmtValue.Numeral 0)) = _
  rw [hfk, ha]
  simp only [__smtx_model_eval_bag_count]
  rw [hc, eval_eq_of_not_reglan hYnr]
  by_cases hex : ∃ w, Elem M.usortDom T w ∧ G w = __smtx_model_eval M y
  · obtain ⟨hKel, hGK⟩ := eval_preimage M T (__smtx_typeof F)
      (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) y G hYnr hPre hex
    have hsum := sumWhere_inj G _ m (sorted_of_canonical _ m hmc) hd
      (fun k hk hk' => hG' k _ (keys_elem _ T m hmc hmt k hk) hKel hk')
    rw [hGK] at hsum
    obtain ⟨nK, hnK, _⟩ := count_numeral (isBag_of_canonical _ m hac)
      (__smtx_model_eval M (__eo_to_smt_bags_preimage T (__smtx_typeof F)
        (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) y))
    simp only [__smtx_bag_count] at hnK
    rw [hnK, bag_mult_numeral] at hsum
    rw [hsum, ← hGK]
    simp only [decide_true, __smtx_model_eval_ite, __smtx_bag_count, hnK]
    exact eval_eq_numeral nK nK |>.trans (by simp)
  · have hz : sumWhere G (__smtx_model_eval M y) m = 0 :=
      sumWhere_zero G _ m (fun k hk hk' => hex ⟨k, keys_elem _ T m hmc hmt k hk, hk'⟩)
    rw [hz]
    by_cases hYK : __smtx_model_eval M y = G (__smtx_model_eval M
      (__eo_to_smt_bags_preimage T (__smtx_typeof F)
        (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) y))
    · have hKnot : __smtx_model_eval M (__eo_to_smt_bags_preimage T (__smtx_typeof F)
          (SmtTerm.bind SmtBindings.nil (SmtTerm.lam s T F)) y) ∉ keys m :=
        fun hK => hex ⟨_, keys_elem _ T m hmc hmt _ hK, hYK.symm⟩
      have hl := lookup_not_mem m _ hKnot
      rw [hd] at hl
      simp only [hYK, decide_true, __smtx_model_eval_ite, __smtx_bag_count, hl]
      exact eval_eq_numeral 0 0 |>.trans (by simp)
    · simp only [hYK, decide_false, __smtx_model_eval_ite]
      exact eval_eq_numeral 0 0 |>.trans (by simp)

end Bags
end Smtm
