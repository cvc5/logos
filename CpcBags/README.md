# CpcBags: the bag rules of cvc5, with their semantics

`CpcBags` is CPC reduced to the bag rules of cvc5, compiled with a semantics of
bags. It is separate from `Cpc`, which it leaves untouched.

## The semantics

A bag is a map from elements to positive multiplicities; every other element
maps to `0`.

```smt2
(bag.union_disjoint (bag "a" 2) (bag "a" 3))   ; value: Bag {"a" ↦ 5}
(bag.count "b" (bag "a" 2))                    ; value: 0
```

It is written in Eunoia, as patches that add to `install/defs/smt.eos` and
`install/defs/Cpc.eos`. They only add lines, so the semantics of every other
symbol is the one `Cpc` has:

| file                               | adds                                                      |
| ---------------------------------- | --------------------------------------------------------- |
| `install/defs/bags/smt.eos.patch`  | sort `Bag`, value `Bag m`, and the `:eval` of each symbol |
| `install/defs/bags/Cpc.eos.patch`  | how each CPC bag symbol, and `tuple.project`, translates to the SMT-LIB symbols |

`tuple.project` is there because the bags signature of cvc5 includes it (the
type of `table.project` uses it), and every symbol of the signature needs a
meaning. It is the tuple of the selected components:

```smt2
(tuple.project (@list 2 0) t)   ; is (tuple (tuple.select 2 t) (tuple.select 0 t))
(tuple.project @list.nil t)     ; is (@purify tuple.unit), for t well typed
```

`bag.member` and `bag.subbag` are eliminated, the way the bags rewriter
eliminates them:

```smt2
(bag.member x a)   ; becomes (>= (bag.count x a) 1)
(bag.subbag a b)   ; becomes (= (bag.difference_subtract a b) (as bag.empty (Bag T)))
```

`@bags_deq_diff` becomes `map_diff`, as `@sets_deq_diff` does. `bag.card` is
the sum of the multiplicities.

`bag.filter` and `bag.map` take a function, and a lambda has no value in the
SMT-LIB semantics. So each is the bag its defining property says, a `choice`
of a bag over a `forall` of its elements:

```smt2
(bag.filter p a)   ; the bag b with (= (bag.count x b) (ite (p x) (bag.count x a) 0))
(bag.map f a)      ; the bag b with (= (bag.count y b) (bag.card (bag.filter (= (f x) y) a)))
```

Both have a meaning for a lambda of one variable only. A lambda transforms
into the stub `lam x T F` (see `lambda` in `install/defs/Cpc.eos`), and the
encoding binds its own variable `x` to the element, so `(p x)` is its body `F`:

```smt2
(bag.filter (lambda ((y Int)) (> y 5)) a)
; the bag b with (forall ((y Int)) (= (bag.count y b) (ite (> y 5) (bag.count y a) 0)))
```

`a` is bound by a let first, and the other binders use the reserved names `@`,
`@Tuple` and `@x`, so that they capture nothing. A function symbol has no
meaning here: `bag.map` would need a fourth reserved name, which the Eunoia
compiler does not provide. The preimage of `y` under an injective `f`, the
skolem `@bags_map_preimage_injective`, is the choice of an element `x` with
`(= (f x) y)`. `bag.fold` and the table operators have no semantics yet.

## Regenerate and build

```bash
install/defs/bags/install-bags.sh <cvc5>          # applies the patches, then compiles
lake -d verification build CpcBagsVerification    # semantics and proofs, with Mathlib
```

`<cvc5>` is a checkout of cvc5 with the bag rules,
`proofs/eo/cpc/expert/rules/Bags.eo`; cvc5 main has all of them.

A patch that no longer applies means `install/defs` changed under it. Apply it
by hand and write it again, e.g. for `Cpc.eos`:

```bash
diff -u --label Cpc.eos --label Cpc.eos install/defs/Cpc.eos Cpc-with-bags.eos > install/defs/bags/Cpc.eos.patch
```

## What is proven

`CpcBags/Proofs/BagRules.lean` and `BagExt.lean` prove that the conclusion of
each rule evaluates to true in every model, given that its bag terms evaluate
to bags. For example, `bags_count_def_union_disjoint`:

```smt2
(= (bag.count e (bag.union_disjoint a b)) (+ (bag.count e a) (bag.count e b)))
```

| cvc5 rule            | theorems                                        |
| -------------------- | ----------------------------------------------- |
| `BAGS_COUNT_NON_NEG` | `bags_count_non_neg`                            |
| `BAGS_COUNT_DEF`     | `bags_count_def_{empty,bag,union_disjoint,union_max,inter_min,difference_subtract,difference_remove,setof}` |
| `BAGS_MAKE_SPLIT`    | `bags_make_split`                               |
| `BAGS_EXT`           | `bags_ext` (via `map_ext`, extensionality of canonical maps) |
| `BAGS_FILTER_UP`     | `bags_filter_up`                                |
| `BAGS_FILTER_DOWN`   | `bags_filter_down`                              |
| `BAGS_MAP_UP`        | `bags_map_up`                                   |
| `BAGS_MAP_UP_INJECTIVE` | `bags_map_up_injective`                      |
| `BAGS_MAP_DOWN_INJECTIVE` | `bags_map_down_injective`                  |
| `BAGS_TABLE_PROJECT_ELIM` | `bags_table_project_elim` (via `bags_map_congr`) |
| `bags-member-elim` (RARE) | `bags_member_elim`                         |
| `bags-subbag-elim` (RARE) | `bags_subbag_elim`                         |
| `bags-count-empty` (RARE) | `bags_count_empty`                         |
| `bags-count-bag-make` (RARE) | `bags_count_bag_make`                   |

The RARE rules are those of `proofs/eo/cpc/expert/rules/RewritesExpert.eo`;
`install-bags.sh` compiles only the bag ones. Their proofs, and that of
`BAGS_TABLE_PROJECT_ELIM`, are in `CpcBags/Proofs/BagRewrites.lean`.
`table.project` is eliminated into a `bag.map`, as cvc5 does:

```smt2
(table.project (@list 0 2) a)   ; is (bag.map (lambda ((@ T)) (tuple.project (@list 0 2) @)) a)
```

so `BAGS_TABLE_PROJECT_ELIM` equates two maps whose lambdas differ only in
the name of their variable.

For the filter and map rules, `CpcBags/Proofs/BagFilterMap.lean` first shows that the
`choice` of `bag.filter` and `bag.map` has a bag to pick, by building it from
the map of `a` (`filterMap`, `mapMap`). The rules apply the function by
substitution, so that they are first-order:

```smt2
(bag.filter (lambda ((y Int)) (> y 5)) a)   ; (P e) in BAGS_FILTER_UP is (> e 5)
```

A hypothesis of each theorem says that this substituted term evaluates to what
the body of the function does with its variable bound to the element, which is
what substitution preserves.

The two injective rules have the injectivity of the function as a premise,
which cvc5 proves with a subsolver:

```smt2
(forall ((x T) (y T)) (=> (= (f x) (f y)) (= x y)))
```

`injective_of_premise` derives from it that the function is injective on the
elements, so that each element of `(bag.map f a)` has one preimage in `a`.

They use only `propext`, `Classical.choice` and `Quot.sound`.

## What is not proven

The per-rule obligations `cmd_step_<rule>_properties` of the checker are not
discharged. The compiler writes them under `CpcBags/Proofs/Rules/` with `sorry`
for a proof, and `install-bags.sh` drops them. Discharging them needs the
infrastructure of `Cpc/Proofs` (translation, type preservation, substitution)
extended to the bag constructors. It is what would discharge the hypotheses
above: that the bag operators return canonical bags (`IsBag`), and that a
substituted term evaluates as the body of the function does.

One hypothesis cannot be discharged as the semantics stands: that the body of
a lambda evaluates the same under the reserved names the encodings bind. A
body with a free variable named `@`, `@Tuple` or `@x`, at the type the
encoding binds it, would be captured. cvc5 never names a variable so, but the
translation does not refuse such a name, as it refuses a datatype named with
a leading `@` (see `$eo_to_smt_reserved_datatype_name`); it would have to,
or the encodings would have to check the body for one.
