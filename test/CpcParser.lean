import Cpc.Api
import Cpc.Parser
import Cpc.SmtTranslate

namespace Cpc.Parser.Tests

open Eo SmtEval Smtm

/-- The assumptions of a parsed CPC proof, or `none` if it does not parse. -/
private def assumptions (input : String) : Option (List Term) :=
  match Eo.parseProof input with
  | .ok (assums, _) => some assums
  | .error _ => none

-- Sort applications share an allocator with ordinary sorts and reuse the same
-- instance across repeated uses, aliases and higher-order application syntax.
private def sortConstructorPrelude : String :=
  "(declare-sort U 0) (declare-sort Box 1)"

#guard assumptions (sortConstructorPrelude ++
    "(define BU () (Box U))
     (assume @p0 BU) (assume @p1 (_ Box U))
     (assume @p2 (Box Int)) (assume @p3 (Box (Box U)))
     (declare-sort V 0) (assume @p4 V)") ==
  some [.USort 3, .USort 3, .USort 4, .USort 5, .USort 6]

#guard assumptions (sortConstructorPrelude ++
    "(declare-sort Pair 2) (define PU () (Pair U))
     (assume @p0 (PU Int)) (assume @p1 (Pair U Int))
     (assume @p2 (Pair Int U))") == some [.USort 4, .USort 4, .USort 5]

#guard assumptions (sortConstructorPrelude ++
    "(assume @p0 Box)") == none
#guard assumptions (sortConstructorPrelude ++ "(assume @p0 (Box Box))") == none
#guard (assumptions (sortConstructorPrelude ++
    "(declare-const b (Box U)) (assume @p0 (= b b))")).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) == some [SmtType.Bool]

-- Nullary definitions from the CPC signature are available without repeating
-- their `define` commands in the proof.
#guard assumptions "(assume @p0 String)" ==
  some [.Apply (.UOp UserOp.Seq) (.UOp UserOp.Char)]

#guard assumptions "(assume @p0 @bv_empty)" == some [.Binary 0 0]

-- `_` is also Eunoia's higher-order application marker.  It remains distinct
-- from indexed syntax because `BitVec` has no one-index declaration.
#guard assumptions "(assume @p0 (_ BitVec 4))" ==
  some [.Apply (.UOp UserOp.BitVec) (.Numeral 4)]

-- Parameterized definitions are preloaded as macros and expand at their use
-- sites.  These exercise both generated CPC macros.
#guard assumptions "(assume @p0 (@bv 3 4))" ==
  some [.Apply (.UOp1 UserOp1.int_to_bv (.Numeral 4)) (.Numeral 3)]

#guard assumptions "(assume @p0 (@var \"x\" Int))" ==
  some [.Var (.String (native_string_lit "x")) (.UOp UserOp.Int)]

/-!
## Syntax emitted by cvc5

Parameterized constants in CPC use flat Eunoia applications, while SMT-LIB
uses `(_ ...)`.  Numeric, symbolic, and internal-operator indices must all
produce the same terms in the two spellings.
-/

#guard assumptions "(assume @p0 (extract 1 0 #b1010))" ==
  assumptions "(assume @p0 ((_ extract 1 0) #b1010))"

-- Eunoia marks a curried application with `_`, so `(extract 1 0)` in head
-- position is not the indexed operator.  Reading it as one accepted proofs
-- Ethos refuses to parse, which is what `((extract 1 0) a)` provoked.
#guard assumptions "(assume @p0 ((extract 1 0) #b1010))" == none

#guard assumptions "(assume @p0 (@bit 0 #b1))" ==
  assumptions "(assume @p0 ((_ @bit 0) #b1))"

private def datatypePrelude : String :=
  "(declare-datatypes ((D 0)) (((a) (b)))) (declare-const d D)"

#guard assumptions (datatypePrelude ++ "(assume @p0 (is a d))") ==
  assumptions (datatypePrelude ++ "(assume @p0 ((_ is a) d))")

-- SMT-LIB type ascription supplies the same sort index as Eunoia's `_` form.
#guard assumptions "(assume @p0 (as set.empty (Set Int)))" ==
  assumptions "(assume @p0 (_ set.empty (Set Int)))"

-- Ordinary qualified identifiers check the ascribed type, including when
-- selecting one of several declarations or the return type of a function.
private def ascriptionPrelude : String :=
  "(declare-sort S 0) (declare-const x S) (declare-const x Int)
   (declare-fun f (Int) S) (declare-fun f (Int) Int)"

#guard assumptions (ascriptionPrelude ++ "(assume @p0 (as x S))") ==
  some [.UConst 1 (.USort 1)]
#guard assumptions (ascriptionPrelude ++ "(assume @p0 (as x Int))") ==
  some [.UConst 2 (.UOp .Int)]
#guard assumptions (ascriptionPrelude ++ "(assume @p0 (as x Bool))") == none
#guard assumptions (ascriptionPrelude ++ "(assume @p0 ((as f S) 1))") ==
  assumptions "(declare-sort S 0) (declare-const x S) (declare-const x Int)
    (declare-fun f (Int) S) (assume @p0 (f 1))"
#guard assumptions (ascriptionPrelude ++ "(assume @p0 ((as f Bool) 1))") == none
#guard assumptions "(assume @p0 (as true Bool))" == some [.Boolean true]
#guard assumptions "(declare-const true Int) (assume @p0 (as true Bool))" ==
  some [.Boolean true]
#guard assumptions "(assume @p0 (as 1 Int))" == none

-- Ascribing a bare list operator must not turn it into its nil terminator.
#guard assumptions "(assume @p0 (as and Bool))" == none
#guard assumptions "(assume @p0 (as or Bool))" == none
#guard match assumptions "(assume @p0 ((as and Bool) true false)) (assume @p1 (and true false))" with
  | some [t, expected] => t == expected
  | _ => false

-- A direct unary chain in a proof has no comparisons. A curried application
-- still needs its second operand and cannot be replaced by true.
#guard assumptions "(assume @p0 (<= 7)) (assume @p1 (= 7))" ==
  some [.Boolean true, .Boolean true]
#guard assumptions "(declare-const x Int) (assume @p0 (_ = x))" == none
#guard assumptions "(declare-const x Int) (assume @p0 (= ((_ = x) x) true))" == none
#guard assumptions "(declare-const x Int) (assume @p0 (_ (= x) x))" == none
#guard assumptions "(assume @p0 ((as = Bool) 7))" == none

-- As in Ethos, `let` is not syntax in a proof, nor is `eo::define` supported:
-- shared subterms are written with `define`.  `let` is an ordinary symbol.
#guard assumptions
    "(declare-const x Bool)
     (assume @p0 (let ((_let_1 x)) _let_1))" == none
#guard assumptions
    "(declare-const x Bool)
     (assume @p0 (eo::define ((_let_1 x)) _let_1))" == none
-- Following SMT-LIB, `:` is not a symbol character (cvc5/ethos#315): no `eo::`
-- builtin is read in a proof, and a symbol with `:` has to be quoted.
#guard assumptions "(declare-const P Bool) (assume @p0 (eo::not P))" == none
#guard assumptions "(declare-const a:b Bool) (assume @p0 a:b)" == none
#guard assumptions "(declare-const |a:b| Bool) (assume @p0 |a:b|)" ==
  assumptions "(declare-const b Bool) (assume @p0 b)"
#guard (assumptions "(declare-const |eo::define| Bool) (assume @p0 |eo::define|)").isSome
#guard assumptions "(declare-const let Bool) (assume @p0 let) (assume @p1 |let|)" ==
  assumptions "(declare-const b Bool) (assume @p0 b) (assume @p1 b)"

-- `declare-datatype` is SMT-LIB's form of a block declaring one datatype.
#guard assumptions
    "(declare-datatype L ((nl) (cns (hd Int) (tl L)))) (declare-const x L)
     (assume @p0 (= (tl (cns 1 x)) nl))" ==
  assumptions
    "(declare-datatypes ((L 0)) (((nl) (cns (hd Int) (tl L))))) (declare-const x L)
     (assume @p0 (= (tl (cns 1 x)) nl))"

#guard (assumptions
    "(declare-datatypes ((L 0)) (((nl) (cns (hd Int) (tl L))))) (declare-const x L)
     (assume @p0 (= (tl (cns 1 x)) nl))").isSome

-- Its parametric form is accepted, as the plural's is.
#guard assumptions
    "(declare-datatype L (par (X) ((nl) (cns (hd X) (tl (L X)))))) (assume @p0 true)"
  == some [.Boolean true]

-- Parameters and recursive datatype references share one representation.
-- Constructor inference must bind X while preserving the recursive L field.
private def parametricListPrelude : String :=
  "(declare-datatype L (par (X) ((nl) (cns (hd X) (tl (L X))))))
   (declare-const xs (L Int))"

private def listConstructorUse : String := "(assume @p0 (= (hd (cns 1 xs)) 1))"

#guard (assumptions (parametricListPrelude ++ listConstructorUse)).map
    (List.map __eo_typeof) == some [.Bool]
#guard (assumptions (parametricListPrelude ++ "(assume @p0 (= (as nl (L Int)) (tl xs)))")).map
    (List.map __eo_typeof) == some [.Bool]

-- Instantiating the outer list must preserve the inner list's own references.
#guard (assumptions (parametricListPrelude ++
    "(declare-const xss (L (L Int))) (assume @p0 (= (hd (cns xs xss)) xs))")).map
    (List.map __eo_typeof) == some [.Bool]

-- Indexed operators instantiate their generic constructor or selector index.
private def listIndexedUses : String :=
  "(assume @p0 ((_ is cns) xs)) (assume @p1 (= ((_ update hd) xs 1) xs))"

#guard (assumptions (parametricListPrelude ++ listIndexedUses)).map
    (List.map __eo_typeof) == some [.Bool, .Bool]

-- Datatype applications are normalized at the parser boundary, including
-- standalone sorts passed as proof arguments.
private def listType (field : Term) : Term :=
  .DatatypeType (native_string_lit ".par_1_L")
    (.cons (native_string_lit ".par_1_L")
      (.sum .unit (.sum (.cons field (.cons (.DatatypeTypeRef (native_string_lit ".par_1_L")) .unit)) .null)) .nil)

#guard assumptions (parametricListPrelude ++ "(assume @p0 (L Int))") ==
  some [listType (.UOp .Int)]

private def reflArgument : Except String (List Term × CCmdList) → Option Term
  | .ok (_, .cons (.step .refl (.cons t .nil) .nil) .nil) => some t
  | _ => none

#guard reflArgument (Eo.parseProof
    (parametricListPrelude ++ "(step @p0 :rule refl :args ((L Int)))")) ==
  some (listType (.UOp .Int))

-- An unresolved generic term is refused at the proof boundary. An ambiguous
-- constructor needs an explicit ascription, not a sort as an ordinary argument.
#guard assumptions (parametricListPrelude ++ "(assume @p0 L)") == none
#guard assumptions (parametricListPrelude ++ "(assume @p0 (L L))") == none
#guard assumptions (parametricListPrelude ++ "(assume @p0 (= (nl (L Int)) xs))") == none
#guard assumptions (parametricListPrelude ++ "(assume @p0 (= nl xs))") == none
#guard assumptions (parametricListPrelude ++ "(assume @p0 (= nl))") == none
#guard assumptions (parametricListPrelude ++ "(assume @p0 (= (as nl (L Int))))") ==
  some [.Boolean true]
#guard match Eo.parseProof (parametricListPrelude ++ "(step @p0 :rule refl :args (nl))") with
  | .error e => e.contains "(as constructor Sort)"
  | .ok _ => false

-- A partial sort application keeps its parameters in parser metadata, even
-- when it is named by a definition and completed later.
private def parametricPairPrelude : String :=
  "(declare-datatype P (par (X Y) ((pair (fst X) (snd Y)))))"

#guard assumptions (parametricPairPrelude ++ "(assume @p0 (P Int))") == none
#guard assumptions (parametricPairPrelude ++
    "(define PI () (P Int)) (assume @p0 (PI Bool))") ==
  assumptions (parametricPairPrelude ++ "(assume @p0 (P Int Bool))")

-- A template can use an earlier datatype with its parameters in a different
-- order; both templates are instantiated before their operators reach the core.
private def swappedPairUse : String :=
  parametricPairPrelude ++
  "(declare-datatype Q (par (X Y) ((wrap (unwrap (P Y X))))))
   (declare-const q (Q Int Bool))
   (assume @p0 (= (wrap (pair true 1)) q))
   (assume @p1 (= (snd (unwrap q)) 1))"

#guard (assumptions swappedPairUse).map (List.map __eo_typeof) == some [.Bool, .Bool]
#guard (assumptions swappedPairUse).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) == some [SmtType.Bool, SmtType.Bool]

-- Open sort applications in datatype fields are instantiated with the datatype.
-- Inference recovers the argument of Box from the operand's allocated sort.
private def boxedDatatypeUses : String :=
  "(declare-sort Box 1)
   (declare-datatype D (par (A) ((empty) (wrap (unbox (Box A))))))
   (declare-const b (Box Int)) (declare-const d (D Int))
   (assume @p0 (= (wrap b) d))
   (assume @p1 (= (unbox d) b))
   (assume @p2 (= (as empty (D Int)) (as empty (D Int))))
   (assume @p3 ((_ is wrap) d))
   (assume @p4 (= ((_ update unbox) d b) d))
   (declare-const bb (Box Bool)) (declare-const db (D Bool))
   (assume @p5 (= (wrap bb) db))"

#guard (assumptions boxedDatatypeUses).map (List.map __eo_typeof) ==
  some [.Bool, .Bool, .Bool, .Bool, .Bool, .Bool]
#guard (assumptions boxedDatatypeUses).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) ==
  some [SmtType.Bool, SmtType.Bool, SmtType.Bool, SmtType.Bool, SmtType.Bool, SmtType.Bool]

-- A datatype argument can itself contain an open parameter while its template
-- is read; it must not be allocated as a ground sort prematurely.
private def boxedListUses : String :=
  parametricListPrelude ++
  "(declare-sort Box 1)
   (declare-datatype W (par (A) ((pack (unpack (Box (L A)))))))
   (declare-const b (Box (L Int))) (declare-const w (W Int))
   (assume @p0 (= (pack b) w))
   (assume @p1 (= (unpack w) b))"

#guard (assumptions boxedListUses).map (List.map __eo_typeof) == some [.Bool, .Bool]
#guard (assumptions boxedListUses).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) == some [SmtType.Bool, SmtType.Bool]

-- Spec translates the instantiated declarations produced by the parser.
#guard (assumptions (parametricListPrelude ++ listConstructorUse)).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) == some [SmtType.Bool]
#guard (assumptions (parametricListPrelude ++ listIndexedUses)).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) == some [SmtType.Bool, SmtType.Bool]
#guard (assumptions (parametricListPrelude ++
    "(declare-const xss (L (L Int))) (assume @p0 (= (hd (cns xs xss)) xs))")).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) == some [SmtType.Bool]

-- Unused parameters still distinguish instances, both before and after SMT
-- translation. Aliases and repeated applications reuse the same identity.
private def phantomPrelude : String :=
  "(declare-datatype P (par (A B) ((empty) (wrap (value Int)))))"

#guard match assumptions (phantomPrelude ++
    "(define PI () (P Int)) (define PIB () (PI Bool))
     (assume @p0 PIB) (assume @p1 (P Int Int)) (assume @p2 (P Bool Int))
     (assume @p3 (P Int Bool))") with
  | some [a, b, c, d] => a == d && a != b && a != c && b != c &&
      __eo_to_smt_type a != __eo_to_smt_type b &&
      __eo_to_smt_type b != __eo_to_smt_type c
  | _ => false

-- An open phantom application must retain its arguments until the enclosing
-- template is instantiated. Inference must also recover them from an operand.
private def nestedPhantomUses : String := phantomPrelude ++
  "(declare-datatype W (par (A B) ((pack (unpack (P B A))))))
   (declare-const x (W Int Bool)) (declare-const y (W Bool Int))
   (assume @p0 (= (pack (as empty (P Bool Int))) x))
   (assume @p1 (= (pack (as empty (P Int Bool))) y))
   (assume @p2 (= (unpack x) (as empty (P Bool Int))))
   (assume @p3 (W Int Bool)) (assume @p4 (W Bool Int))"

#guard match assumptions nestedPhantomUses with
  | some [a, b, c, x, y] =>
      [a, b, c].map __eo_typeof == [.Bool, .Bool, .Bool] &&
      [a, b, c].map (fun t => __smtx_typeof (__eo_to_smt t)) ==
        [SmtType.Bool, SmtType.Bool, SmtType.Bool] && x != y
  | _ => false

-- The recursive operand carries even a parameter absent from every field.
private def phantomRecursiveUses : String :=
  "(declare-datatype C (par (A) ((end) (more (tail (C A))))))
   (declare-const c (C Int))
   (assume @p0 (= (tail (more c)) c))
   (assume @p1 ((_ is more) c))
   (assume @p2 (= ((_ update tail) c c) c))"

#guard (assumptions phantomRecursiveUses).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) ==
  some [SmtType.Bool, SmtType.Bool, SmtType.Bool]

-- Instantiating either member of a mutual block registers both. Constructor
-- inference and selectors must agree with explicit applications of each sort.
private def mutualParametricUses : String :=
  "(declare-datatypes ((Tree 1) (Forest 1))
     ((par (A) ((node (kids (Forest A)))))
      (par (B) ((leaf) (grow (tree (Tree B)) (rest (Forest B)))))))
   (declare-const ts (Forest Int)) (declare-const t (Tree Int))
   (assume @p0 (= (node ts) t))
   (assume @p1 (= (kids (node ts)) ts))
   (assume @p2 (= (tree (grow t ts)) t))
   (assume @p3 (= (rest (grow t ts)) ts))"

#guard (assumptions mutualParametricUses).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) ==
  some [SmtType.Bool, SmtType.Bool, SmtType.Bool, SmtType.Bool]

-- A block may mix arities. Its datatype of arity zero has one instance, which
-- shares a declaration with the instance it refers to and refers back to it.
private def mixedArityUses : String :=
  "(declare-datatypes ((A 1) (B 0))
     ((par (X) ((leafA (va X)) (mkA (ab B))))
      ((leafB) (mkB (ba (A Int))))))
   (declare-const x (A Int)) (declare-const y (A Bool)) (declare-const b B)
   (assume @p0 (= (ba (mkB x)) x))
   (assume @p1 (= ((as mkA (A Bool)) b) y))
   (assume @p2 (= (ab (ba b)) b))"

#guard (assumptions mixedArityUses).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) ==
  some [SmtType.Bool, SmtType.Bool, SmtType.Bool]

-- Instances that refer to each other at swapped or ground arguments are built
-- as the blocks they form: (A Int Bool) with (B Bool Int), and (L Bool) after (L Int).
private def nonUniformUses : String :=
  "(declare-datatypes ((A 2) (B 2))
     ((par (X Y) ((a0) (mkA (ab (B Y X)))))
      (par (X Y) ((b0) (mkB (ba (A Y X)))))))
   (declare-datatype L (par (X) ((nil) (c (h X) (t (L Int))))))
   (declare-const x (A Int Bool)) (declare-const y (B Bool Int)) (declare-const l (L Bool))
   (assume @p0 (= (ab x) y))
   (assume @p1 (= (mkA (mkB x)) x))
   (assume @p2 (= (h (t l)) 1))
   (assume @p3 (= (c true (c 1 (as nil (L Int)))) l))"

#guard (assumptions nonUniformUses).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) ==
  some [SmtType.Bool, SmtType.Bool, SmtType.Bool, SmtType.Bool]

-- An instance referring to two instances of one block, (L Int) and (M Int),
-- has fields of the same types as those instances, whose own references
-- within their block stay references.
private def sharedBlockUses : String :=
  "(declare-datatypes ((A 1) (L 1) (M 1))
     ((par (X) ((a (a1 (L X)) (a2 (M X)))))
      (par (X) ((ln) (lc (lh X) (lt (M X)))))
      (par (X) ((mn) (mc (mh X) (mt (L X)))))))
   (declare-const x (A Int)) (declare-const l (L Int)) (declare-const m (M Int))
   (assume @p0 (= (a1 x) l))
   (assume @p1 (= (a2 x) m))
   (assume @p2 (= (lt (mt (a2 x))) m))"

#guard (assumptions sharedBlockUses).map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) ==
  some [SmtType.Bool, SmtType.Bool, SmtType.Bool]

-- Refused: a datatype needing infinitely many instances, and a declared sort
-- applying a parametric datatype to the wrong number of arguments.
#guard assumptions
    "(declare-datatype O (par (X) ((none) (some (val X)))))
     (declare-datatype N (par (X) ((nil) (cons (hd X) (tl (N (O X)))))))
     (assume @p0 true)" == none
#guard assumptions (parametricListPrelude ++ "(declare-const y (L Int Int)) (assume @p0 true)") == none
#guard assumptions (parametricListPrelude ++ "(declare-const y L) (assume @p0 true)") == none

-- Declaration identity is part of the key even for structurally equal blocks.
#guard match assumptions
    "(declare-datatype P (par (A) ((first)))) (define Old () (P Int))
     (declare-datatype P (par (A) ((second))))
     (assume @p0 Old) (assume @p1 (P Int))" with
  | some [a, b] => a != b
  | _ => false

-- Source names resembling generated ones are escaped injectively, including
-- declarations encountered after an instance has already been allocated.
#guard match assumptions
    "(declare-datatype P (par (A) ((empty) (wrap (value Int)))))
     (define PI () (P Int))
     (declare-datatype .par_1_P ((empty1) (wrap1 (value1 Int))))
     (declare-datatype ..par_1_P ((empty2) (wrap2 (value2 Int))))
     (assume @p0 PI) (assume @p1 .par_1_P) (assume @p2 ..par_1_P)" with
  | some [a, b, c] => a != b && a != c && b != c &&
      [a, b, c].all (fun t => __eo_to_smt_type t != SmtType.None)
  | _ => false

#guard (assumptions
    "(declare-datatype .D ((end) (more (tail .D))))
     (declare-const d .D) (assume @p0 (= (tail (more d)) d))").map
    (List.map (fun t => __smtx_typeof (__eo_to_smt t))) == some [SmtType.Bool]

-- A constructor, selector or datatype is named by a symbol.  Read as a
-- constructor, `#b1` would stop meaning the bit-vector literal.
#guard assumptions "(declare-datatypes ((D 0)) (((c (s Int)) (#b1)))) (assume @p0 (= #b1 #b1))"
  == none
#guard assumptions "(declare-datatypes ((D 0)) (((c (#b1 Int)) (e)))) (assume @p0 true)"
  == none
#guard assumptions "(declare-datatypes ((#b1 0)) (((c) (e)))) (assume @p0 true)"
  == none
#guard (assumptions "(declare-datatypes ((D 0)) (((c (s Int)) (e)))) (assume @p0 (= e e))").isSome

/-!
## Binders

`forall` and `exists` carry Eunoia's `:binder @list`: a sorted variable list
denotes the `@list` of the variables `(@var name type)`, which are bound in the
body.  A variable is the same term wherever its name and type are.
-/

private def quantPrelude : String := "(declare-const P (-> Int Int Bool))"

#guard assumptions (quantPrelude ++ "(assume @p0 (forall ((x Int) (y Int)) (P x y)))") ==
  assumptions (quantPrelude ++
    "(assume @p0 (forall (@list (@var \"x\" Int) (@var \"y\" Int))
       (P (@var \"x\" Int) (@var \"y\" Int))))")

#guard assumptions (quantPrelude ++ "(assume @p0 (exists ((x Int)) (P x x)))") ==
  assumptions (quantPrelude ++
    "(assume @p0 (exists (@list (@var \"x\" Int)) (P (@var \"x\" Int) (@var \"x\" Int))))")

#guard (assumptions (quantPrelude ++ "(assume @p0 (forall ((x Int)) (P x x)))")).isSome

-- A variable shadows a symbol of the same name in the body, and only there.
#guard assumptions (quantPrelude ++
    "(declare-const x Int) (assume @p0 (and (forall ((x Int)) (P x x)) (P x x)))") ==
  assumptions (quantPrelude ++
    "(declare-const x Int)
     (assume @p0 (and (forall (@list (@var \"x\" Int)) (P (@var \"x\" Int) (@var \"x\" Int)))
                      (P x x)))")

-- A variable is named by a symbol.
#guard assumptions (quantPrelude ++ "(assume @p0 (forall ((7 Int)) (P 7 7)))") == none

/-!
### Quoted symbols

In SMT-LIB `|x|` and `x` are one symbol, so either spelling binds and finds the
same thing (`Logos.Parser.canonicalAtom`).  A quoted symbol that cannot be
written without its bars, such as `|5|`, keeps them and is not the literal.
-/

-- A quoted binder binds the plain name in its body, not an outer `x`.
#guard assumptions (quantPrelude ++
    "(declare-const x Int) (assume @p0 (exists ((|x| Int)) (P x x)))") ==
  assumptions (quantPrelude ++
    "(declare-const x Int) (assume @p0 (exists ((x Int)) (P x x)))")
#guard assumptions (quantPrelude ++
    "(declare-const x Int) (assume @p0 (exists ((x Int)) (P |x| |x|)))") ==
  assumptions (quantPrelude ++
    "(declare-const x Int) (assume @p0 (exists ((x Int)) (P x x)))")

-- So does a quoted macro parameter, and a quoted declaration.
#guard assumptions (quantPrelude ++
    "(declare-const y Int) (define f ((|y| Int)) (P y y)) (assume @p0 (f 6))") ==
  assumptions (quantPrelude ++ "(declare-const y Int) (assume @p0 (P 6 6))")
#guard assumptions (quantPrelude ++ "(declare-const |y| Int) (assume @p0 (P y |y|))") ==
  assumptions (quantPrelude ++ "(declare-const y Int) (assume @p0 (P y y))")

-- `|5|` is a symbol, not the numeral: declared, it is a constant; undeclared, an error.
#guard assumptions (quantPrelude ++ "(declare-const |5| Int) (assume @p0 (P |5| 5))") !=
  assumptions (quantPrelude ++ "(assume @p0 (P 5 5))")
#guard assumptions (quantPrelude ++ "(assume @p0 (P |5| 5))") == none

-- Only the keywords of Ethos's lexer keep their bars: `|forall|` is `forall`,
-- `|as|` is `as`, but `|Bool|` is not the sort `Bool`, and `par` is not a symbol.
#guard assumptions (quantPrelude ++ "(assume @p0 (|forall| ((x Int)) (P x x)))") ==
  assumptions (quantPrelude ++ "(assume @p0 (forall ((x Int)) (P x x)))")
#guard assumptions "(assume @p0 (|as| set.empty (Set Int)))" ==
  assumptions "(assume @p0 (as set.empty (Set Int)))"
#guard (assumptions "(declare-const assume Bool) (assume @p0 |assume|)").isSome
#guard assumptions "(declare-const b |Bool|) (assume @p0 b)" == none
#guard assumptions "(declare-const par Bool) (assume @p0 par)" == none
#guard (assumptions "(declare-const |par| Bool) (assume @p0 |par|)").isSome

/-!
### Characters

Atoms Ethos's lexer refuses are refused (`Logos.Parser.checkAtom`): a string
literal holds printable ASCII only, a quoted symbol no backslash or control
character other than whitespace, and a plain symbol only SMT-LIB's characters.
-/

#guard (assumptions "(assume @p0 (= \"a b\" \"a\\u{9}b\"))").isSome
#guard assumptions "(assume @p0 (= \"a\tb\" \"ab\"))" == none
#guard assumptions "(assume @p0 (= \"a\nb\" \"ab\"))" == none
#guard assumptions "(assume @p0 (= \"a\x7fb\" \"ab\"))" == none
#guard assumptions "(assume @p0 (= \"é\" \"ab\"))" == none
#guard assumptions "(declare-const |a\\b| Bool) (assume @p0 |a\\b|)" == none
#guard assumptions "(declare-const a\\b Bool) (assume @p0 a\\b)" == none
#guard assumptions "(declare-const é Bool) (assume @p0 é)" == none
-- Whitespace and non-ASCII characters may be quoted, and `|a\tb|` is not `|ab|`.
#guard (assumptions "(declare-const |é| Bool) (assume @p0 |é|)").isSome
#guard assumptions "(declare-const |a\tb| Bool) (declare-const |ab| Bool) (assume @p0 |a\tb|)" !=
  assumptions "(declare-const |a\tb| Bool) (declare-const |ab| Bool) (assume @p0 |ab|)"

/-!
### Definitions and substitution

A `define` with parameters is read in the scope it is given in, and its
arguments are substituted as terms.  Variables are identified by name and type,
so an argument mentioning `x`, substituted under a binder of the body that binds
`x`, is captured by it: as in Ethos, `define` is a macro.
-/

-- A free name of a macro body means what it meant at the `define`, not what a
-- macro parameter at the use site binds it to.
#guard assumptions (quantPrelude ++
    "(declare-const x Int) (define f ((y Int)) (P x y))
     (define h ((x Int)) (f x)) (assume @p0 (h 3))") ==
  assumptions (quantPrelude ++ "(declare-const x Int) (assume @p0 (P x 3))")
-- Nor what a binder at the use site binds it to (`xg` names the declared `x`).
#guard assumptions (quantPrelude ++
    "(declare-const x Int) (define f ((y Int)) (P x y))
     (assume @p0 (forall ((x Int)) (f x)))") ==
  assumptions (quantPrelude ++
    "(declare-const x Int) (define xg () x) (assume @p0 (forall ((x Int)) (P xg x)))")
-- A macro sees only the macros defined before it.
#guard assumptions (quantPrelude ++
    "(define f ((y Int)) (g y)) (define g ((y Int)) (P y y)) (assume @p0 (f 1))") == none

-- A macro argument mentioning `x`, substituted under a binder of `x`, is captured.
#guard assumptions (quantPrelude ++
    "(define f ((y Int)) (exists ((x Int)) (P y x)))
     (assume @p0 (exists ((x Int)) (f x)))") ==
  assumptions (quantPrelude ++
    "(assume @p0 (exists ((x Int)) (exists ((x Int)) (P x x))))")
-- An inner binder of another name captures nothing.
#guard assumptions (quantPrelude ++
    "(define f ((y Int)) (exists ((z Int)) (P y z)))
     (assume @p0 (exists ((x Int)) (f x)))") ==
  assumptions (quantPrelude ++
    "(assume @p0 (exists ((x Int)) (exists ((z Int)) (P x z))))")

/-!
## Datatype block order

The specification witnesses a datatype of a `declare-datatypes` block only
through references to entries declared after it, so the parser reorders a block
that was not written that way (`Logos.Parser.productiveOrder`).  Only the order
changes: a block denotes the same datatypes however it is sorted.
-/

private def mutualUse : String :=
  "(declare-const a A) (assume @p0 (= (unA a) (unA a)))"

-- The two spellings of one mutually recursive block denote the same terms.
#guard assumptions
    ("(declare-datatypes ((A 0) (B 0)) (((mkA (unA B))) ((mkB (unB A)) (nilB))))"
      ++ mutualUse) ==
  assumptions
    ("(declare-datatypes ((B 0) (A 0)) (((mkB (unB A)) (nilB)) ((mkA (unA B)))))"
      ++ mutualUse)

-- A chain of three, written back to front.
#guard assumptions
    "(declare-datatypes ((C 0) (B 0) (A 0)) (((mkC)) ((mkB (unB C))) ((mkA (unA B)))))
     (declare-const a A) (assume @p0 (= a a))" ==
  assumptions
    "(declare-datatypes ((A 0) (B 0) (C 0)) (((mkA (unA B))) ((mkB (unB C))) ((mkC))))
     (declare-const a A) (assume @p0 (= a a))"

-- A block is reordered only where it has to be.  Both spellings below are
-- already productive, since each datatype has a constructor taking no field of
-- the block, so each is left as written and the two stay distinct.
#guard assumptions
    "(declare-datatypes ((D 0) (L 0))
       (((node (children L)) (leaf)) ((lnil) (lcons (hd D) (tl L)))))
     (declare-const d D) (assume @p0 (= d d))" !=
  assumptions
    "(declare-datatypes ((L 0) (D 0))
       (((lnil) (lcons (hd D) (tl L))) ((node (children L)) (leaf))))
     (declare-const d D) (assume @p0 (= d d))"

/-!
## Overloaded names

SMT-LIB lets a symbol be declared more than once at different types, and lets a
proof's own symbol carry the name of one of the signature's operators.  A name
is then ambiguous, and the reading that has a type is the one meant.
-/

private def overloadPrelude : String :=
  "(declare-sort A 0) (declare-sort B 0)
   (declare-const f (-> A Bool)) (declare-const f (-> B Bool))
   (declare-const a A) (declare-const b B)"

-- Each use of `f` resolves to the declaration its argument fits, in either
-- order, even though the second declaration is the more recent one.
#guard assumptions (overloadPrelude ++ "(assume @p0 (f a))") ==
  some [.Apply (.UConst 1 (.Apply (.Apply .FunType (.USort 1)) .Bool)) (.UConst 3 (.USort 1))]

#guard assumptions (overloadPrelude ++ "(assume @p0 (f b))") ==
  some [.Apply (.UConst 2 (.Apply (.Apply .FunType (.USort 2)) .Bool)) (.UConst 4 (.USort 2))]

-- A symbol named after a builtin operator: `is` is also the datatype tester,
-- which does not fit an uninterpreted sort, so the declared symbol is meant.
#guard assumptions
    "(declare-sort F 0) (declare-const is (-> F Bool)) (declare-const c F)
     (assume @p0 (is c))" ==
  some [.Apply (.UConst 1 (.Apply (.Apply .FunType (.USort 1)) .Bool)) (.UConst 2 (.USort 1))]

-- The builtin still wins where it is the reading that fits.
#guard assumptions (datatypePrelude ++ "(declare-const is (-> D Bool))
     (assume @p0 (is a d))") ==
  assumptions (datatypePrelude ++ "(assume @p0 (is a d))")

/-!
## Types of binder applications

Typing a `lambda` inspects its variable list, so the parser must keep that list
when it computes the type that a nil terminator depends on.
-/

private def lambdaPrelude : String :=
  "(declare-const f (-> Int Int)) (define @l () (lambda ((x Int)) (+ x 1)))"

private def intFun : Term := .Apply (.Apply .FunType (.UOp UserOp.Int)) (.UOp UserOp.Int)

private def lambdaTerm : Term :=
  .Apply (.Apply (.UOp UserOp.lambda)
      (.Apply (.Apply .__eo_List_cons (.Var (.String (native_string_lit "x")) (.UOp UserOp.Int)))
        .__eo_List_nil))
    (.Apply (.Apply (.UOp UserOp.plus) (.Var (.String (native_string_lit "x")) (.UOp UserOp.Int)))
      (.Apply (.Apply (.UOp UserOp.plus) (.Numeral 1)) (.Numeral 0)))

#guard assumptions (lambdaPrelude ++ "(assume @p0 (+ (_ @l 1) 2))") ==
  some [.Apply (.Apply (.UOp UserOp.plus) (.Apply lambdaTerm (.Numeral 1)))
    (.Apply (.Apply (.UOp UserOp.plus) (.Numeral 2)) (.Numeral 0))]

#guard assumptions (lambdaPrelude ++ "(assume @p0 (distinct @l f))") ==
  some [.Apply (.UOp UserOp.distinct)
    (.Apply (.Apply (.UOp UserOp._at__at_TypedList_cons) lambdaTerm)
      (.Apply (.Apply (.UOp UserOp._at__at_TypedList_cons) (.UConst 1 intFun))
        (.Apply (.UOp UserOp._at__at_TypedList_nil) intFun)))]

#guard assumptions (lambdaPrelude ++ "(assume @p0 (= f @l f))") ==
  some [.Apply (.Apply (.UOp UserOp.and) (.Apply (.Apply (.UOp UserOp.eq) (.UConst 1 intFun)) lambdaTerm))
    (.Apply (.Apply (.UOp UserOp.and) (.Apply (.Apply (.UOp UserOp.eq) lambdaTerm) (.UConst 1 intFun)))
      (.Boolean true))]

/-!
## The order of assume and step

A proof is read as an assumption set together with the steps that refute it, so
every `assume` stands before the first proof step.  Ethos accepts one anywhere;
`docs/parser.md` records the difference.
-/

-- The same three commands, differing only in where the `assume` stands.
#guard (assumptions
    "(declare-const x Bool)
     (assume @p0 x)
     (step @p1 :rule evaluate :args ((not true)))").isSome

#guard assumptions
    "(declare-const x Bool)
     (step @p1 :rule evaluate :args ((not true)))
     (assume @p0 x)" == none

-- A reference input is read with SMT-LIB's `let` (`parseProofWithReference`);
-- a proof is not.
private def withReference (reference proof : String) : Option (List Term × List Term) :=
  match Logos.Sexp.Parser.manySexps!.run reference with
  | .error _ => none
  | .ok ref =>
    match Eo.parseProofWithReference ref proof with
    | .ok (refs, assums, _) => some (refs, assums)
    | .error _ => none

private def letsMatch (reference proof : String) : Bool :=
  match withReference reference proof with
  | some (refs, assums) => refs == assums
  | none => false

-- A `let` is substituted, and the proof uses the reference's symbols.
#guard letsMatch "(declare-const p Bool) (assume r (let ((y p)) (and y y)))"
  "(assume a (and p p))"
-- Parallel binding: `y` is bound to the outer `x`.
#guard letsMatch
  "(declare-const x Int) (declare-const z Int) (assume r (let ((x z) (y x)) (= x y)))"
  "(assume a (= z x))"
-- Nested lets, and a let under a binder whose value mentions its variable.
#guard letsMatch
  "(declare-fun P (Int) Bool) (assume r (forall ((x Int)) (let ((y x)) (let ((z (P y))) (and z z)))))"
  "(assume a (forall ((x Int)) (and (P x) (P x))))"
-- The names of a `let` are in scope for its body only.
#guard (withReference "(declare-const p Bool) (assume r (and (let ((y p)) y) y))" "").isNone
-- A malformed `let`, and `let` used as a symbol, are refused in a reference.
#guard (withReference "(declare-const p Bool) (assume r (let ((y p))))" "").isNone
#guard (withReference "(declare-const let Bool)" "").isNone
-- A proof read after a reference still has no `let`.
#guard (withReference "(declare-const p Bool) (assume r p)"
  "(assume a (let ((y p)) y))").isNone
-- A reference has no proof commands.
#guard (withReference "(declare-const p Bool) (assume-push r p)" "").isNone
-- A reference has no `define`, with or without parameters.
#guard (withReference "(declare-const p Bool) (define q () p) (assume r q)" "").isNone
#guard (withReference "(declare-const p Bool) (define f ((x Bool)) (let ((y x)) y)) (assume r (f p))" "").isNone
-- A client that compares terms is told which term each declared name denotes: the
-- reference's `x` and `f` are the ones the proof's assumption is about.
private def declared (reference proof : String) : Option (List (String × Term) × List Term) :=
  match Logos.Sexp.Parser.manySexps!.run reference with
  | .error _ => none
  | .ok ref =>
    match Eo.parseProofWithDeclarations proof ref with
    | .ok p => some (p.declarations, p.assumptions)
    | .error _ => none

#guard
  let int := Term.UOp .Int
  let x := Term.UConst 1 int
  let f := Term.UConst 2 (.Apply (.Apply .FunType int) .Bool)
  declared "(declare-const x Int) (declare-fun f (Int) Bool) (assume r (f x))"
      "(declare-const |y| Int) (assume a (f x))" ==
    some ([("x", x), ("f", f), ("y", .UConst 3 int)], [.Apply f x])
-- A name declared twice is listed twice, and each entry keeps the constant it was.
#guard declared "" "(declare-sort U 0) (declare-const x Int) (declare-const x U) (declare-const |a b| Bool)" ==
  some ([("U", .USort 1), ("x", .UConst 1 (.UOp .Int)), ("x", .UConst 2 (.USort 1)),
    ("|a b|", .UConst 3 .Bool)], [])
-- A sort of the problem may have the name of one of CPC's own sorts, and is then a
-- sort like any other.
#guard declared "(declare-sort Set 1) (declare-const a (Set Bool)) (declare-const b (Set Bool)) (assume r (= a b))"
    "(assume p (= a b))" ==
  some ([("a", .UConst 1 (.USort 2)), ("b", .UConst 2 (.USort 2))],
    [.Apply (.Apply (.UOp .eq) (.UConst 1 (.USort 2))) (.UConst 2 (.USort 2))])

-- The names of a `let` are bound once each.
#guard (withReference "(declare-const p Bool) (assume r (let ((y p) (y p)) y))" "").isNone
-- The proof cannot cite a reference's assumption as a premise.
#guard (withReference "(declare-const p Bool) (assume r p)"
  "(assume a p) (step t p :rule refl :premises (r))").isNone
#guard (withReference "(declare-const p Bool) (assume r p)" "(assume r p)").isSome
-- `:` is not a symbol character, so no `eo::` builtin is read in a reference.
#guard (withReference "(declare-fun P (Int) Bool)
  (assume r (forall ((x Int)) (eo::define ((y (P x))) y)))" "").isNone
-- Without a reference, as before.
#guard (assumptions "(declare-const p Bool) (assume a (let ((y p)) y))").isNone
-- A reference's `|let|` is the proof's `|let|` and `let`, as in Ethos.
#guard letsMatch "(declare-const |let| Bool) (assume r |let|)" "(assume a |let|)"
#guard letsMatch "(declare-const |let| Bool) (assume r |let|)" "(assume a let)"
#guard letsMatch "(declare-fun |let| (Bool) Bool) (declare-const p Bool) (assume r (|let| p))"
  "(assume a (let p))"
-- A `let` name hides a macro of that name, as in Ethos, which opens a scope.
#guard letsMatch "(declare-fun g (Bool Bool) Bool) (declare-const p Bool)
  (assume r (let ((@var g)) (@var p p)))" "(assume a (g p p))"
#guard letsMatch "(declare-fun g (Bool) Bool) (declare-const p Bool)
  (assume r (let ((@var g)) (@var p)))" "(assume a (g p))"
-- It hides an operator of that name too, even when its value is ill typed.
#guard letsMatch "(declare-fun h (RegLan) Bool) (assume r (h re.allchar))"
  "(assume a (h re.allchar))"
#guard !letsMatch "(declare-fun f (Bool Bool) Bool) (declare-fun h (RegLan) Bool)
  (assume r (let ((re.allchar (f 1))) (h re.allchar)))" "(assume a (h re.allchar))"
-- So does a bound variable: `re.allchar` is the variable, whatever its type.
#guard assumptions (quantPrelude ++ "(assume @p0 (forall ((re.allchar Int)) (P re.allchar 0)))") ==
  assumptions (quantPrelude ++
    "(assume @p0 (forall (@list (@var \"re.allchar\" Int)) (P (@var \"re.allchar\" Int) 0)))")

/-!
## Names, declared types and step annotations, as Ethos reads them

These inputs are found by anoieu's fuzzer, where logos accepted what Ethos refuses.
-/

private def parses (input : String) : Bool :=
  match Eo.parseProof input with
  | .ok _ => true
  | .error _ => false

private def contra (step : String) : String :=
  "(assume @a true) (assume @b (not true)) " ++ step

-- An assume or step is named by a symbol, not a literal.
#guard parses (contra "(step @s false :rule contra :premises (@a @b))")
#guard !parses "(assume 7 true)"
#guard !parses "(assume \"a\" true)"
#guard !parses "(assume-push #b1 true)"
#guard !parses (contra "(step 7 false :rule contra :premises (@a @b))")
#guard !parses (contra "(step-pop 7 false :rule contra :premises (@a @b))")
-- The type of a declared symbol is a sort.
#guard parses "(declare-sort U 0) (declare-const u U) (declare-const f (-> Int U))
  (declare-fun g (Int U) Bool) (declare-const a (Array Int U))"
#guard !parses "(declare-const c and)"
#guard !parses "(declare-const c 1)"
#guard !parses "(declare-const c (and true true))"
#guard !parses "(declare-fun h (and) Bool)"
#guard !parses "(declare-fun h (Int) true)"
-- `:rule`, then optionally `:premises`, then optionally `:args`, each once.
#guard parses (contra "(step @s :rule contra :premises (@a @b))")
#guard parses "(step @s :rule refl :args (1))"
#guard parses "(step @s :rule refl :premises () :args (1))"
#guard !parses (contra "(step @s false :premises (@a @b) :rule contra)")
#guard !parses "(step @s :args (1) :rule refl)"
#guard !parses "(step @s :rule refl :args (1) :premises ())"
#guard !parses (contra "(step @s false :rule contra :premises (@a @b) :premises (@a @b))")
#guard !parses "(step @s :rule refl :args (1) :args (1))"
#guard !parses "(step @s :rule refl :rule refl :args (1))"
#guard !parses "(step @s false)"
#guard !parses "(step @s false :rule)"
#guard match Eo.parseProof "(step @s false :rule)" with
  | .error e => (e.splitOn "missing rule name after :rule").length > 1
  | .ok _ => false

/-!
SMT-LIB text (`Logos.Parser.readInputs`): sorts have a namespace of their own,
so that a bound variable does not hide a sort, a datatype's included.
-/

private def readResults (inputs : List String) (cfg := parserConfig) :
    Option (List (Option (Except String ParserTerm))) :=
  let inputs := inputs.map fun s =>
    let e := (Logos.Sexp.Parser.manySexps!.run s).toOption.get!.head!
    match e with
    | .expr (.atom c :: _) =>
      if c.startsWith "declare-" || c == "define" then .command e else .term e
    | e => .term e
  (Logos.Parser.readInputs cfg inputs).run.toOption

private def readTerms (inputs : List String) (cfg := parserConfig) : Option (List (Option Term)) :=
  (readResults inputs cfg).map fun rs => rs.map fun r => r.bind fun r => r.toOption.map (·.value)

-- SMT-LIB requires at least two operands, even for a direct application.
#guard match readResults ["(declare-const x Int)", "(< x)", "(= x)", "(= x x)"] with
  | some [some (.ok _), some (.error _), some (.error _), some (.ok _)] => true
  | _ => false

#guard match readTerms [
    "(declare-datatypes ((Lst 0)) (((nil) (cons (head Int) (tail Lst)))))",
    "(forall ((Lst Int)) (forall ((x Lst)) (= x nil)))"] with
  | some [none, some _] => true
  | _ => false
#guard match readTerms [
    "(declare-sort U 0)", "(declare-const U Int)", "(declare-fun f (U) Bool)",
    "(forall ((U Int) (x U)) (f x))"] with
  | some [none, some _, some _, some _] => true
  | _ => false

-- Term position picks the constant or constructor, even if the sort came last.
#guard readTerms ["(declare-const A Int)", "(declare-sort A 0)", "A", "(declare-const a A)"] ==
  some [some (.UConst 1 (.UOp .Int)), none, some (.UConst 1 (.UOp .Int)), some (.UConst 2 (.USort 1))]
#guard match readTerms ["(declare-datatypes ((D 0) (E 0)) (((E) (x)) ((mk))))", "E"] with
  | some [none, some (.DtCons name _ 0)] => name == native_string_lit "D"
  | _ => false

-- Field sorts include both declared sorts and references to this very block.
#guard match readTerms ["(declare-sort U 0)", "(declare-const U Int)",
    "(declare-datatype D ((mk (f U)) (next (prev D))))", "mk"] with
  | some [none, some _, none, some (.DtCons _ (.cons _ (.sum (.cons (.USort 1) .unit)
      (.sum (.cons (.DatatypeTypeRef _) .unit) .null)) .nil) 0)] => true
  | _ => false

-- A datatype parameter shadows a signature sort of the same name.
#guard match readTerms ["(declare-datatype Box (par (Int) ((box (val Int)))))",
    "(box true)"] with
  | some [none, some (.Apply (.DtCons _ (.cons _ (.sum (.cons .Bool .unit) .null) .nil) 0) _)] => true
  | _ => false

-- A sort cannot hide a binder, nor can the binder's variables hide applied sorts.
#guard match readTerms ["(declare-sort forall 0)", "(forall ((x forall)) (= x x))"] with
  | some [none, some (.Apply (.Apply (.UOp .forall) _) _)] => true
  | _ => false
#guard readTerms [
    "(forall ((Array Int) (BitVec Int)) (forall ((a (Array Int Int)) (b (_ BitVec 4))) true))"] ==
  (assumptions "(define A () (Array Int Int)) (define B () (_ BitVec 4))
      (assume @p0 (forall ((Array Int) (BitVec Int)) (forall ((a A) (b B)) true)))").map (·.map some)
#guard readTerms ["(declare-sort P 1)", "(define P ((x Int)) x)", "(declare-const p (P Int))",
    "(P 1)"] == some [none, none, some (.UConst 1 (.USort 2)), some (.Numeral 1)]
-- A macro can still abbreviate a sort where there is no competing sort.
#guard readTerms ["(define Table ((X Type)) (Array X X))", "(declare-const t (Table Int))"] ==
  some [none, some (.UConst 1 (.Apply (.Apply (.UOp .Array) (.UOp .Int)) (.UOp .Int)))]
-- A macro's sort argument is in scope in a binder type and in an ascription.
#guard match readTerms ["(define allEq ((T Type) (a T)) (forall ((x T)) (= x a)))",
    "(allEq Int 3)", "(forall ((x Int)) (= x 3))"] with
  | some [none, some t, some expected] => t == expected
  | _ => false
#guard match readTerms ["(declare-sort T 0)",
    "(define allEq ((T Type) (a T)) (forall ((x T)) (= x a)))",
    "(allEq Int 3)", "(forall ((x Int)) (= x 3))", "(declare-const y T)"] with
  | some [none, none, some t, some expected, some (.UConst 1 (.USort 1))] => t == expected
  | _ => false
#guard readTerms ["(define emp ((T Type)) (as set.empty (Set T)))", "(emp Int)"] ==
  some [none, some (.UOp1 .set_empty (.Apply (.UOp .Set) (.UOp .Int)))]
-- A term argument leaves a declared sort of the parameter's name visible.
#guard readTerms ["(declare-sort T 0)", "(define emp ((T Int)) (as set.empty (Set T)))",
    "(emp 4)"] ==
  some [none, none, some (.UOp1 .set_empty (.Apply (.UOp .Set) (.USort 1)))]
-- A term binding in the body must not shadow the sort parameter.
#guard match readTerms ["(define f ((T Type)) (forall ((T Int) (x T)) (= x x)))",
    "(f Bool)", "(forall ((T Int) (x Bool)) (= x x))"] with
  | some [none, some t, some expected] => t == expected
  | _ => false

-- A nullary definition can abbreviate a sort even when its body also names
-- a constant. The two namespaces are independent of declaration order.
#guard readTerms ["(declare-const U Int)", "(declare-sort U 0)", "(define MyU () U)",
    "(declare-const z MyU)", "MyU"] ==
  some [some (.UConst 1 (.UOp .Int)), none, none, some (.UConst 2 (.USort 1)),
    some (.UConst 1 (.UOp .Int))]
#guard readTerms ["(declare-sort U 0)", "(declare-const U Int)", "(define AU () (Array U U))",
    "(declare-const a AU)"] ==
  some [none, some (.UConst 1 (.UOp .Int)), none,
    some (.UConst 2 (.Apply (.Apply (.UOp .Array) (.USort 1)) (.USort 1)))]
-- An ambiguous definition must not replace an existing sort of its own name.
#guard readTerms ["(declare-sort U 0)", "(declare-const U Int)", "(declare-sort V 0)",
    "(define V () U)", "V", "(declare-const v V)"] ==
  some [none, some (.UConst 1 (.UOp .Int)), none, none,
    some (.UConst 1 (.UOp .Int)), some (.UConst 2 (.USort 2))]
-- A failed sort reading leaves the term definition intact.
#guard match readTerms ["(declare-sort U 0)", "(declare-const U Int)", "(declare-const a Int)",
    "(define b () (+ a U))", "b", "(+ a U)"] with
  | some [none, some _, some _, none, some t, some expected] => t == expected
  | _ => false

#guard readTerms ["(declare-sort P 1)", "(let ((P 0)) (as set.empty (Set (P Int))))"] ==
  some [none, some (.UOp1 .set_empty (.Apply (.UOp .Set) (.USort 2)))]
#guard readTerms ["(declare-sort U 0)", "(declare-const U Int)",
    "(as set.empty (Set U))", "(let ((U 0)) (as set.empty (Set U)))"] ==
  some [none, some (.UConst 1 (.UOp .Int)), some (.UOp1 .set_empty (.Apply (.UOp .Set) (.USort 1))),
    some (.UOp1 .set_empty (.Apply (.UOp .Set) (.USort 1)))]

-- An undetermined constructor is an error of the term, even inside an application.
#guard match readResults [
    "(declare-datatypes ((L 1)) ((par (X) ((nil) (cons (hd X) (tl (L X)))))))",
    "nil", "(cons 1 nil)", "(as nil (L Int))", "(cons 1 (as nil (L Int)))"] with
  | some [none, some (.error e), some (.error e'), some (.ok n), some (.ok c)] =>
    e.contains "(as " && e'.contains "(as " && (n.value matches .DtCons ..) &&
      (c.value matches .Apply (.Apply (.DtCons ..) _) _)
  | _ => false

-- Substitution must leave references to the enclosing binder intact, even
-- when the use site already has a variable with the first fresh name.
#guard match readTerms ["(define f ((y Int)) (exists ((x Int)) (> x y)))",
    "(forall ((x Int)) (f x))", "(forall ((x Int)) (exists ((x!1 Int)) (> x!1 x)))"] with
  | some [none, some t, some expected] => t == expected
  | _ => false
#guard match readTerms ["(forall ((x Int) (x!1 Int)) (let ((y x)) (forall ((x Int)) (= x y))))",
    "(forall ((x Int) (x!1 Int)) (forall ((x!2 Int)) (= x!2 x)))"] with
  | some [some t, some expected] => t == expected
  | _ => false

-- Indexed constants go through the same literal builder as #x05 and "A".
#guard readTerms ["(_ bv5 8)", "(_ bv0 1)", "(_ char #x41)", "(_ char #x2ffff)"] ==
  some [some (.Binary 8 5), some (.Binary 1 0), some (.String [65]), some (.String [0x2ffff])]
-- An out-of-range literal is still an error if the unindexed name is bound.
#guard match readTerms ["(declare-fun bv8 (Int) Int)", "(declare-fun char (Int) Int)",
    "(_ bv8 3)", "(_ bv0 0)", "(_ char #x30000)", "(_ char #x000041)", "(bv8 3)"] with
  | some [some _, some _, none, none, none, none, some (.Apply (.UConst 1 _) (.Numeral 3))] => true
  | _ => false
#guard assumptions "(assume @p0 (_ bv5 8))" == none
#guard assumptions "(assume @p0 (_ char #x41))" == none

-- A builder's `wellTyped` refuses more readings than the types do: here a
-- partial application, which SMT-LIB does not have, so that `(I r)` applies the
-- unary `I`, although the binary one is declared last.
private def saturatedConfig : Logos.Parser.Config Id ParserHead ParserTerm CRule CCmd CCmdList :=
  { parserConfig with
    builder := { parserBuilder with
      wellTyped := some fun t => !(t.type.get matches .Apply (.Apply .FunType _) _) } }

#guard (readTerms (cfg := saturatedConfig) ["(declare-fun I (Int) Int)",
    "(declare-fun I (Int Int) Int)", "(declare-const r Int)", "(I r)"]).map (·.getLast?) ==
  some (some (some (.Apply (.UConst 1 (.Apply (.Apply .FunType (.UOp .Int)) (.UOp .Int)))
    (.UConst 3 (.UOp .Int)))))
#guard (readTerms ["(declare-fun I (Int) Int)",
    "(declare-fun I (Int Int) Int)", "(declare-const r Int)", "(I r)"]).map (·.getLast?) !=
  some (some (some (.Apply (.UConst 1 (.Apply (.Apply .FunType (.UOp .Int)) (.UOp .Int)))
    (.UConst 3 (.UOp .Int)))))

end Cpc.Parser.Tests
