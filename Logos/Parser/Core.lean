module

/-
A generic, table-driven parser for proofs in the s-expression (Eunoia/Ethos)
syntax produced by `cvc5 --dump-proofs --proof-format=cpc`.

The parser is a template.  Everything specific to a calculus is supplied by a
`Logos.Parser.Config`: its operators, as a table of data naming each
operator's head symbolically (`OpDecl`), its macros and its proof rules; and how
its terms are built (`Builder`), in a monad of the client's choosing.  So one
parser reads into whatever terms a client keeps: `Cpc.Parser` builds Logos's
own CPC terms, and another checker can build its own nodes, hash-consed into a
store it carries in the monad, from the same generated table.

The configuration for the calculus in this repository (`Cpc.Parser`) is
generated from the corresponding Eunoia signature, including its datatype
representation and predefined macros.
-/

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Logos.Sexp
import all Logos.Sexp

public section

namespace Logos.Parser

variable {m : Type → Type} {H T R C CL : Type}

/-!
## Operator declarations

The operator table of a calculus is data: each operator names its head with a
symbol of type `H`, which the calculus's `Builder` turns into a term.  Nothing in
the table is a term, so the same table serves every term representation.
-/

/-- The term a right-associative list built by an operator ends in (`Arity.rightAssocNil`). -/
inductive Nil (H : Type) where
  /--
  Eunoia's `eo::nil` of the operator, at the type of the list's first element
  (`Builder.nil`), which is how Eunoia indexes the nil of a `:right-assoc-nil`
  operator.
  -/
  | typed
  /-- A fixed term, the head `head` with no indices. -/
  | fixed (head : H)
deriving Inhabited, Repr, BEq

/--
How the explicit arguments of an operator are combined into a term.  These
correspond to the argument-list attributes of Eunoia's `declare-const`.
-/
inductive Arity (H : Type) where
  /-- The operator takes exactly `n` explicit arguments. -/
  | exact (n : Nat)
  /-- N-ary, left associative: `(f a b c)` denotes `((a f b) f c)`. -/
  | leftAssoc
  /-- N-ary, right associative: `(f a b c)` denotes `(a f (b f c))`. -/
  | rightAssoc
  /--
  N-ary, right associative with a nil terminator: `(f a b c)` denotes
  `(a f (b f (c f nil)))`.  The terminator is the operator's typed nil at the
  type of the first argument, or a fixed term (`Nil`).
  -/
  | rightAssocNil (nil : Nil H)
  /--
  Chainable: `(f a b c)` denotes the list of `[(f a b), (f b c)]` that the
  operator `conn` builds (usually an n-ary `and`), ending in `conn`'s typed nil.
  As in Ethos, a binary application is *not* wrapped, i.e. `(f a b)` denotes
  `(f a b)`. Only a direct Eunoia application can have a single argument
  (`parseApp`).
  -/
  | chainable (conn : H)
  /--
  Argument list: `(f a b c)` denotes `(f l)`, where `l` is the list of
  `[a, b, c]` that the operator `conn` builds, ending in `conn`'s typed nil.
  This corresponds to Eunoia's `:arg-list` attribute, whose argument names the
  n-ary operator `conn`.  The annotated operator is unary, and at least one
  argument must be gathered.
  -/
  | argList (conn : H)
deriving Inhabited, Repr, BEq

/--
The list of bound variables an operator with Eunoia's `:binder` attribute takes:
`(f ((x₁ T₁) … (xₙ Tₙ)) a …)` denotes `(f (cons x₁ (… (cons xₙ nil))) a …)`.
-/
structure BinderList (H : Type) where
  /-- The list constructor the binder's attribute names. -/
  cons : H
  /-- The end of the list: the constructor's nil at the type of the list. -/
  nil : H
deriving Inhabited, Repr, BEq

/--
The declaration of a single operator of the signature.

`indexArity` is the number of indices the operator takes, i.e. the `k` in
`(_ f i₁ … i_k)`; the builder turns `head` and those indices into the head term
(`Builder.head`).  A name may be declared more than once as long as the
overloads are distinguishable by their index/argument counts (e.g. unary `-`
versus n-ary `-`).
-/
structure OpDecl (H : Type) where
  name : String
  indexArity : Nat := 0
  arity : Arity H
  head : H
  /--
  For an operator with Eunoia's `:binder` attribute, the list its first argument
  may be written as: `(f ((x₁ T₁) … (xₙ Tₙ)) a …)` then denotes
  `(f l a …)`, where `l` is the list of the variables `Builder.var` makes, each
  bound in the arguments that follow.
  -/
  binder : Option (BinderList H) := none
deriving Inhabited, Repr

/--
Whether an arity admits the given number of explicit arguments.  Operators of a
fixed arity may be under-applied, since terms are curried and producers do print
partially applied operators (e.g. `(_ extract 3 0)` as the argument of `cong`).
-/
def Arity.admits : Arity H → Nat → Bool
  | .exact n, k => k ≤ n
  | .leftAssoc, k => k ≥ 2
  | .rightAssoc, k => k ≥ 2
  | .chainable _, k => k ≥ 2
  | .argList _, k => k > 0
  | .rightAssocNil _, _ => true

/-!
## Literals

Lexing literals is the same for every calculus, so it happens here; a `Config`
only has to say how to turn a lexed literal into a term.
-/

/-- A literal, before it is mapped into the term language of a calculus. -/
inductive Literal where
  /-- An integer literal, e.g. `12` or `-12`. -/
  | numeral (n : Int)
  /-- A rational literal, e.g. `1/2` or `0.5`.  The denominator is positive. -/
  | rational (num den : Int)
  /--
  A string literal, as the code points of its characters: the enclosing quotes
  are removed, `""` unescaped to `"`, and the `\u` escapes of the SMT-LIB theory
  of strings decoded (`decodeEscapes`).  A character is a code point rather than
  a Lean `Char`, because SMT-LIB's alphabet includes the surrogates `0xd800` to
  `0xdfff`, which a `Char` cannot be.
  -/
  | string (codes : List Nat)
  /-- A bit-vector literal, e.g. `#b0110` or `#x1f`, of the given width and value. -/
  | binary (width : Nat) (value : Nat)
deriving Repr, BEq, Inhabited

namespace Literal

private def digitsToNat (base : Nat) (digitValue : Char → Option Nat) :
    List Char → Option Nat
  | [] => none
  | ds => ds.foldlM (fun acc c => do return base * acc + (← digitValue c)) 0

private def binDigit (c : Char) : Option Nat :=
  if c == '0' then some 0 else if c == '1' then some 1 else none

private def decDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else none

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Replace each `""` by a single `"`, as in the SMT-LIB string escape. -/
private def unescape : List Char → List Char
  | '"' :: '"' :: cs => '"' :: unescape cs
  | c :: cs => c :: unescape cs
  | [] => []

/--
The number of code points a string literal ranges over: `0` to `0x2FFFF`, as in
Ethos and cvc5.  A `\u` escape naming anything at or above this is not an escape.
-/
private def numCodePoints : Nat := 196608

/--
Read the digits of a braced `\u{d…}` escape, from the characters after the `{`:
one to five hex digits followed by `}`.  Returns the code point and how many
characters were read, including the closing brace.
-/
private def readBraced (acc digits : Nat) : List Char → Option (Nat × Nat)
  | '}' :: _ => if digits == 0 then none else some (acc, 1)
  | c :: cs => do
    let d ← hexDigit c
    if digits ≥ 5 then none
    else
      let (v, used) ← readBraced (16 * acc + d) (digits + 1) cs
      some (v, used + 1)
  | [] => none

/--
Read a `\u` escape, from the characters following the `u`: either `{d…}` with one
to five hex digits, or exactly four hex digits with no braces.  Returns the code
point and how many characters it is written with.
-/
private def readEscape : List Char → Option (Nat × Nat)
  | '{' :: cs => (readBraced 0 0 cs).map fun (v, used) => (v, used + 1)
  | d₃ :: d₂ :: d₁ :: d₀ :: _ => do
    let v₃ ← hexDigit d₃; let v₂ ← hexDigit d₂
    let v₁ ← hexDigit d₁; let v₀ ← hexDigit d₀
    some (((v₃ * 16 + v₂) * 16 + v₁) * 16 + v₀, 4)
  | _ => none

/--
Decode the `\u` escapes of a string literal.  These belong to the SMT-LIB
*theory* of strings rather than to its syntax: `"\u{a}"` denotes the
one-character string whose code point is `0xa`, not the six characters it is
written with.  cvc5 prints every non-printable character of a string this way,
so a literal read without decoding them denotes a different string than the one
the proof is about.

A sequence that is not a well-formed escape, or that names a code point at or
above `numCodePoints`, is not an escape and stands for the characters it is
written with, as in Ethos.  The result is a list of code points, so every escape
below `numCodePoints` is decoded, the surrogates `0xd800` to `0xdfff` included.
-/
private def decodeEscapes : List Char → List Nat
  | [] => []
  | '\\' :: 'u' :: cs =>
    match readEscape cs with
    | some (v, used) =>
      if v < numCodePoints then v :: decodeEscapes (cs.drop used)
      else '\\'.toNat :: 'u'.toNat :: decodeEscapes cs
    | none => '\\'.toNat :: 'u'.toNat :: decodeEscapes cs
  | c :: cs => c.toNat :: decodeEscapes cs
termination_by cs => cs.length
decreasing_by
  all_goals (try simp +arith [List.length_drop])
  all_goals omega

/-- Normalize a fraction so that its denominator is positive; fails on `0`. -/
private def mkRational (num den : Int) : Option Literal :=
  if den == 0 then none
  else if den < 0 then some (.rational (-num) (-den))
  else some (.rational num den)

/-- A decimal literal such as `1.5` or `-0.25`, as a fraction. -/
private def ofDecimal (s : String) : Option Literal := do
  let [intPart, fracPart] := s.splitOn "." | none
  if fracPart.isEmpty then none
  let sign := if intPart.startsWith "-" then -1 else 1
  let intPart := if intPart.startsWith "-" then (intPart.drop 1).toString else intPart
  let whole ← digitsToNat 10 decDigit intPart.toList
  let frac ← digitsToNat 10 decDigit fracPart.toList
  let scale := 10 ^ fracPart.length
  mkRational (sign * (Int.ofNat (whole * scale + frac))) (Int.ofNat scale)

/-- Lex an atom as a literal, if it is one. -/
def ofString (value : String) : Option Literal :=
  if value.startsWith "\"" && value.endsWith "\"" && value.length ≥ 2 then
    some (.string (decodeEscapes (unescape (value.drop 1).toString.toList.dropLast)))
  else if value.startsWith "#b" then
    let digits := (value.drop 2).toString.toList
    (digitsToNat 2 binDigit digits).map (.binary digits.length)
  else if value.startsWith "#x" then
    let digits := (value.drop 2).toString.toList
    (digitsToNat 16 hexDigit digits).map (.binary (4 * digits.length))
  else
    match value.splitOn "/" with
    | [num, den] => do mkRational (← num.toInt?) (← den.toInt?)
    | _ => match value.toInt? with
      | some n => some (.numeral n)
      | none => ofDecimal value

end Literal

/-!
## Building terms
-/

/--
An attribute of an annotated term `(! t :k₁ v₁ … :kₙ vₙ)`, which SMT-LIB allows
and a Eunoia proof does not (`Builder.annotate`): the terms of a `:pattern`, the
term of a `:no-pattern`, and for any other attribute its value as written, if it
has one.  The terms are read in the scope of `t`, so a pattern of a quantifier's
body sees the quantifier's variables.
-/
inductive Annotation (T : Type) where
  | pattern (ts : List T)
  | noPattern (t : T)
  | value (v : Sexp)
  | flag

def Annotation.map {T U : Type} (f : T → U) : Annotation T → Annotation U
  | .pattern ts => .pattern (ts.map f)
  | .noPattern t => .noPattern (f t)
  | .value v => .value v
  | .flag => .flag

/--
How a calculus builds its terms, in a monad `m` the client chooses.  A client
that keeps its terms in a store, hash-consed, carries the store in `m`; Logos's
own terms are built purely.

Applications are curried: `app f [a₁, …, aₙ]` is `(… (f a₁) … aₙ)`, and every
application the parser builds goes through `app`, so a client sees each one
exactly once, with its arguments already built.
-/
structure Builder (m : Type → Type) (H T : Type) where
  /--
  The term an operator head denotes, given its index terms (none for an
  unindexed operator); `none` if the head does not take those indices.
  -/
  head : H → List T → m (Option T)
  /--
  Eunoia's `eo::nil` of the operator `op`, at the type of `seed`, the first
  element of the list it ends; `none` for a list of no elements.
  -/
  nil : (op : T) → (seed : Option T) → m T
  /-- The curried application of `f` to one or more arguments. -/
  app : (f : T) → List T → m T
  /-- Interpret a literal (numeral, rational, string, bit-vector) as a term. -/
  literal : Literal → m (Option T)
  /--
  The sort of sorts, from which the type of a `declare-sort` is built.  It is
  not syntax: `Type` is an ordinary symbol name.
  -/
  type : m T
  /-- Whether a term is the sort of sorts, i.e. whether `declare-const` declares a sort. -/
  isType : T → Bool
  /--
  Whether the calculus can make sense of a term -- for a typed calculus, whether
  it has a type.  This is only used to choose between the several things a name
  may denote: SMT-LIB lets a symbol be declared more than once at different
  types, and lets a user symbol carry the name of one of the signature's own
  operators, so a name can be ambiguous and only its use decides.  `none` tells
  the candidates apart not at all, which leaves the most recent declaration
  winning, as it did when a name denoted only one thing.
  -/
  wellTyped : Option (T → m Bool) := none
  /--
  Whether a term may be the type of a symbol that `declare-const` or
  `declare-fun` declares, i.e. whether it is a sort (its own type is the sort
  of sorts), as Ethos requires.  `none` accepts every term.  When
  `Config.datatypeTerms` is set, the datatype elaboration layer replaces this
  field with its own check, so a value set here is not consulted.
  -/
  isSort : Option (T → m Bool) := none
  /-- The `n`-th uninterpreted sort. -/
  usort : Nat → m T
  /-- A parser-local sort constructor, identified by its sort ID and arity. -/
  sortConstructor : Option (Nat → Nat → m T) := none
  /--
  The `n`-th uninterpreted constant, of the given type, declared under the given
  name (in its canonical spelling, `canonicalAtom`).  The name is not part of
  Logos's terms, which number their constants; a client that names them can
  keep it.
  -/
  uconst : (name : String) → Nat → (type : T) → m T
  /--
  The variable a binder binds, of the given name and type: Eunoia's
  `(eo::var name type)`, which is the same term wherever the name and the type
  are.  `none` if the calculus has no binders.
  -/
  var : Option (String → T → m T) := none
  /--
  The term `(! t attrs)` denotes, for a client reading SMT-LIB text, which
  annotates terms, or why it does not read these attributes (an error of the
  term); `none` refuses annotations, as Ethos does in a proof, where `!` is not
  a symbol. Attributes do not introduce bindings in the parser.
  -/
  annotate : Option (T → List (String × Annotation T) → m (Except String T)) := none

/--
The builder `b`, in the monad `n`: each of its actions is lifted along `lift`,
which should be a monad morphism.  A client can extend a builder written in `Id`,
such as `Eo.parserBuilder`, with hooks of its own that keep a state.
-/
def Builder.hoist {n : Type → Type} (lift : {α : Type} → m α → n α) (b : Builder m H T) :
    Builder n H T where
  head h idxs := lift (b.head h idxs)
  nil op seed := lift (b.nil op seed)
  app f args := lift (b.app f args)
  literal l := lift (b.literal l)
  type := lift b.type
  isType := b.isType
  wellTyped := b.wellTyped.map fun f t => lift (f t)
  isSort := b.isSort.map fun f t => lift (f t)
  usort i := lift (b.usort i)
  sortConstructor := b.sortConstructor.map fun f i arity => lift (f i arity)
  uconst name i ty := lift (b.uconst name i ty)
  var := b.var.map fun f name ty => lift (f name ty)
  annotate := b.annotate.map fun f t attrs => lift (f t attrs)

section Build
variable [Monad m]

/-- `(t₁ op (t₂ op (… (tₙ op nil))))`. -/
@[specialize] def Builder.list (b : Builder m H T) (op nil : T) (ts : List T) : m T :=
  ts.foldrM (fun t acc => b.app op [t, acc]) nil

/-- The list of `ts` that the operator `conn` builds, ending in its typed nil. -/
@[specialize] def Builder.gather (b : Builder m H T) (conn : H) (ts : List T) : m (Option T) := do
  let some op ← b.head conn [] | return none
  some <$> b.list op (← b.nil op ts.head?) ts

/-- The variable list `vs` of a binder. -/
@[specialize] def Builder.binderList (b : Builder m H T) (spec : BinderList H) (vs : List T) :
    m (Option T) := do
  let some op ← b.head spec.cons [] | return none
  let some nil ← b.head spec.nil [] | return none
  some <$> b.list op nil vs

/-- `(t₁ op (t₂ op … tₙ))`, for `n ≥ 1`. -/
@[specialize] def Builder.rightAssoc (b : Builder m H T) (op : T) : T → List T → m T
  | t, [] => pure t
  | t, u :: us => do b.app op [t, ← b.rightAssoc op u us]

/-- The pairwise applications `[(op a b), (op b c), …]` of a chainable operator. -/
@[specialize] def Builder.chainSteps (b : Builder m H T) (op : T) : List T → m (List T)
  | a :: c :: rest => do return (← b.app op [a, c]) :: (← b.chainSteps op (c :: rest))
  | _ => pure []

/-- Combine the arguments of an operator, whose head term is `op`, according to its arity. -/
@[specialize] def mkOpApp (b : Builder m H T) (arity : Arity H) (op : T) (args : List T) :
    m (Option T) :=
  match arity with
  | .exact _ => if args.isEmpty then pure (some op) else some <$> b.app op args
  | .leftAssoc =>
    match args with
    | [] => pure none
    | t :: ts => some <$> ts.foldlM (fun acc u => b.app op [acc, u]) t
  | .rightAssoc =>
    match args with
    | [] => pure none
    | t :: ts => some <$> b.rightAssoc op t ts
  | .rightAssocNil nil => do
    let nilTerm ← match nil with
      | .typed => some <$> b.nil op args.head?
      | .fixed h => b.head h []
    let some nilTerm := nilTerm | return none
    some <$> b.list op nilTerm args
  | .chainable conn =>
    match args with
    | [] | [_] => pure none
    | [a, c] => some <$> b.app op [a, c]
    | args => do b.gather conn (← b.chainSteps op args)
  | .argList conn => do
    if args.isEmpty then return none
    let some l ← b.gather conn args | return none
    some <$> b.app op [l]

end Build

/--
What the proof commands of a calculus are built from.  `T` is the type of
terms, `R` of proof rules, `C` of commands and `CL` of command lists.
-/
structure Commands (T R C CL : Type) where
  /-- Interpret the name of a proof rule. -/
  rule : String → Option R
  assumePush : T → C
  /-- `step rule args premises`, where premises are offsets into the proof stack. -/
  step : R → List T → List Nat → C
  stepPop : R → List T → List Nat → C
  /--
  The command checking that the most recent step proved the given formula, which
  a step's stated conclusion becomes; `none` if the calculus has no such command,
  in which case a conclusion is read but not checked.
  -/
  checkProven : Option (T → C) := none
  cmdList : List C → CL

/-!
## Datatypes
-/

/-- A declaration block, with datatypes, constructors and fields in order. -/
abbrev DatatypeBlock (T N : Type) := List (N × List (List T))

/--
The term forms needed for datatype elaboration. Other terms remain opaque.
`indexed rebuild index` is an operator indexed by `index`, such as a tester
`(_ is c)`, which `rebuild` builds again at another index.
-/
inductive DatatypeTermView (m : Type → Type) (T N : Type) where
  | apply : T → T → DatatypeTermView m T N
  | ref : N → DatatypeTermView m T N
  | datatype : N → DatatypeBlock T N → DatatypeTermView m T N
  | constructorType : T → T → DatatypeTermView m T N
  | constructor : N → DatatypeBlock T N → Nat → DatatypeTermView m T N
  | selector : N → DatatypeBlock T N → Nat → Nat → DatatypeTermView m T N
  | indexed : (T → m T) → T → DatatypeTermView m T N
  | atom : T → DatatypeTermView m T N

/--
The connection between shared elaboration and a calculus's terms.  `view` and
`build` read and make one level of a term, in `m`, so a client whose terms live
in a store can look them up and intern them there.
-/
structure DatatypeTerms (m : Type → Type) (T : Type) where
  Name : Type
  nameBEq : BEq Name
  name : String → Name
  /-- Decompose the forms used by elaboration; leave other terms as atoms. -/
  view : T → m (DatatypeTermView m T Name)
  /-- Reconstruct a view, with `build (← view t) = t`. -/
  build : DatatypeTermView m T Name → m T
  typeOf : T → m T
  stuck : T

attribute [instance] DatatypeTerms.nameBEq

/-- A view, in the monad `n` (`DatatypeTerms.hoist`). -/
def DatatypeTermView.hoist {n : Type → Type} {T N : Type} (lift : {α : Type} → m α → n α) :
    DatatypeTermView m T N → DatatypeTermView n T N
  | .apply f a => .apply f a
  | .ref p => .ref p
  | .datatype s dd => .datatype s dd
  | .constructorType t u => .constructorType t u
  | .constructor s dd i => .constructor s dd i
  | .selector s dd i j => .selector s dd i j
  | .indexed rebuild index => .indexed (fun t => lift (rebuild t)) index
  | .atom t => .atom t

/--
The datatype terms `repr`, in the monad `n`, each action lifted along `lift`
(`Builder.hoist`).  An indexed view is built as its `rebuild` builds it at its
index, as `DatatypeTerms.build` has to build one for `build (← view t)` to be `t`.
-/
def DatatypeTerms.hoist {n : Type → Type} [Functor m] (lift : {α : Type} → m α → n α)
    (repr : DatatypeTerms m T) : DatatypeTerms n T where
  Name := repr.Name
  nameBEq := repr.nameBEq
  name := repr.name
  view t := lift (DatatypeTermView.hoist lift <$> repr.view t)
  build
    | .apply f a => lift (repr.build (.apply f a))
    | .ref p => lift (repr.build (.ref p))
    | .datatype s dd => lift (repr.build (.datatype s dd))
    | .constructorType t u => lift (repr.build (.constructorType t u))
    | .constructor s dd i => lift (repr.build (.constructor s dd i))
    | .selector s dd i j => lift (repr.build (.selector s dd i j))
    | .indexed rebuild index => rebuild index
    | .atom t => lift (repr.build (.atom t))
  typeOf t := lift (repr.typeOf t)
  stuck := repr.stuck

/-- A constructor of a datatype: its name and its selectors, with their argument types. -/
structure ConsSpec (T : Type) where
  name : String
  selectors : List (String × T)

/--
One datatype of a `declare-datatypes` block.  `arity` is its number of type
parameters, which may differ between the datatypes of a block; its
constructors' argument types write the parameters as `DatatypeOps.mkParam`.
-/
structure DatatypeSpec (T : Type) where
  name : String
  arity : Nat := 0
  constructors : List (ConsSpec T)

/-- Sort allocation and the datatype templates and instances of the current proof. -/
structure SortState (T : Type) where
  count : Nat := 0
  constructors : List (T × Nat) := []
  instances : List (T × T) := []
  /-- Datatype templates and counters for their declaration and instance identities. -/
  datatypes : List T := []
  datatypeCount : Nat := 0
  datatypeInstanceCount : Nat := 0
deriving Inhabited

/-- Elaboration allocates sorts and datatype instances, and may refuse a term with an error. -/
abbrev ElaborationM (m : Type → Type) (T : Type) := StateT (SortState T) (ExceptT String m)

/--
How a calculus represents the contents of a `declare-datatypes` block.

A calculus with parametric datatypes sets `mkParam`, and then binds each name of
a parametric block to a *generic* form, which `elaborate` and `ascribe` turn into
the instance a use means.  They only propose: a calculus that checks types
should give a generic form none, so that a use the parser could not elaborate is
refused rather than read.  See `docs/parser.md`.
-/
structure DatatypeOps (m : Type → Type) (T : Type) where
  /--
  A reference to a datatype of the block currently being declared.  Occurrences
  of the block's own datatypes in its constructors' argument types are parsed as
  such references, since the block is not yet built when they are read.  A
  datatype of non-zero arity is written applied to its arguments, and is read
  as the application of its reference to them.
  -/
  mkRef : String → m T
  /--
  The bindings (one per sort, constructor and selector) introduced by a block.
  The constructors of a datatype, and the selectors of a constructor, are in
  declaration order; the datatypes are in the order `productiveOrder` settled
  on, which need not be the one they were declared in.
  The action may register templates and allocate declaration identities.
  -/
  mkDecls : List (DatatypeSpec T) → ElaborationM m T (Option (List (String × T)))
  /--
  The `k`-th type parameter of the block being declared, as its constructors'
  argument types write it.  `none` if the calculus has no parametric datatypes,
  in which case a block of non-zero arity is refused.
  -/
  mkParam : Option (Nat → m T) := none
  /--
  Elaborate an application the parser has just built, of a head to at least one
  argument, each already elaborated: if its head is the generic form of a
  parametric datatype's sort, constructor or selector (or an operator indexed by
  one), return the application of the instance the arguments determine, and
  otherwise the term unchanged.  `none` leaves every application unchanged.
  -/
  elaborate : Option (T → ElaborationM m T T) := none
  /--
  `(as c S)`: the instance of a generic constructor that the sort `S` names,
  or the term `c` itself if it has type `S`. `none` ascribes nothing.
  -/
  ascribe : Option (T → T → ElaborationM m T (Option T)) := none
  /--
  Whether a term still contains a generic form that `elaborate` could not
  resolve. Such terms cannot leave the parser in a declaration, assumption,
  proof command or `readInputs` result.
  -/
  isGeneric : T → Bool := fun _ => false

/-!
## Configuration
-/

/--
A `define` that takes parameters.  Eunoia has no lambda, so such a definition is
a macro: its body is kept as an s-expression and read again wherever the defined
symbol is applied, with the parameters bound to the arguments given there.
-/
structure Macro where
  /-- The names of the parameters, in order; their declared types are unused. -/
  params : List String
  body : Sexp
  /--
  Which definition this is, as the key of its scope in `State.macroScopes`.
  The parser numbers every macro, the signature's included (`State.initial`),
  so a configuration leaves this at its default.
  -/
  id : Nat := 0

/--
Everything the parser needs to know about a particular calculus: its operator
table and macros, which are data, how its terms are built (`builder`), in the
monad `m`, and how its proof commands are (`commands`).

`H` is the type of operator heads, `T` of terms, `R` of proof rules, `C` of
commands and `CL` of command lists.
-/
structure Config (m : Type → Type) (H T R C CL : Type) where
  /-- The operators of the signature. -/
  ops : List (OpDecl H)
  /-- Macros provided by the signature. -/
  macros : List (String × Macro) := []
  builder : Builder m H T
  commands : Commands T R C CL
  /-- Datatype support; `none` if the calculus has no datatypes. -/
  datatypes : Option (DatatypeOps m T) := none
  /-- The term representation used for shared datatype elaboration. -/
  datatypeTerms : Option (DatatypeTerms m T) := none

/-!
## Parser state
-/


structure State (H T : Type) where
  /-- Uninterpreted sorts allocated while parsing and elaborating. -/
  sorts : SortState T := {}
  /-- Number of uninterpreted constants declared so far. -/
  ufCount : Nat := 0
  /-- Number of proof-stack entries pushed so far. -/
  stackHeight : Nat := 0
  /-- Heights of the currently open `assume-push` scopes, innermost first. -/
  pushHeights : List Nat := []
  /-- Position in the proof stack of each proof step, by name. -/
  idToPos : Std.HashMap String Nat := {}
  /--
  Terms bound by declarations, datatypes and `define`, by name, most recently
  bound first.  A name may be bound more than once: SMT-LIB allows a symbol to
  be declared at several types, and `resolve` picks between them.  The names a
  term binds are in `locals`, which come first.
  -/
  terms : Std.HashMap String (List T) := {}
  /--
  The sorts and constants declared by `declare-sort` (of arity `0`), `declare-const`
  and `declare-fun`, each with its name, most recent first.  Nothing removes one, so
  a declaration whose name is declared again is still here (`parseProofWithDeclarations`).
  -/
  declared : List (String × T) := []
  /-- Macros introduced by a `define` with parameters, by name. -/
  macros : Std.HashMap String Macro := {}
  /--
  The names bound in the current scope by a binder, a `let` or a macro
  parameter, with their terms. In a sort this holds only local
  sort bindings (`withSortBindings`). A local name hides a symbol, operator
  or macro of the same name in its namespace until the scope ends, whether
  or not the bound term is well typed (`State.bound`, `State.macro?`).

  The locals are kept apart from `terms` so that a scope saves and restores
  them alone (`withScope`): `terms` holds every declaration of the input, and
  saving it would make the first binding of each scope copy it.
  -/
  locals : Std.HashMap String T := {}
  /--
  The current macro's parameters bound to sorts in `readInputs`. A binder or
  `let` in the body may reuse their names in `locals` without hiding the sorts.
  -/
  sortParams : Std.HashMap String T := {}
  /--
  The variable names in use by enclosing binders. `readInputs` keeps them
  distinct, even across a macro expansion that replaces `locals`. In Ethos
  the name and type alone determine the variable, so this is `none`.
  -/
  binderNames : Option (Std.HashSet String) := none
  /--
  The scope each macro was defined in, by its `Macro.id`: the symbols and the
  macros then visible.  Its body is read in that scope, as SMT-LIB's `define-fun`
  and Ethos read it, and not in the scope of the use site.  The key is the
  definition and not its name, since clients reading SMT-LIB may define a name
  in different namespaces, and each definition keeps its own scope.
  A macro of the signature sees the signature's macros before
  it, and no symbol of the proof.
  -/
  macroScopes : Std.HashMap Nat (Std.HashMap String (List T) × Std.HashMap String Macro) := {}
  /-- The number of macros defined so far, the signature's included. -/
  macroCount : Nat := 0
  /-- The operators of the signature, indexed by name. -/
  ops : Std.HashMap String (List (OpDecl H)) := {}
  /--
  The parametric datatypes declared so far, by name, with their arity; used to
  refuse a block that nests one of its own datatypes inside one of them.
  -/
  parametricSorts : Std.HashMap String Nat := {}
  /--
  Whether `let` is syntax, as in SMT-LIB, rather than an ordinary symbol.  It is
  set while a reference input is read (`parseReferenceCommands`), as Ethos
  lexes `let` in a reference file and not in a proof, and by a client reading
  SMT-LIB text (`readInputs`).
  -/
  lexLet : Bool := false
  /-- Whether to read SMT-LIB's indexed bit-vector and string constants. -/
  lexIndexedLiterals : Bool := false
  /-- Eunoia allows a direct unary chain, while SMT-LIB requires two operands. -/
  allowUnaryChain : Bool := true
  /--
  Whether sorts have a namespace of their own, as in SMT-LIB: a name where a
  sort is expected (`parseSort`) means a sort, which a term of the same name,
  such as a bound variable, does not hide.  Set by a client reading SMT-LIB text
  (`readInputs`); Ethos has one namespace, in a reference file too.
  -/
  sortsApart : Bool := false
  /-- Whether a sort is being read (`parseSort`). -/
  inSort : Bool := false

/--
The terms `name` denotes as a symbol: its bound term if a binder, a `let` or a
macro parameter binds it (`State.locals`), else its declarations.
-/
def State.bound (s : State H T) (name : String) : List T :=
  match s.locals[name]? with
  | some t => [t]
  | none => s.terms.getD name []

/-- The macro `name` denotes, unless a binder, a `let` or a macro parameter hides it. -/
def State.macro? (s : State H T) (name : String) : Option Macro :=
  if s.locals.contains name then none else s.macros[name]?

/--
The parser's monad: its state and its errors, over the client's monad `m`, in
which terms are built.  For Logos's own terms `m` is `Id`.
-/
abbrev ParserM (m : Type → Type) (H T : Type) := StateT (State H T) (ExceptT String m)

def State.ofOps (ops : List (OpDecl H)) : State H T :=
  { ops := ops.foldl (fun m d => m.insert d.name (m.getD d.name [] ++ [d])) {} }

/--
The state a proof is read from: the signature's operators and macros.  Each
macro of the signature is numbered, and its scope is the signature's macros
before it, so a signature macro cannot refer to itself or to a later one, and
expansion terminates as it does for the proof's own `define`s.
-/
def State.initial (ops : List (OpDecl H)) (macros : List (String × Macro)) : State H T :=
  let (macros, scopes, count) := macros.foldl
    (fun (ms, scopes, n) (name, m) =>
      (ms.insert name { m with id := n + 1 }, scopes.insert (n + 1) ({}, ms), n + 1))
    (({} : Std.HashMap String Macro), ({} : Std.HashMap Nat _), 0)
  { State.ofOps ops with macros, macroScopes := scopes, macroCount := count }

section Parse
variable [Monad m]

instance {α : Type} : Inhabited (ParserM m H T α) := ⟨throw "Error: unreachable"⟩

/-- Run elaboration with the sort table of the current proof. -/
@[specialize] def runElaboration {A : Type} (action : ElaborationM m T A) : ParserM m H T A := do
  let (a, sorts) ← action.run (← get).sorts
  modify fun s => { s with sorts }
  return a

/--
The words Ethos's lexer reads as syntax rather than as symbols.  A quoted symbol
spelling one of them keeps its bars (`canonicalAtom`), so `|Bool|` is a symbol
of its own and not the sort `Bool`.  Every other word is an ordinary symbol to
the lexer, so `|forall|` and `forall` are the same symbol, as are `|as|` and
`as`.

`let` is syntax in a reference input only (`State.lexLet`): in a proof, Ethos
reads `let` and `|let|` as one ordinary symbol.  That symbol is spelled `|let|`
in both, so that a proof refers to the `|let|` a reference declares by either
spelling (`canonicalAtom`).
-/
def keywords : List String := ["!", "Bool", "par", "let"]

/-- Whether `c` may occur in an SMT-LIB simple symbol: a letter, a digit or one of
`~!@$%^&*_-+=<>.?/`. -/
def isSimpleSymbolChar (c : Char) : Bool :=
  c.isAlphanum || match c with
    | '~' | '!' | '@' | '$' | '%' | '^' | '&' | '*' | '_' | '-' | '+' | '=' | '<' | '>'
    | '.' | '?' | '/' => true
    | _ => false

/-- The characters that `allFrom` tests for. -/
private inductive CharClass where
  /-- `isSimpleSymbolChar` -/
  | symbol
  /-- a digit, `.` or `/` -/
  | numeral
  /-- printable ASCII, codes 32 to 126 -/
  | printable

private def CharClass.has : CharClass → Char → Bool
  | .symbol, c => isSimpleSymbolChar c
  | .numeral, c => c.isDigit || c == '.' || c == '/'
  | .printable, c => 32 ≤ c.toNat && c.toNat ≤ 126

/--
Whether every character of `a` from the byte position `i` on is of the class
`k`.  (Every atom read is checked: this makes no list of its characters.)
-/
private def allFrom (a : String) (k : CharClass) (i : String.Pos.Raw) : Bool :=
  if i.byteIdx < a.utf8ByteSize then
    k.has (String.Pos.Raw.get a i) && allFrom a k (String.Pos.Raw.next a i)
  else true
termination_by a.utf8ByteSize - i.byteIdx
decreasing_by
  have := String.Pos.Raw.byteIdx_lt_byteIdx_next a i
  omega

/-- `isSymbolText` of the characters of `a` from the byte position `i` on. -/
private def isSymbolTextFrom (a : String) (i : String.Pos.Raw) : Bool :=
  i.byteIdx < a.utf8ByteSize && !(String.Pos.Raw.get a i).isDigit &&
    allFrom a .symbol i

/--
Whether `a` is lexed by Ethos as one symbol: a simple symbol, which does not
start with a digit.  Following SMT-LIB, `:` is not a symbol character in a proof
or a reference input (since cvc5/ethos#315; only a signature has the Eunoia
builtins such as `eo::define`).  Literals such as `-5` are symbols by this
definition, and are told apart by `Literal.ofString`.
-/
def isSymbolText (a : String) : Bool := isSymbolTextFrom a 0

/--
The canonical spelling of an atom.  In SMT-LIB `|x|` and `x` are the same symbol,
so a quoted symbol whose text could be written without bars -- a symbol that is
neither a literal nor a keyword (`keywords`) -- loses them.  Any other quoted
symbol, such as `|a b|`, `|5|` or `|par|`, keeps its bars: written without them
it would not be a symbol, or would be a different one.  `|let|` keeps its bars
too, and where `let` is not syntax (`lexLet` false, in a proof) a bare `let` is
the same symbol, so it is spelled `|let|` as well.  Every name is looked up and
bound in this spelling, so the two ways of writing a symbol cannot mean
different things, in a proof or in a reference input.
-/
def canonicalAtom (a : String) (lexLet : Bool := false) : String :=
  if a == "let" && !lexLet then "|let|"
  else if a.front == '|' && a.length ≥ 2 && a.endsWith "|" then
    let inner := String.ofList (a.toList.drop 1).dropLast
    let simple := isSymbolText inner && (Literal.ofString inner).isNone &&
      !keywords.contains inner
    if simple then inner else a
  else a

/-- Put every atom of an s-expression in its canonical spelling (`canonicalAtom`). -/
def canonicalSexp (lexLet : Bool := false) : Sexp → Sexp
  | .atom a => .atom (canonicalAtom a lexLet)
  | .expr ss => .expr (ss.map (canonicalSexp lexLet))

/--
Refuse an atom that Ethos refuses, so that a proof Ethos cannot read is not read
here either.

- A string literal may contain only printable ASCII characters, codes 32 to 126:
  a tab, a newline, any other control character or a non-ASCII character has to
  be written as an escape sequence such as `\u{9}`.  Ethos's lexer accepts more
  (codes 32 to 255 except 127, and tab, carriage return and newline), but its
  term parser then refuses the rest: a code below 32 in `ExprParser::parseExpr`
  (since cvc5/ethos#309; before it, such a character was silently dropped) and
  a byte above 127, as every byte of a non-ASCII character is, in
  `ExprParser::unescapeString`.
- A quoted symbol may contain any character except a backslash, `DEL` and the
  control characters other than tab, carriage return and newline.  Non-ASCII
  characters are allowed.
- A keyword is `:` followed by a symbol (`isSymbolText`).
- `#b` and `#x` are followed by at least one binary or hexadecimal digit.
- An atom starting with a digit is a numeral, a decimal or a rational.
- Any other atom is a symbol (`isSymbolText`).  A backslash or a non-ASCII
  character, say, may occur only in a quoted symbol, as may `:`, so a Eunoia
  builtin such as `eo::add` is refused, as in Ethos.
-/
def checkAtom (a : String) : Except String Unit := do
  -- (the commonest atoms, symbols, keywords, numerals and string literals, are
  -- checked without making the list of their characters)
  if a.isEmpty then throw "Error: empty atom"
  let c := a.front
  let notSymbol (_ : Unit) : Except String Unit :=
    throw s!"Error: {a} is not a symbol; a symbol with other characters has to \
              be quoted, as in |{a}|"
  if c == ':' then
    if !isSymbolTextFrom a ⟨1⟩ then throw s!"Error: {a} is not a keyword"
  else if c.isDigit then
    if (Literal.ofString a).isNone || !allFrom a .numeral 0 then
      throw s!"Error: {a} is not a numeral, a decimal or a rational"
  else if c == '"' then
    if !allFrom a .printable 0 then
      let c := (a.toList.find? (!CharClass.printable.has ·)).getD c
      throw s!"Error: the string literal {a} contains the character with code \
                {c.toNat}, which has to be written as an escape sequence such \
                as \\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"
  else if c == '|' then
    let bad (c : Char) : Bool :=
      c == '\\' || c.toNat == 127 || (c.toNat < 32 && !"\t\r\n".contains c)
    if let some c := (a.toList.drop 1).dropLast.find? bad then
      throw s!"Error: the quoted symbol {a} contains the character with code \
                {c.toNat}, which a quoted symbol may not contain"
  else if c == '#' then
    match a.toList with
    | '#' :: 'b' :: ds@(_ :: _) =>
      if !ds.all (fun c => c == '0' || c == '1') then throw s!"Error: {a} is not a binary literal"
    | '#' :: 'x' :: ds@(_ :: _) =>
      if !ds.all Char.isHexDigit then throw s!"Error: {a} is not a hexadecimal literal"
    | _ => notSymbol ()
  else if c == 'e' && a.startsWith "eo::" then
    throw s!"Error: {a} is not a symbol; as in Ethos, the Eunoia builtin symbols \
              (eo::) are not supported in proofs or reference files"
  else if !isSymbolText a then notSymbol ()

/-- Refuse an s-expression containing an atom Ethos's lexer refuses (`checkAtom`). -/
def checkSexp : Sexp → Except String Unit
  | .atom a => checkAtom a
  | .expr ss => ss.attach.forM fun ⟨s, _⟩ => checkSexp s

/--
Run `action` and put back the symbols, macros and local names in scope
afterwards, whether or not it fails: a binder, a `let` or a macro expansion binds
names for its extent only.

Only a macro expansion replaces `terms` and `macros`, with those of the macro's
scope; a binding inside the scope adds to `locals` alone, so keeping `terms`
here does not make it copy the declarations (`State.locals`).
-/
def withScope {A : Type} (action : ParserM m H T A) : ParserM m H T A := do
  let s ← get
  let (terms, macros, locals, sortParams, binderNames) :=
    (s.terms, s.macros, s.locals, s.sortParams, s.binderNames)
  let restore : ParserM m H T Unit := modify fun s =>
    { s with terms, macros, locals, sortParams, binderNames }
  try
    let a ← action
    restore
    return a
  catch e =>
    restore
    throw e

/--
Bind `name` to `t` in the current scope, as a binder or a `let` does
(`State.locals`): until the scope ends (`withScope`), `name`
denotes `t` only, and an operator or a macro of that name is hidden.
-/
def bindLocal (name : String) (t : T) : ParserM m H T Unit :=
  modify fun s => { s with locals := s.locals.insert name t }

/--
Choose the name passed to `Builder.var`. A variable in a substituted `let`
value or macro argument can come from any enclosing binder. Give a binder
that reuses its name a fresh one, keeping the source name for lookup.
-/
private def binderName (name : String) : ParserM m H T String := do
  let some names := (← get).binderNames | return name
  -- Among the original name and `names.size` distinct suffixes one is free.
  let mut fresh := name
  for i in [:names.size] do
    if !names.contains fresh then break
    fresh := s!"{name}!{i + 1}"
  modify fun s => { s with binderNames := some (names.insert fresh) }
  return fresh

/--
Parse a name that a declaration, a datatype, a `define`, a binder or a proof
command (`assume`, `assume-push`, `step`, `step-pop`) introduces.
As in Ethos it has to be a symbol: a literal, a keyword or a string literal is
refused.  A bound name is looked up before a literal is (`parseTermCore`), so
declaring `5` or `#b1` would otherwise silently change what that literal means.
A keyword of Ethos's lexer (`keywords`), such as `par`, is not a symbol
either, unless it is quoted.
-/
def parseSymbol : Sexp → ParserM m H T String
  | .atom a => do
    if (Literal.ofString a).isSome || a.startsWith ":" || a.startsWith "\"" ||
        keywords.contains a then
      throw s!"Error: expected a symbol, got {a}"
    else return a
  | s => throw s!"Error: expected a symbol, got {s}"

/-- Record a proof step named `id` at the top of the proof stack. -/
def registerStep (id : String) : ParserM m H T Unit :=
  modify fun s =>
    { s with idToPos := s.idToPos.insert id s.stackHeight, stackHeight := s.stackHeight + 1 }

/-- Record an `assume-push` step and open a scope at the current height. -/
def registerAssumePush (id : String) : ParserM m H T Unit :=
  modify fun s =>
    { s with
      idToPos := s.idToPos.insert id s.stackHeight,
      stackHeight := s.stackHeight + 1,
      pushHeights := s.stackHeight :: s.pushHeights }

/-- Record a `step-pop` step, closing the innermost open scope. -/
def registerStepPop (id : String) : ParserM m H T Unit := do
  let s ← get
  let pushPos :: pushRest := s.pushHeights | throw "Error: step-pop without matching assume-push"
  modify fun s =>
    { s with
      idToPos := s.idToPos.insert id pushPos,
      stackHeight := pushPos + 1,
      pushHeights := pushRest }

/-!
## Terms
-/

/-- The value of an SMT-LIB numeral: `0`, or digits not starting with `0`. -/
def numeralValue? (a : String) : Option Nat :=
  if a.isEmpty || !a.all Char.isDigit || (a.length > 1 && a.startsWith "0") then none
  else a.toNat?

/--
Read `(_ bvN w)` or `(_ char #xN)`. A value outside the literal's range is
an error even if the name could also head an ordinary application.
-/
private def indexedLiteral? (name : String) (idxs : List Sexp) :
    ParserM m H T (Option Literal) := do
  let [.atom idx] := idxs | return none
  if name == "char" then
    if idx.startsWith "#x" && idx.length ≤ 7 then
      if let some (.binary _ n) := Literal.ofString idx then
        if n < Literal.numCodePoints then return some (.string [n])
    throw "Error: char expects one to five hexadecimal digits in the range #x0 to #x2FFFF"
  unless name.startsWith "bv" do return none
  let some n := numeralValue? (name.drop 2).toString | return none
  let some w := numeralValue? idx | throw "Error: expected a bit-vector width"
  -- Test that the value fits without computing 2^w for a large width.
  if w == 0 then throw "Error: a bit-vector width must be positive"
  if n.log2 ≥ w then throw s!"Error: {n} does not fit in {w} bits"
  return some (.binary w n)

/-- A bare operator denotes its head, preferring a nullary overload. -/
private def bareOp (decls : List (OpDecl H)) : Option (OpDecl H) :=
  let decls := decls.filter (·.indexArity == 0)
  decls.find? (·.arity matches .exact 0) <|> decls.head?

/-- Select the overload of an operator matching the given index and argument counts. -/
def resolveOp (decls : List (OpDecl H)) (numIndices numArgs : Nat) : Option (OpDecl H) :=
  let decls := decls.filter (·.indexArity == numIndices)
  -- An exact-arity overload always wins, so that e.g. `(- x)` is unary negation
  -- even though `-` is also declared as an n-ary operator.
  let isExact (d : OpDecl H) : Bool := match d.arity with
    | .exact n => n == numArgs
    | _ => false
  match decls.find? isExact with
  | some d => some d
  | none => decls.find? (·.arity.admits numArgs)

/--
Select an indexed operator written in Eunoia's flat form, `(f i₁ … iₖ a₁ … aₙ)`.
The indices are part of the ordinary argument list in that syntax.  Prefer an
exactly saturated overload, as `resolveOp` does for explicit indexed syntax.
-/
def resolveFlatOp (decls : List (OpDecl H)) (numArgs : Nat) : Option (OpDecl H) :=
  let decls := decls.filter fun d =>
    d.indexArity > 0 && d.indexArity ≤ numArgs &&
      d.arity.admits (numArgs - d.indexArity)
  let isExact (d : OpDecl H) : Bool := match d.arity with
    | .exact n => n == numArgs - d.indexArity
    | _ => false
  match decls.find? isExact with
  | some d => some d
  | none => decls.head?

/--
Choose between the terms a name may denote, given in order of preference: the
first the calculus finds well typed, or the first outright when none is or when
there is nothing to choose.  A name that denotes just one term is returned
untouched, so a partial application -- which a calculus need not give a type --
is only ever rejected here when there was an alternative to it.
-/
@[specialize] def resolve (cfg : Config m H T R C CL) : List T → ParserM m H T (Option T)
  | [] => pure none
  | [t] => pure (some t)
  | ts => do
    if let some wellTyped := cfg.builder.wellTyped then
      for t in ts do
        if ← wellTyped t then return some t
    return ts.head?

/-- Hand an application the parser has just built to the calculus to elaborate. -/
@[specialize] def elaborateApp (cfg : Config m H T R C CL) (t : T) : ParserM m H T T :=
  match cfg.datatypes with
  | some { elaborate := some e, .. } => runElaboration (e t)
  | _ => pure t

/-- Check for unresolved datatype parameters before returning or discarding a term. -/
def checkResolved (cfg : Config m H T R C CL) (t : T) : ParserM m H T T := do
  if let some d := cfg.datatypes then
    if d.isGeneric t then
      throw "Error: could not determine the parameters of a generic term. \
             Use (as constructor Sort) to specify a constructor's datatype."
  return t

/--
In Eunoia a direct unary chain `(f a)` has no pairwise comparisons. Check
`a` before returning the connector's nil, which carries no trace of it.
-/
private def unaryChain (cfg : Config m H T R C CL) (decls : List (OpDecl H)) (args : List T) :
    ParserM m H T (Option T) := do
  let [arg] := args | return none
  unless (← get).allowUnaryChain do return none
  for d in decls do
    if let (0, .chainable conn) := (d.indexArity, d.arity) then
      let _ ← checkResolved cfg arg
      return ← cfg.builder.gather conn []
  return none

/--
Apply `head` to `args` and hand the result to the calculus to elaborate
(`DatatypeOps.elaborate`), which is how a use of a parametric datatype's generic
constructor, selector or sort becomes the instance it means.  Every application
the parser builds goes through here.
-/
@[specialize] def applyArgs (cfg : Config m H T R C CL) (head : T) (args : List T) :
    ParserM m H T T := do
  if args.isEmpty then return head
  elaborateApp cfg (← cfg.builder.app head args)

/--
Pick the declarations in the namespace being read, before applying any
arguments. In term position we still allow an unambiguous sort, as in a
definition of a sort alias. A term wins over a sort in either declaration order.
-/
private def declarations (cfg : Config m H T R C CL) (name : String) (hasOp : Bool) :
    ParserM m H T (List T) := do
  let s ← get
  let ts := s.terms.getD name []
  if !s.sortsApart || ts.isEmpty then return ts
  let some isSort := cfg.builder.isSort | return ts
  if s.inSort then return ← (ts.filterM isSort : m _)
  if !hasOp && ts.tail.isEmpty then return ts
  let terms ← (ts.filterM (fun t => do return !(← isSort t)) : m _)
  return if !hasOp && terms.isEmpty then ts else terms

/--
Enter the sort namespace, keeping the macro's sort parameters. A datatype
block introduces references and parameters here, which are local sorts even
though they have no type yet. In Ethos they are ordinary bindings in the
single namespace.
-/
private def withSortBindings {A : Type} (bindings : List (String × T))
    (action : ParserM m H T A) : ParserM m H T A := do
  let st ← get
  if st.sortsApart then
    let locals := if st.inSort then st.locals else st.sortParams
    set { st with inSort := true, locals := bindings.foldl (fun m (n, t) => m.insert n t) locals }
  else
    set { st with terms := bindings.foldl (fun m (n, t) => m.insert n [t]) st.terms }
  let result ← action
  modify fun s => { s with inSort := st.inSort, locals := st.locals, terms := st.terms }
  return result

/--
A macro can abbreviate a sort, but a term macro must not hide a signature
sort or a declared sort constructor.
-/
private def appMacro? (cfg : Config m H T R C CL) (name : String) : ParserM m H T (Option Macro) := do
  let s ← get
  let some mac := s.macro? name | return none
  if s.inSort then
    if s.ops.contains name then return none
    if !(← declarations cfg name false).isEmpty then return none
  return some mac

/--
The list constructor of `name`, if `name` is a binder here: a signature operator
declared with `:binder`, and not a symbol the proof binds or a macro, either of
which would shadow it.
-/
def binderOf (cfg : Config m H T R C CL) (name : String) :
    ParserM m H T (Option (BinderList H)) := do
  let s ← get
  let some spec := (s.ops.getD name []).findSome? (·.binder) | return none
  if s.locals.contains name || (s.macro? name).isSome then return none
  if !(← declarations cfg name true).isEmpty then return none
  return some spec

/-- Build an already-resolved operator application. -/
def buildOpApp (cfg : Config m H T R C CL) (name : String) (d : OpDecl H)
    (idxs args : List T) : ParserM m H T T := do
  let some head ← cfg.builder.head d.head idxs
    | throw s!"Error: bad indices for operator {name}"
  let some t ← (mkOpApp cfg.builder d.arity head args : m (Option T))
    | throw s!"Error: wrong number of arguments ({args.length}) for operator {name}"
  -- An operator indexed by a generic constructor or selector, such as a tester
  -- `((_ is cons) l)`, takes its instance from the arguments.
  if args.isEmpty then return t
  elaborateApp cfg t

/-- Read an atom as a term: what its name denotes, or else a literal. -/
def parseAtom (cfg : Config m H T R C CL) (a : String) : ParserM m H T T := do
  if let some t := (← get).locals[a]? then return t
  let decl := bareOp ((← get).ops.getD a [])
  let opCand : Option T ← match decl with
    | some d => cfg.builder.head d.head []
    | none => pure none
  let bound ← declarations cfg a opCand.isSome
  if opCand.isNone && decl.isSome && bound.isEmpty then
    throw s!"Error: could not build operator {a}"
  if let some t ← resolve cfg (bound ++ opCand.toList) then
    return t
  if let some lit := Literal.ofString a then
    if let some t ← cfg.builder.literal lit then
      return t
  if let some mac := (← get).macro? a then
    throw s!"Error: {a} takes {mac.params.length} arguments and cannot be used unapplied"
  if a == "let" && (← get).lexLet then
    throw "Error: let is applied to a list of bindings and a body, as in \
           (let ((x t)) body)"
  if a == "|let|" && !(← get).lexLet then
    throw "Error: unknown identifier let; as in Ethos, let is not supported in \
           proofs, which share subterms with define instead"
  throw s!"Error: unknown identifier {a}"

/-- Whether `s` is the name of an attribute, a keyword such as `:pattern`. -/
private def isAttributeName : Sexp → Bool
  | .atom a => a.startsWith ":"
  | .expr _ => false

private def parseAttributeName : Sexp → ParserM m H T String
  | .atom k => do
    if !k.startsWith ":" then throw s!"Error: expected an attribute, got {k}"
    return k
  | s => throw s!"Error: expected an attribute, got {s}"

/--
Proves that a recursive call of the term reader reads a macro of a lower level,
or less of the input at the same level.
-/
local macro "parser_decreasing" : tactic => `(tactic| (
  simp_wf
  first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       first
         | omega
         | (try have := List.sizeOf_lt_of_mem (by assumption)
            try simp_all
            all_goals omega))))

mutual

/--
Parse a sort: where sorts have their own namespace (`State.sortsApart`), its
names are read as sorts.
-/
def parseSort (cfg : Config m H T R C CL) (level : Nat) (s : Sexp) : ParserM m H T T := do
  let st ← get
  if !st.sortsApart || st.inSort then return ← parseTerm cfg level s
  withSortBindings [] (parseTerm cfg level s)
termination_by (level, 4 * sizeOf s + 2)
decreasing_by all_goals parser_decreasing

/-- Parse a term, reporting the failing subterm on error. -/
def parseTerm (cfg : Config m H T R C CL) (level : Nat) (s : Sexp) : ParserM m H T T := do
  try
    parseTermCore cfg level s
  catch e =>
    throw s!"{e}\nError: failed to parse term {s}"
termination_by (level, 4 * sizeOf s + 1)
decreasing_by all_goals parser_decreasing

/--
When reading the head of a curried application marked by `_`, the outermost
application in `s` cannot be a unary chain. Its arguments are ordinary terms.
-/
def parseTermCore (cfg : Config m H T R C CL) (level : Nat) (s : Sexp) (curried : Bool := false) :
    ParserM m H T T :=
  match s with
  | .atom a => parseAtom cfg a
  | .expr [] => throw "Error: empty s-expression"
  | .expr [.atom "as", .atom name, ty] =>
    parseAs cfg level name ty
  | .expr (.atom "_" :: rest) =>
    parseUnderscoreExpr cfg level rest []
  | .expr (.atom name :: .expr (.expr var :: vars) :: rest) => do
    if let some spec ← binderOf cfg name then
      parseBinderApp cfg level name spec (.expr var :: vars) rest
    else
      parseList cfg level (.atom name) (.expr (.expr var :: vars) :: rest) curried
  | .expr (f :: args) => parseList cfg level f args curried
termination_by (level, 4 * sizeOf s)
decreasing_by all_goals parser_decreasing

/--
Parse `(f args …)`, where `f` is not `_` and does not bind variables here
(`parseTermCore`): an annotation, a `let` or an application.
-/
def parseList (cfg : Config m H T R C CL) (level : Nat) (f : Sexp) (args : List Sexp)
    (curried : Bool) : ParserM m H T T := do
  if let (.atom "!", some annotate) := (f, cfg.builder.annotate) then
    return ← parseAnnotated cfg level annotate args
  if (← get).lexLet then
    match f, args with
    | .atom "let", [.expr bindings, body] => return ← parseLet cfg level bindings body
    | .atom "let", _ =>
      throw "Error: let is applied to a list of bindings and a body, as in \
             (let ((x t)) body)"
    | _, _ => pure ()
  -- In a proof `let` is an ordinary symbol, so its binding list would be read as a term
  -- with a parenthesized head and refused with a confusing message.  A `let`
  -- the proof declares cannot be applied to a list of that shape either.
  if let (.atom "|let|", .expr (.expr _ :: _) :: _) := (f, args) then
    throw "Error: let is not supported in proofs, as in Ethos; share subterms \
           with define instead"
  let args ← args.attach.mapM fun ⟨a, _⟩ => parseTerm cfg level a
  match f with
  | .expr (.atom "_" :: rest) =>
    parseUnderscoreExpr cfg level rest args
  | .expr [.atom "as", .atom name, ty] =>
    return ← parseAs cfg level name ty args
  | .atom name => parseApp cfg level name [] args (direct := !curried)
  | _ =>
    -- Eunoia marks a curried application with `_`, so the head of an
    -- application is a name, an indexed symbol or a type ascription and
    -- nothing else.  Reading a parenthesized head as a curried application
    -- would accept files Ethos refuses to parse.
    throw s!"Error: expected a symbol, an indexed symbol or a type \
              ascription as the head of an application, got {f}"
termination_by (level, 4 * (sizeOf f + sizeOf args) + 2)
decreasing_by all_goals parser_decreasing

/--
Parse the arguments `t :k₁ v₁ … :kₙ vₙ` of an annotation `(! t …)`, for a
calculus that reads them (`Builder.annotate`).  The value of `:pattern` and
`:no-pattern` is read as terms, in the current scope, and any other value is
kept as written; an attribute need not have a value.
-/
def parseAnnotated (cfg : Config m H T R C CL) (level : Nat)
    (annotate : T → List (String × Annotation T) → m (Except String T)) (args : List Sexp) :
    ParserM m H T T := do
  let t :: attrs := args | throw "Error: expected a term after !"
  let t ← parseTerm cfg level t
  match ← annotate t (← parseAttributes cfg level attrs) with
  | .ok t => return t
  | .error e => throw e
termination_by (level, 4 * sizeOf args + 1)
decreasing_by all_goals parser_decreasing

/-- Parse the attributes `:k₁ v₁ … :kₙ vₙ` of an annotation (`parseAnnotated`). -/
def parseAttributes (cfg : Config m H T R C CL) (level : Nat) :
    List Sexp → ParserM m H T (List (String × Annotation T))
  | [] => pure []
  | [k] => return [(← parseAttributeName k, .flag)]
  | k :: v :: rest => do
    let k ← parseAttributeName k
    if isAttributeName v then
      return (k, .flag) :: (← parseAttributes cfg level (v :: rest))
    let a ← parseAttributeValue cfg level k v
    return (k, a) :: (← parseAttributes cfg level rest)
termination_by attrs => (level, 4 * sizeOf attrs)
decreasing_by all_goals parser_decreasing

/-- Parse the value `v` of the attribute `k` of an annotation (`parseAnnotated`). -/
def parseAttributeValue (cfg : Config m H T R C CL) (level : Nat) (k : String) (v : Sexp) :
    ParserM m H T (Annotation T) :=
  match v with
  | .atom a =>
    if k == ":no-pattern" then return .noPattern (← parseTerm cfg level (.atom a))
    else return .value (.atom a)
  | .expr ts =>
    if k == ":pattern" then
      return .pattern (← ts.attach.mapM fun ⟨t, _⟩ => parseTerm cfg level t)
    else if k == ":no-pattern" then return .noPattern (← parseTerm cfg level (.expr ts))
    else return .value (.expr ts)
termination_by (level, 4 * sizeOf v + 2)
decreasing_by all_goals parser_decreasing

/--
Parse a qualified identifier `(as name S)`, possibly applied to arguments.
The sort names an instance of an ambiguous constructor or selects a term by
its type (including the result type of an application). For an indexed CPC
constant such as `set.empty`, the sort is its Eunoia index.
-/
def parseAs (cfg : Config m H T R C CL) (level : Nat) (name : String) (ty : Sexp)
    (args : List T := []) : ParserM m H T T := do
  let st ← get
  let bound := st.bound name
  if let some ascribe := cfg.datatypes.bind (·.ascribe) then
    let sort ← parseSort cfg level ty
    let candidates ← bound.filterMapM fun t => do
      if let some head ← runElaboration (ascribe t sort) then
        return some (← applyArgs cfg head args)
      if args.isEmpty then return none
      runElaboration (ascribe (← applyArgs cfg t args) sort)
    if let some t ← resolve cfg candidates then return t
    -- Signature operators and macros can also have an ordinary ascription.
    if (st.macro? name).isSome then
      if let some t ← try pure (some (← parseApp cfg level name [] args)) catch _ => pure none then
        if let some t ← runElaboration (ascribe t sort) then return t
    else if !st.locals.contains name then
      let decls := st.ops.getD name []
      if args.isEmpty then
        -- An unapplied head is distinct from an empty list application.
        if let some d := bareOp decls then
          if let some t ← cfg.builder.head d.head [] then
            if let some t ← runElaboration (ascribe t sort) then return t
      else if let some d := resolveOp decls 0 args.length then
        let t ← buildOpApp cfg name d [] args
        if let some t ← runElaboration (ascribe t sort) then return t
  if let some t ← try pure (some (← parseApp cfg level name [ty] [] (ascription := true)))
      catch _ => pure none then
    return ← applyArgs cfg t args
  throw s!"Error: {name} cannot be ascribed the sort {ty}"
termination_by (level, 4 * sizeOf ty + 10)
decreasing_by all_goals parser_decreasing

/--
Parse `(name ((x₁ T₁) … (xₙ Tₙ)) a …)` for a binder `name` whose list constructor
is `spec`.  As in Ethos, the variables are bound in turn, so each shadows any
earlier meaning of its name up to the end of the application, and the
application is then read, outside that scope, with the list of `x₁, …, xₙ` as
its first argument.
-/
def parseBinderApp (cfg : Config m H T R C CL) (level : Nat) (name : String) (spec : BinderList H)
    (vars rest : List Sexp) : ParserM m H T T := do
  let some mkVar := cfg.builder.var
    | throw s!"Error: this calculus has no variables for the binder {name}"
  let (vs, args) ← withScope do
    let vs ← vars.attach.mapM fun ⟨var, _⟩ => match _ : var with
      | .expr [v, ty] => do
        -- `v` is in its canonical spelling (`canonicalAtom`), which has bars only
        -- if the symbol cannot be written without them.  A quoted symbol names the
        -- variable its bars enclose, as in Ethos; the canonical spelling is what
        -- the body looks it up by, and two spellings name one variable exactly
        -- when they denote one symbol.
        let v ← parseSymbol v
        let vName := if v.length ≥ 2 && v.startsWith "|" && v.endsWith "|" then
          String.ofList (v.toList.drop 1).dropLast else v
        let x ← mkVar (← binderName vName) (← parseSort cfg level ty)
        bindLocal v x
        return x
      | s => throw s!"Error: expected a variable and its type, got {s}"
    let args ← rest.attach.mapM fun ⟨a, _⟩ => parseTerm cfg level a
    return (vs, args)
  let some l ← (cfg.builder.binderList spec vs : m (Option T))
    | throw s!"Error: could not build the variable list of the binder {name}"
  parseApp cfg level name [] (l :: args)
termination_by (level, 4 * (sizeOf vars + sizeOf rest) + 6)
decreasing_by all_goals parser_decreasing

/--
Parse an expression headed by `_`, applied to `args`.  Eunoia writes both an
indexed operator and a curried application with `_`, and only a name can be
indexed: `(_ f a₁ … aₙ)` whose head is itself an expression is an application,
as cvc5 prints partially applied functions.
-/
def parseUnderscoreExpr (cfg : Config m H T R C CL) (level : Nat) (rest : List Sexp)
    (args : List T) : ParserM m H T T := do
  match rest with
  | .atom name :: idxs => parseUnderscoreApp cfg level name idxs args
  | f :: inner => do
    let head ← parseTermCore cfg level f (curried := true)
    let inner ← inner.attach.mapM fun ⟨a, _⟩ => parseTerm cfg level a
    return ← applyArgs cfg head (inner ++ args)
  | [] => throw "Error: expected an operator name or a term after _"
termination_by (level, 4 * sizeOf rest + 6)
decreasing_by all_goals parser_decreasing

/--
Parse an expression headed by `_`.  If the name has an operator declaration
with the given number of indices, this is SMT-style indexed syntax such as
`(_ extract 1 0)`. `readInputs` also recognizes indexed literals here. Otherwise
`_` is Eunoia's higher-order application marker, so `(_ BitVec 4)` is parsed like
`(BitVec 4)`. Any outer arguments are then applied to the resulting term.
-/
def parseUnderscoreApp (cfg : Config m H T R C CL) (level : Nat) (name : String)
    (idxs : List Sexp) (args : List T) : ParserM m H T T := do
  let decls := (← get).ops.getD name []
  if decls.any (·.indexArity == idxs.length) then
    return ← parseApp cfg level name idxs args
  if (← get).lexIndexedLiterals then
    if let some lit ← indexedLiteral? name idxs then
      let some t ← cfg.builder.literal lit | throw s!"Error: unsupported literal {name}"
      return ← applyArgs cfg t args
  let head ← parseTermCore cfg level (.expr (.atom name :: idxs)) (curried := true)
  return ← applyArgs cfg head args
termination_by (level, 4 * sizeOf (Sexp.expr (.atom name :: idxs)) + 1)
decreasing_by all_goals parser_decreasing

/--
Build the application of the operator (or declared symbol) `name`, indexed by
`idxs`, to the already-parsed `args`. An index supplied by `as` is a sort.
-/
def parseApp (cfg : Config m H T R C CL) (level : Nat) (name : String) (idxs : List Sexp)
    (args : List T) (ascription : Bool := false) (direct : Bool := false) : ParserM m H T T := do
  if let some mac ← appMacro? cfg name then
    if !idxs.isEmpty then
      throw s!"Error: {name} is defined by define and cannot be indexed"
    if args.length < mac.params.length then
      throw s!"Error: {name} takes {mac.params.length} arguments but is applied to {args.length}"
    -- A macro whose body denotes a function may be applied to further arguments.
    let (args, extra) := args.splitAt mac.params.length
    return ← applyArgs cfg (← expandMacro cfg level name mac args) extra
  -- A name bound by a binder, a `let` or a macro parameter hides any operator of
  -- that name; it takes no indices, so indexed syntax still names the operator.
  if idxs.isEmpty then
    if let some t := (← get).locals[name]? then
      return ← applyArgs cfg t args
  let decls := (← get).ops.getD name []
  -- A symbol a proof declares takes no indices, so indexed syntax is an
  -- operator and nothing else.
  let bound ← if idxs.isEmpty then declarations cfg name (!decls.isEmpty) else pure []
  let boundCands ← bound.mapM (applyArgs cfg · args)
  let opCand : Option T ←
    if decls.isEmpty then pure none else do
      let idxTerms ← idxs.attach.mapM fun ⟨i, _⟩ =>
        if ascription then parseSort cfg level i else parseTerm cfg level i
      if let some d := resolveOp decls idxTerms.length args.length then
        pure (some (← buildOpApp cfg name d idxTerms args))
      -- `declare-parameterized-const` uses ordinary arguments for its indices,
      -- and this is the flat form emitted by cvc5: `(extract 1 0 x)` rather than
      -- `((_ extract 1 0) x)`.  Explicit indexed syntax above takes precedence.
      else if let some d := if idxs.isEmpty then resolveFlatOp decls args.length else none then
        let (flatIdxs, flatArgs) := args.splitAt d.indexArity
        pure (some (← buildOpApp cfg name d flatIdxs flatArgs))
      else if direct then unaryChain cfg decls args
      else pure none
  -- A symbol the proof declares shadows the signature operator of the same name,
  -- so its reading is tried first; the operator is still used when the proof's
  -- declaration gives no well-typed reading of this application.
  if let some t ← resolve cfg (boundCands ++ opCand.toList) then
    return t
  if !decls.isEmpty then
    throw s!"Error: no declaration of {name} takes {idxs.length} indices and \
              {args.length} arguments"
  if !idxs.isEmpty then
    throw s!"Error: unknown indexed operator {name}"
  return ← applyArgs cfg (← parseAtom cfg name) args
termination_by (level, 4 * sizeOf idxs + 1)
decreasing_by all_goals parser_decreasing

/--
Parse an SMT-LIB `let` in a reference input or `readInputs` (`State.lexLet`).
The values are read in the surrounding scope (parallel binding), and the names
are in scope for the body only, where each shadows any operator, macro or
symbol of its name (`bindLocal`), as in Ethos.

A value is substituted as a term. In a reference input a binder can capture
a variable of the value, as in Ethos (see "Reference checking" in docs/parser.md).
`readInputs` renames the inner variable to prevent capture (`binderName`).
-/
def parseLet (cfg : Config m H T R C CL) (level : Nat) (bindings : List Sexp)
    (body : Sexp) : ParserM m H T T := do
  let names ← bindings.mapM fun
    | .expr [name, _] => parseSymbol name
    | binding => throw s!"Error: expected a let binding, got {binding}"
  if let some name := names.find? fun n => names.count n > 1 then
    throw s!"Error: {name} is bound more than once in a let"
  let values ← bindings.attach.mapM fun ⟨binding, _⟩ => match _ : binding with
    | .expr [_, value] => parseTerm cfg level value
    | binding => throw s!"Error: expected a let binding, got {binding}"
  withScope do
    (names.zip values).forM fun (name, v) => bindLocal name v
    parseTerm cfg level body
termination_by (level, 4 * (sizeOf bindings + sizeOf body) + 2)
decreasing_by all_goals parser_decreasing

/--
Expand the macro `name` at a use site: read its body in the scope it was defined
in (`State.macroScopes`), with the parameters bound to `args`.  A free name of
the body therefore means what it meant where the macro was defined, whatever
binds that name at the use site.  The scope of the use site is restored
afterwards.

An argument is substituted as a term.  Variables are identified by name and
type, so an argument mentioning `x`, substituted under a binder of the body that
binds `x`, refers to that binder's variable in a proof, as in Ethos.
`readInputs` keeps the variables distinct (`binderName`).

A macro can only refer to macros defined before it, the signature's included
(`State.initial`), so expansion terminates.
-/
def expandMacro (cfg : Config m H T R C CL) (level : Nat) (name : String) (mac : Macro)
    (args : List T) : ParserM m H T T := do
  let some (terms, macros) := (← get).macroScopes[mac.id]?
    | throw s!"Error: no scope is recorded for the macro {name}"
  if _ : level ≤ mac.id then throw s!"Error: the macro {name} is used before its definition" else
  withScope do
    let locals := Std.HashMap.ofList (mac.params.zip args)
    let mut sortParams := {}
    -- In a sort we already keep every parameter in the sort namespace.
    let s ← get
    if s.sortsApart && !s.inSort then
      if let some isSort := cfg.builder.isSort then
        for (p, t) in locals do
          if ← isSort t then sortParams := sortParams.insert p t
      else
        -- As for declarations, without a sort test every argument is admissible.
        sortParams := locals
    set { s with terms, macros, locals, sortParams }
    parseTerm cfg mac.id mac.body
termination_by (level, 0)
decreasing_by all_goals parser_decreasing

end

/-- A level above every macro defined so far, and so above every macro in scope. -/
def macroLevel : ParserM m H T Nat := return (← get).macroCount + 1

/-- Read a sort (`parseSort`) that may use every macro defined so far. -/
def readSort (cfg : Config m H T R C CL) (s : Sexp) : ParserM m H T T := do
  parseSort cfg (← macroLevel) s

/-- Read a term (`parseTerm`) that may use every macro defined so far. -/
def readTerm (cfg : Config m H T R C CL) (s : Sexp) : ParserM m H T T := do
  parseTerm cfg (← macroLevel) s

/-!
## Commands
-/

def parseName : Sexp → ParserM m H T String
  | .atom a => return a
  | s => throw s!"Error: expected a name, got {s}"

/-- Parse `(name arity)` from the sort list of a `declare-datatypes` block. -/
def parseDatatypeName : Sexp → ParserM m H T (String × Nat)
  | .expr [name, .atom arity] => do
    let name ← parseSymbol name
    let some arity := numeralValue? arity
      | throw s!"Error: expected the arity of datatype {name}, got {arity}"
    return (name, arity)
  | s => throw s!"Error: expected a datatype name and arity, got {s}"

/--
Split the body of a datatype of arity `arity` into its parameters and its
constructors: `(par (X₁ … Xₙ) (c …))` for a parametric one, whose parameters must
be distinct, at least one, and as many as its arity says, and `(c …)` otherwise.
-/
def parseDatatypeBody (name : String) (arity : Nat) :
    Sexp → ParserM m H T (List String × List Sexp)
  | .expr [.atom "par", .expr params, .expr ctors] => do
    let params ← params.mapM parseSymbol
    if params.isEmpty then
      throw s!"Error: datatype {name} has an empty parameter list"
    if params.length != arity then
      throw s!"Error: datatype {name} is declared with arity {arity} but has \
                {params.length} parameters"
    if params.eraseDups.length != params.length then
      throw s!"Error: the parameters of datatype {name} are not distinct"
    return (params, ctors)
  | .expr (.atom "par" :: _) =>
    throw s!"Error: expected (par (parameters) (constructors)) as the body of datatype {name}"
  | .expr ctors => do
    if arity != 0 then
      throw s!"Error: datatype {name} is declared with arity {arity} but its body is not par"
    return ([], ctors)
  | body => throw s!"Error: expected a list of constructors, got {body}"

/-- The arity of a datatype declared on its own by `declare-datatype`, read from its body. -/
def declaredArity : Sexp → Nat
  | .expr [.atom "par", .expr params, _] => params.length
  | _ => 0

/-- Whether an atom of `names` occurs anywhere in `s`. -/
private def mentions (names : List String) : Sexp → Bool
  | .atom a => names.contains a
  | .expr xs => xs.any (mentions names)

/--
The references one field type makes to the datatypes of its block, as each
datatype's position in the block with the arguments it is applied to.
`arities` pairs each datatype of the block with its arity, and `params` are the
parameters of the datatype the field belongs to, which shadow the block's names.

A datatype of the block has to be applied to as many arguments as its arity,
and, as SMT-LIB requires of `declare-datatypes`, those arguments may not
mention a datatype of the block: `(List (List X))` is refused in the
declaration of `List`.
-/
private def blockRefs (arities : List (String × Nat)) (params : List String) :
    Sexp → ParserM m H T (List (Nat × List Sexp))
  | .atom a =>
    match position a with
    | some (i, 0) => return [(i, [])]
    | some (_, k) => throw s!"Error: datatype {a} of arity {k} is used without arguments"
    | none => return []
  | .expr (.atom h :: args) => do
    if let some (i, k) := position h then
      if args.length != k then
        throw s!"Error: datatype {h} has arity {k} but is applied to {args}"
      if let some a := args.find? (mentions visible) then
        throw s!"Error: datatype {h} is applied to {a}, which contains a datatype of \
                  its own block"
      return [(i, args)]
    return (← args.attach.mapM fun ⟨a, _⟩ => blockRefs arities params a).flatten
  | .expr xs => return (← xs.attach.mapM fun ⟨x, _⟩ => blockRefs arities params x).flatten
where
  visible : List String := (arities.map (·.1)).filter (!params.contains ·)
  position (a : String) : Option (Nat × Nat) :=
    if params.contains a then none
    else arities.zipIdx.findSome? fun ((n, k), i) => if n == a then some (i, k) else none

/-- An edge of `checkRegular`'s graph: source and target parameters, whether it grows the sort, and the reference. -/
private abbrev ParamEdge := (Nat × Nat) × (Nat × Nat) × Bool × Nat × List Sexp

/-- Whether parameter `dst` can be reached from parameter `src` along `edges`. -/
private def reaches (edges : List ParamEdge) (src dst : Nat × Nat) : Bool :=
  go (edges.length + 1) [src] [src]
where
  go : Nat → List (Nat × Nat) → List (Nat × Nat) → Bool
    | 0, _, _ => false
    | fuel + 1, frontier, seen =>
      if frontier.contains dst then true
      else
        let next := (edges.filterMap fun (s, d, _) =>
          if frontier.contains s && !seen.contains d then some d else none).eraseDups
        if next.isEmpty then false else go fuel next (seen ++ next)

/--
Refuse a block of which some instance needs infinitely many others, such as
`(declare-datatype N (par (X) ((nil) (cons (hd X) (tl (N (Option X)))))))`,
where `(N Int)` needs `(N (Option Int))`, which needs `(N (Option (Option Int)))`
and so on.  The parser instantiates datatypes as it reads them, so it cannot
represent such a datatype, although SMT-LIB allows it.

`dts` gives, for each datatype of the block, its parameters and the references
its field types make (`blockRefs`).  There is an edge from parameter `m` of
datatype `i` to parameter `l` of datatype `j` when `i` refers to `j` with an
`l`-th argument mentioning `m`, and the edge *grows* the sort unless that
argument is just `m`.  The instances some instance needs are finitely many
exactly when no edge that grows the sort lies on a cycle.
-/
private def checkRegular (names : List String)
    (dts : List (List String × List (Nat × List Sexp))) : ParserM m H T Unit := do
  let edges : List ParamEdge := dts.zipIdx.flatMap fun ((params, refs), i) =>
    refs.flatMap fun (j, args) => args.zipIdx.flatMap fun (a, l) =>
      params.zipIdx.filterMap fun (p, m) =>
        if mentions [p] a then some ((i, m), (j, l), a != .atom p, j, args) else none
  for (src, dst, grows, j, args) in edges do
    if grows && reaches edges dst src then
      throw s!"Error: datatype {names.getD src.1 ""} refers to \
                {Sexp.expr (.atom (names.getD j "") :: args)}, so its instances need \
                infinitely many other instances; such datatypes are not supported"

/--
Refuse a field type that nests a datatype of the block being declared, `names`,
inside the arguments of a parametric datatype declared earlier, such as
`(List Tree)` in the declaration of `Tree`.  An instance of that kind would have
to be declared together with the block, which is not supported.
-/
private def checkNotNested (names : List String) (parametric : Std.HashMap String Nat) :
    Sexp → ParserM m H T Unit
  | .atom _ => return
  | .expr (.atom h :: args) => do
    if parametric.contains h && !names.contains h && args.any (mentions names) then
      throw s!"Error: the parametric datatype {h} is applied to a datatype of the block \
                being declared ({String.intercalate ", " names}); nested datatypes are \
                not supported"
    args.attach.forM fun ⟨a, _⟩ => checkNotNested names parametric a
  | .expr xs => xs.attach.forM fun ⟨x, _⟩ => checkNotNested names parametric x

/--
The selector types of the constructors in `ctors`, skipping anything that is not
a well-formed constructor, which `parseConsSpec` refuses.
-/
private def fieldTypes (ctors : List Sexp) : List Sexp :=
  ctors.flatMap fun
    | .expr (_ :: sels) => sels.filterMap fun
      | .expr [_, ty] => some ty
      | _ => none
    | _ => []

/-- Parse one constructor, `(cname (sel type) …)`. -/
def parseConsSpec (cfg : Config m H T R C CL) : Sexp → ParserM m H T (ConsSpec T)
  | .expr (name :: sels) => do
    let name ← parseSymbol name
    let selectors ← sels.mapM fun
      | .expr [sel, ty] => do return (← parseSymbol sel, ← readSort cfg ty)
      | s => throw s!"Error: expected a selector and its type, got {s}"
    return { name, selectors }
  | s => throw s!"Error: expected a datatype constructor, got {s}"

/--
The datatypes of the block that one constructor's fields reference.  A field
references one of them exactly when its type is written as the bare name of a
datatype of the block: those become the block's type references, and they are
the only fields the specification follows to witness a datatype.
-/
private def consRefs (names : List String) : Sexp → List String
  | .expr (_ :: sels) =>
    sels.filterMap fun
      | .expr [_, .atom ty] => if names.contains ty then some ty else none
      | _ => none
  | _ => []

/-- `consRefs` of each constructor of one datatype body. -/
private def bodyRefs (names : List String) : Sexp → List (List String)
  | .expr ctors => ctors.map (consRefs names)
  | _ => []

/--
Whether a datatype whose constructors reference `ctors` can be given a value
using only the datatypes in `placed`: one of its constructors has to reference
nothing outside them.
-/
private def witnessableBy {α : Type} [BEq α] (placed : List α) (ctors : List (List α)) : Bool :=
  ctors.any fun refs => refs.all placed.contains

/--
The order a `declare-datatypes` block has to be given in, as a permutation of
the positions of `dts`, which pairs each datatype's name with the references of
each of its constructors.

The specification witnesses a datatype only through references to entries
declared *later* in its block (`smt_type_default`, see
`docs/smt-model-definitions.pdf`), so a block that declares a datatype before
the ones witnessing it has no inhabited datatype at all, and then every type it
declares is ill-formed -- including the ones that are witnessed, since
well-formedness of a datatype asks it of the whole block.  Nothing else about a
block depends on the order it is written in, so the parser puts it in one that
works.

Datatypes are ranked by the round in which they become witnessable: those with
a constructor referencing nothing else in the block are rank 1, those witnessed
by rank-1 datatypes are rank 2, and so on.  Listing them by *decreasing* rank is
productive, because a datatype's witnessing constructor references strictly
lower ranks only, which then come after it.  Ranks are found by saturation, one
round per pass, which needs no more passes than there are datatypes.  Equal
ranks keep the order they were written in, so a block that is already in a
productive order is left exactly as it was.  Datatypes that never become
witnessable have no finite value; they are left at the front, being rejected
whatever the order.
-/
private def productiveOrder {α : Type} [BEq α] (dts : List (α × List (List α))) : List Nat :=
  go dts.length [] dts.zipIdx []
where
  go : Nat → List α → List ((α × List (List α)) × Nat) → List Nat → List Nat
    | 0, _, remaining, order => remaining.map (·.2) ++ order
    | fuel + 1, placed, remaining, order =>
      let (ready, rest) := remaining.partition fun d => witnessableBy placed d.1.2
      if ready.isEmpty then remaining.map (·.2) ++ order
      else go fuel (placed ++ ready.map (·.1.1)) rest (ready.map (·.2) ++ order)

/--
Parse a `declare-datatypes` block and bind the sorts, constructors and selectors
it introduces.
-/
def parseDatatypes (cfg : Config m H T R C CL) (sorts bodies : List Sexp) : ParserM m H T Unit := do
  let some dtOps := cfg.datatypes
    | throw "Error: this calculus does not support declare-datatypes"
  let heads ← sorts.mapM parseDatatypeName
  let names := heads.map (·.1)
  if names.length != bodies.length then
    throw s!"Error: {names.length} datatype names but {bodies.length} datatype bodies"
  if let some name := names.find? (fun n => names.count n > 1) then
    throw s!"Error: datatype {name} is declared more than once in the same declare-datatypes"
  if let some (name, arity) := heads.find? (·.2 != 0) then
    if dtOps.mkParam.isNone then
      throw s!"Error: parametric datatype {name} (arity {arity}) is not supported"
  let parametric := (← get).parametricSorts
  let bodies ← (heads.zip bodies).mapM fun ((name, arity), body) => do
    let (params, ctors) ← parseDatatypeBody name arity body
    let tys := fieldTypes ctors
    tys.forM (checkNotNested names parametric)
    let refs := (← tys.mapM (blockRefs heads params)).flatten
    return (params, ctors, refs)
  checkRegular names (bodies.map fun (params, _, refs) => (params, refs))
  -- While the block is being read, occurrences of its own datatypes in the
  -- constructors' argument types are parsed as references, and its parameters
  -- as the parameters they are.
  let refs ← names.mapM fun n => return (n, ← dtOps.mkRef n)
  let specs ← withSortBindings refs do
    (heads.zip bodies).mapM fun ((name, arity), params, ctors, _) => do
      let ps ← match dtOps.mkParam with
        | some mkParam => params.zipIdx.mapM fun (p, k) => return (p, ← mkParam k)
        | none => pure []  -- `params` is empty, as checked above.
      let constructors ← withSortBindings ps (ctors.mapM (parseConsSpec cfg))
      return ({ name, arity, constructors } : DatatypeSpec T)
  -- The block is built in an order that witnesses its datatypes, which is not
  -- necessarily the one it was written in; see `productiveOrder`.
  let order := productiveOrder (names.zip (bodies.map fun (_, ctors, _) => bodyRefs names (.expr ctors)))
  let some bindings ← runElaboration (dtOps.mkDecls (order.filterMap (specs[·]?)))
    | throw s!"Error: could not build the declaration of {String.intercalate ", " names}"
  modify fun s =>
    { s with
      terms := bindings.foldl (fun m (n, t) => m.insert n (t :: m.getD n [])) s.terms,
      parametricSorts := heads.foldl
        (fun m (n, arity) => if arity == 0 then m else m.insert n arity) s.parametricSorts }

/-!
## Declarations
-/

/-- Bind `name` to a fresh uninterpreted sort or constant, according to `ty`. -/
def declareSymbol (cfg : Config m H T R C CL) (name : String) (ty : T) : ParserM m H T Unit := do
  if cfg.builder.isType ty then
    let t ← cfg.builder.usort ((← get).sorts.count + 1)
    modify fun s =>
      { s with
        sorts := { s.sorts with count := s.sorts.count + 1 },
        declared := (name, t) :: s.declared,
        terms := s.terms.insert name (t :: s.terms.getD name []) }
  else
    let t ← cfg.builder.uconst name ((← get).ufCount + 1) ty
    modify fun s =>
      { s with
        ufCount := s.ufCount + 1,
        declared := (name, t) :: s.declared,
        terms := s.terms.insert name (t :: s.terms.getD name []) }

/--
The type `(-> t₁ … tₙ res)` of a symbol declared by `declare-fun`.  It is built from the signature's own `->` operator, so a
calculus without function types simply rejects these commands with more than
zero arguments.
-/
def parseFunType (cfg : Config m H T R C CL) (args : List Sexp) (res : Sexp) : ParserM m H T T :=
  match args with
  | [] => readSort cfg res
  | args => readSort cfg (.expr (.atom "->" :: (args ++ [res])))

/--
The type `(-> Type … Type)` of a sort of arity `n`, declared by `declare-sort`,
built from the sort of sorts itself (`Builder.type`).
-/
def parseSortType (cfg : Config m H T R C CL) (n : Nat) : ParserM m H T T := do
  let type ← cfg.builder.type
  match n with
  | 0 => return type
  | n + 1 => do
    let arrow ← readTerm cfg (.atom "->")
    (cfg.builder.rightAssoc arrow type (List.replicate (n + 1) type) : m T)

/-- Bind a sort constructor using a fresh identity, or the calculus's kind encoding. -/
def declareSort (cfg : Config m H T R C CL) (name : String) (arity : Nat) : ParserM m H T Unit := do
  if arity != 0 then
    if let some mk := cfg.builder.sortConstructor then
      let t ← mk ((← get).sorts.count + 1) arity
      modify fun s =>
        { s with
          sorts := { s.sorts with
            count := s.sorts.count + 1,
            constructors := (t, arity) :: s.sorts.constructors },
          terms := s.terms.insert name (t :: s.terms.getD name []) }
      return
  declareSymbol cfg name (← parseSortType cfg arity)

/--
Parse the parameter list of a `define`.  Only the parameter names are recorded:
the body is read where the macro is used, so its parameters are given the types
of the arguments they stand for.
-/
def parseMacroParams : List Sexp → ParserM m H T (List String)
  | [] => return []
  | .expr (name :: _ :: _) :: rest => return (← parseSymbol name) :: (← parseMacroParams rest)
  | s :: _ => throw s!"Error: expected a parameter and its type, got {s}"

/--
A sort expression can have a different reading as a term if it mentions an
overloaded name or expands a macro (whose body may itself mention one).
-/
private def mayDifferAsSort (s : State H T) : Sexp → Bool
  | .atom a =>
    match s.terms.getD a [] with
    | [] => s.macros.contains a
    | [_] => s.ops.contains a || s.macros.contains a
    | _ => true
  | .expr (.atom "!" :: _) | .expr (.atom "let" :: _) | .expr (.atom "as" :: _) => false
  | .expr xs => xs.any (mayDifferAsSort s)

/--
A nullary `define` has no result type to tell a term definition from a sort
alias. In `readInputs`, resolve an ambiguous body in both namespaces at the
definition site. When both readings work, give existing declarations priority
so that defining a term cannot replace a sort of the same name or vice versa.
-/
private def defineSymbol (cfg : Config m H T R C CL) (name : String) (body : Sexp) :
    ParserM m H T Unit := do
  let bind (t : T) : ParserM m H T Unit := modify fun s =>
    { s with terms := s.terms.insert name (t :: s.terms.getD name []) }
  let bindTerm : ParserM m H T Unit := do bind (← readTerm cfg body)
  let s ← get
  if !s.sortsApart || !mayDifferAsSort s body then return ← bindTerm
  let some isSort := cfg.builder.isSort | return ← bindTerm
  let some sort ← try pure (some (← readSort cfg body)) catch _ => pure none
    | return ← bindTerm
  unless ← isSort sort do return ← bindTerm
  let some t ← try pure (some (← readTerm cfg body)) catch _ => pure none
    | return ← bind sort
  if ← isSort t then return ← bind sort
  if let some wellTyped := cfg.builder.wellTyped then
    unless ← wellTyped t do return ← bind sort
  modify fun s => { s with terms := s.terms.insert name (s.terms.getD name [] ++ [t, sort]) }

/-- Parse the arity of a `declare-sort`. -/
def parseArity : Sexp → ParserM m H T Nat
  | .atom a =>
    match numeralValue? a with
    | some n => return n
    | none => throw s!"Error: expected a sort arity, got {a}"
  | s => throw s!"Error: expected a sort arity, got {s}"

/-- Resolve a premise, given by step name, to its offset from the top of the stack. -/
def parsePremise (p : Sexp) : ParserM m H T Nat := do
  let name ← parseName p
  let some pos := (← get).idToPos[name]? | throw s!"Error: unknown premise {name}"
  let height := (← get).stackHeight
  if height ≤ pos then throw s!"Error: premise {name} is not in scope"
  return height - pos - 1

/-- The `:rule`/`:premises`/`:args` annotations of a `step` or `step-pop`. -/
structure StepAnnots where
  rule : String
  premises : List Sexp := []
  args : List Sexp := []

/--
As in Ethos, `:rule` comes first and is required, then `:premises` and `:args`,
each optional, in that order and at most once.
-/
def parseAnnots (ctx : Sexp) : List Sexp → ParserM m H T StepAnnots
  | .atom ":rule" :: v :: rest => do
    let rule ← parseName v
    let (premises, rest) := match rest with
      | .atom ":premises" :: .expr ps :: rest => (ps, rest)
      | rest => ([], rest)
    let (args, rest) := match rest with
      | .atom ":args" :: .expr as :: rest => (as, rest)
      | rest => ([], rest)
    match rest with
    | [] => return { rule, premises, args }
    | k :: _ => throw s!"Error: unexpected annotation {k} in {ctx}, expected \
                         :rule, then optionally :premises, then optionally :args"
  | [] => throw s!"Error: missing :rule in {ctx}"
  | [.atom ":rule"] => throw s!"Error: missing rule name after :rule in {ctx}"
  | k :: _ => throw s!"Error: unexpected annotation {k} in {ctx}, expected :rule"

/--
Split the conclusion of a step, if one is present, from its annotations: what
follows the step's name is a conclusion unless it is a keyword.
-/
def splitConclusion : List Sexp → Option Sexp × List Sexp
  | [] => (none, [])
  | c :: rest =>
    match c with
    | .atom a => if a.startsWith ":" then (none, c :: rest) else (some c, rest)
    | .expr _ => (some c, rest)

/-- The result of parsing one top-level command. -/
inductive Command (T C : Type) where
  /-- An `assume`, which becomes an assumption of the proof. -/
  | assumption (t : T)
  /--
  Proof-stack commands: one, or a step followed by the check of its stated
  conclusion.
  -/
  | cmds (cs : List C)
  /--
  A command that does not extend the proof: a declaration or definition, which
  only updates the parser state, or an ignored command such as `include`.
  -/
  | decl

def parseCommand (cfg : Config m H T R C CL) (s : Sexp) : ParserM m H T (Command T C) := do
  try
    go s
  catch e =>
    throw s!"{e}\nError: failed to parse command {s}"
where
  proofTerm (s : Sexp) : ParserM m H T T := do
    checkResolved cfg (← readTerm cfg s)
  annots (rest : List Sexp) : ParserM m H T (R × List T × List Nat × List C) := do
    let (concl, rest) := splitConclusion rest
    let annots ← parseAnnots s rest
    let some rule := cfg.commands.rule annots.rule | throw s!"Error: unknown rule {annots.rule}"
    let premises ← annots.premises.mapM parsePremise
    let args ← annots.args.mapM proofTerm
    -- A stated conclusion is checked against the one the rule derives.
    let check : List C ← match concl, cfg.commands.checkProven with
      | some c, some mk => do pure [mk (← proofTerm c)]
      | some c, none => do let _ ← proofTerm c; pure []
      | none, _ => pure []
    return (rule, args, premises, check)
  /--
  Refuse a declared type that is not a sort, or that applies a parametric sort
  to the wrong number of arguments.
  -/
  checkSort (ty : Sexp) (t : T) : ParserM m H T T := do
    if let some d := cfg.datatypes then
      if d.isGeneric t then
        throw s!"Error: {ty} applies a parametric sort to the wrong number of arguments"
    let isSort ← match cfg.builder.isSort with
      | some isSort => isSort t
      | none => pure true
    unless cfg.builder.isType t || isSort do
      throw s!"Error: expected a type, got {ty}"
    return t
  go : Sexp → ParserM m H T (Command T C)
    | .expr [.atom "declare-const", name, ty] => do
      declareSymbol cfg (← parseSymbol name) (← checkSort ty (← readSort cfg ty))
      return .decl
    | .expr [.atom "declare-fun", name, .expr args, ty] => do
      let fty ← parseFunType cfg args ty
      declareSymbol cfg (← parseSymbol name) (← checkSort (.expr (args ++ [ty])) fty)
      return .decl
    | .expr [.atom "declare-sort", name, arity] => do
      declareSort cfg (← parseSymbol name) (← parseArity arity)
      return .decl
    | .expr [.atom "declare-datatypes", .expr sorts, .expr bodies] => do
      parseDatatypes cfg sorts bodies
      return .decl
    | .expr [.atom "declare-datatype", name, body] => do
      -- SMT-LIB's form for a single datatype, of arity `0` unless its body is `par`.
      parseDatatypes cfg [.expr [name, .atom (toString (declaredArity body))]] [body]
      return .decl
    | .expr [.atom "define", name, .expr params, body] => do
      let name ← parseSymbol name
      let st ← get
      if !st.sortsApart && (st.terms.contains name || st.macros.contains name ||
          st.ops.contains name) then
        throw s!"Error: cannot define {name}, since the symbol is already bound"
      if params.isEmpty then
        defineSymbol cfg name body
        return .decl
      let params ← parseMacroParams params
      modify fun s =>
        let id := s.macroCount + 1
        { s with
          macros := s.macros.insert name { params, body, id },
          macroScopes := s.macroScopes.insert id (s.terms, s.macros),
          macroCount := id }
      return .decl
    | .expr (.atom "include" :: _) =>
      -- Logos has the whole signature built in, so included files are ignored.
      return .decl
    | .expr (.atom "reference" :: _) =>
      -- The input problem is not checked against, so references are ignored.
      return .decl
    | .expr [.atom "assume", name, t] => do
      let name ← parseSymbol name
      let t ← proofTerm t
      registerStep name
      return .assumption t
    | .expr [.atom "assume-push", name, t] => do
      let name ← parseSymbol name
      let t ← proofTerm t
      registerAssumePush name
      return .cmds [cfg.commands.assumePush t]
    | .expr (.atom "step" :: name :: rest) => do
      let name ← parseSymbol name
      let (rule, args, premises, check) ← annots rest
      registerStep name
      return .cmds (cfg.commands.step rule args premises :: check)
    | .expr (.atom "step-pop" :: name :: rest) => do
      let name ← parseSymbol name
      let (rule, args, premises, check) ← annots rest
      registerStepPop name
      return .cmds (cfg.commands.stepPop rule args premises :: check)
    | s => throw s!"Error: unrecognized command {s}, expected one of declare-const, \
                    declare-fun, declare-sort, declare-datatype, declare-datatypes, define, \
                    include, reference, assume, assume-push, step or step-pop"

/--
A proof is a bare sequence of commands.  cvc5 prints one wrapped in the
parentheses of the `get-proof` response it is answering, and that wrapper is not
a Eunoia command: Ethos refuses such a file at its first token, and so does this
parser.  The shape is recognized only to say so, since the catch-all of
`parseCommand` would otherwise quote the whole proof back as the offending
command.
-/
private def isWrappedProof : List Sexp → Bool
  | [.expr (.expr _ :: _)] => true
  | _ => false

def parseCommands (cfg : Config m H T R C CL) (ss : List Sexp) : ParserM m H T (List T × CL) := do
  if isWrappedProof ss then
    throw "Error: the proof is wrapped in a pair of parentheses, which is not a \
           Eunoia command; cvc5 emits them around the proof as the response to \
           `get-proof`, so strip them along with the leading `unsat` line"
  let mut assums := #[]
  let mut cmds := #[]
  for s in ss do
    if let .error e := checkSexp s then
      throw s!"{e}\nError: failed to parse command {s}"
  for s in ss.map canonicalSexp do
    match ← parseCommand cfg s with
    | .assumption t =>
      if !cmds.isEmpty then
        throw s!"Error: assumption after the first proof step: {s}"
      assums := assums.push t
    | .cmds cs => cmds := cmds ++ cs
    | .decl => pure ()
  return (assums.toList, cfg.commands.cmdList cmds.toList)

/--
Read the commands of a reference input: declarations and `assume`s, with `let`
read as in SMT-LIB (`State.lexLet`), as Ethos reads a reference file.  Returns
the assumptions, the reference's assertions.  A reference has no `define`, and
no proof commands.  A proof is then read in the state this leaves
(`parseCommands`), with `let` an ordinary symbol again.  The names of the
reference's assertions are not premises the proof can cite: they are not on its
proof stack.
-/
def parseReferenceCommands (cfg : Config m H T R C CL) (ss : List Sexp) : ParserM m H T (List T) := do
  for s in ss do
    if let .error e := checkSexp s then
      throw s!"{e}\nError: failed to parse command {s}"
  let saved ← get
  modify fun s => { s with lexLet := true }
  let restore : ParserM m H T Unit := modify fun s =>
    { s with lexLet := false, idToPos := saved.idToPos, stackHeight := saved.stackHeight }
  try
    let mut assums := #[]
    for s in ss.map (canonicalSexp (lexLet := true)) do
      if let .expr (.atom "define" :: _) := s then
        throw s!"Error: a reference input has no define: {s}"
      match ← parseCommand cfg s with
      | .assumption t => assums := assums.push t
      | .decl => pure ()
      | .cmds _ => throw s!"Error: a reference input has no proof commands: {s}"
    restore
    return assums.toList
  catch e =>
    restore
    throw e

end Parse

end Logos.Parser
