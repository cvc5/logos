# The Logos parser

Logos has a fully functional CPC parser, meaning that it accepts the same syntax for proofs as
Ethos: the s-expression (Eunoia) syntax emitted by `cvc5 --dump-proofs --proof-format=cpc`.  See
the [README](../README.md) for building and running the executables.

The parser is unverified; it is outside the correctness theorem, which is stated about the
assumptions the parser reads out of a file.

## Structure

The parser has a shared implementation and a generated configuration for each calculus.
`Logos/Parser.lean` exposes the shared `Logos.Parser.parseProof` entry point.
Its implementation reads the command and term grammar, resolves premise references,
and elaborates datatype sorts, constructors and selectors. These details live in
`Logos/Parser/Core.lean` and `Logos/Parser/Datatypes.lean`.

The parser is a template over the terms it builds.  A configuration
(`Logos.Parser.Config m H T R C CL`) gives:

- the operator table, as data (`OpDecl H`): each operator's name, its number of indices, how
  its arguments combine (`Arity H`) and its *head*, a symbol of type `H`.  Nothing in the table
  is a term, so one table serves every representation of the calculus's terms;
- a `Builder m H T`, which makes the terms: the term a head denotes given its indices, an
  application, a literal, a declared constant, a binder's variable, the nil a list ends in.
  It works in a monad `m` of the client's choosing, so a checker that keeps its terms in a
  store, hash-consed, carries the store in `m` and has the parser build its terms there
  directly; Logos's own terms are built in `Id`;
- the proof commands (`Commands`), the signature's macros, and the datatype support.

The parser's own monad (`ParserM`) is its state and its errors over `m`.

`Cpc/Parser.lean` is auto-generated from the calculus alongside `Cpc/Logos.lean`: it declares
the heads of CPC's operators (`Eo.ParserHead`) and the terms they denote (`Eo.parserHeadTerm`),
lists the operator declarations, macros and proof rules of CPC, supplies the builder and the
command constructors, and calls `Logos.Parser.parseProof parserConfig`.  Its builder builds
each term with its type, computed at most once and from the types of its parts
(`Logos.Parser.Typed`, `Eo.parserTyping`), since the parser asks for the types of terms it has
built, to choose between the readings of a name and to elaborate datatypes.  Another client can
read CPC proofs into terms of its own by giving a builder of its own with the generated
`Eo.parserOps`, interpreting each `Eo.ParserHead`.
The configuration's `datatypeTerms` field supplies name conversion, term views and
constructors, its type query, and its stuck term through `Logos.Parser.DatatypeTerms`, in `m`.
Datatype elaboration is internal to the shared parser.

Because the configuration is generated, an operator's surface syntax comes from its Eunoia
declaration metadata.  The generic `.argList` arity implements Eunoia's `:arg-list` attribute:
the surface arguments are gathered with the declared n-ary helper and passed as the annotated
operator's single argument.  `scripts/check-parser-tables.py` checks that the generated table
covers every operator and proof rule; it runs in the `regressions` CI group.

## Proving things about the parser

Nothing is proved about the parser here, but it is written so that a client can prove what
it reads.  None of its functions is `partial`, which would make it opaque to Lean, and none
calls a library function that is.  `test/ParserTotal.lean` checks this for everything that
the entry points depend on.

- **The lexer** (`Logos/Sexp.lean`) recurses on the position in the input.
- **The term reader** (`parseTerm` and the functions around it) recurses on a level and then on
  the size of the s-expression.  A macro's body is not a part of the term that uses the macro, but
  it is read in the scope of its definition, which has only the macros before it.  The level is
  a bound on the numbers of the macros in scope (`Macro.id`), so it goes down at each expansion.
  `parseSort.mutual_induct` is the induction principle.
- **Datatype elaboration** (`Logos/Parser/Datatypes.lean`) takes terms apart with the client's
  `DatatypeTerms.view`, about which it knows nothing, so it recurses on a bound on the depth
  (`maxDepth`).  A term nested more deeply is refused with an error.  The bound is 2³², which
  is more than the stack has room for.

A function that recurses through a list maps over `List.attach`.  With `LawfulMonad m`, `simp`
turns that into the plain `mapM`.  The definitions are not exposed, so a file that unfolds them
needs `import all`, as in `import all Logos.Parser.Core`.

`parseProofWithDeclarations` returns the sorts and constants a proof and its reference declare
by `declare-sort` (of arity `0`), `declare-const` and `declare-fun`, in order, each as its name
with the term it denotes.  A client can use it to compare assumptions with terms of its own
without knowing how the parser numbers constants.  `Eo.parseProofWithDeclarations`
(`Cpc/Api.lean`) is the same for CPC.

## Commands

A proof file is a bare sequence of commands.  `cvc5 --dump-proofs
--proof-format=cpc` emits one as the response to `get-proof`: a leading `unsat`
line, then the commands inside a further pair of parentheses.  Both have to be
stripped.  That pair is not a Eunoia command, and Logos refuses a file carrying
it exactly as Ethos does, recognizing the shape only to report which parentheses
to remove.

The parser supports the commands `declare-const`, `declare-fun`, `declare-sort`,
`declare-datatype`, `declare-datatypes`, `define`, `assume`, `assume-push`, `step` and
`step-pop`.  `declare-datatype` is SMT-LIB's form of a `declare-datatypes` block
declaring one datatype, and is read as that block.
A name that a declaration, a datatype, a `define`, a macro parameter or a binder
introduces is a symbol, as in Ethos: a literal (`5`, `#b1`, `1/2`, `"s"`), a keyword or
one of the words Ethos's lexer reads as syntax (`!`, `Bool`, `par`) is
refused there, since binding one would change what that literal means for the rest of
the proof.
As in SMT-LIB, `|x|` and `x` are one symbol: before a proof is read, a quoted symbol whose
text could be written without bars (a symbol that is neither a literal nor one of those
three words) loses them (`Logos.Parser.canonicalAtom`), so both spellings bind and find
the same declaration, variable or macro parameter.  `|forall|`, `|as|` and `|assume|` are
therefore `forall`, `as` and `assume`, as in Ethos.  A quoted symbol that cannot be written
without bars, such as `|a b|`, `|5|` or `|Bool|`, keeps them, so `|5|` is a symbol and not
the numeral `5`, and `|Bool|` is not the sort `Bool`.
Atoms that Ethos's lexer refuses are refused before the proof is read
(`Logos.Parser.checkAtom`).  A string literal holds printable ASCII characters only: a
tab, a newline, another control character or a non-ASCII character has to be written as
an escape sequence such as `\u{9}`.  A quoted symbol may hold any character except a
backslash, `DEL` and the control characters other than tab, carriage return and newline,
which it keeps, so `|a<TAB>b|` and `|ab|` are different symbols.  An unquoted symbol holds
only SMT-LIB's symbol characters.  As in Ethos since cvc5/ethos#315, `:` is not one of them,
so the Eunoia builtins such as `eo::add` and `eo::define`, which only a signature has, are
refused; `|a:b|` is a quoted symbol.
Every `assume` must stand before the first proof step, since a proof is read as an
assumption set together with the steps that refute it; an `assume` after a `step`,
`assume-push` or `step-pop` is refused, where Ethos accepts one anywhere.
`include` and `reference` commands are ignored: Logos has the signature built in, and does not
check the proof against the input problem (see [Reference checking](#reference-checking)).
A `declare-sort` of arity `0` declares an uninterpreted sort; a positive arity declares
a sort constructor. The parser stores each constructor's identity and arity and maps
its ground applications to ordinary uninterpreted sorts. Repeated applications share
the same sort ID, using the same allocator as ordinary sort declarations. Applications
containing datatype parameters stay symbolic until those parameters are instantiated.
The parser retains the applications behind allocated sorts for datatype constructor
inference. The sort of sorts is not itself syntax: `Type` is an ordinary symbol name,
which cvc5 output declares (e.g. proofs from Verus).
A `define` with parameters is a macro, since Eunoia has no lambda: its body is kept as an
s-expression and read again wherever the defined symbol is applied, with the parameters bound
to the arguments given there.  The body is read in the scope of the `define`, not the use
site's: a free name in it means what it meant where the macro was defined, whatever a macro
parameter, a binder or a later declaration binds that name to at the use site, as with SMT-LIB's
`define-fun`.  Consequently a parameter's declared type is not used, an error in the body is
reported at the use site, and a macro sees only the macros defined before it, so a recursive
`define` is rejected. A `define` in a proof must introduce a fresh name, including with
respect to the symbols and macros of the signature. The signature's macros are read in the
signature's scope, each seeing only the signature's macros before it. A `define` without
parameters is read where it is given.
Datatypes may be mutually recursive.  The generic parser reads parametric datatypes (a
non-zero arity with `par` bodies) for a calculus that supplies the hooks of `DatatypeOps`:
the parameters are read as `mkParam`, and each use of a generic sort, constructor or selector
is handed to `elaborate` (or `ascribe`, for `as`). The datatypes of one block must have
distinct names and may have different arities, including zero. As SMT-LIB requires, a
datatype of the block is applied to as many arguments as its arity, and those arguments
do not mention the block, so
`(List (List X))` is refused in the declaration of `List`; nor may it be nested in an earlier
parametric datatype, as in `(List Tree)`. Otherwise its arguments are arbitrary: the
parameters in another order, a ground sort such as `(L Int)` inside `L`, or a larger sort.
The one block SMT-LIB allows that the parser refuses is one where an instance needs
infinitely many others, such as `N` with a field `(N (Option X))`: the parser builds every
instance it needs, so it cannot represent one. A block is refused when a parameter flows,
through an argument larger than itself, around a cycle of references back to itself
(`checkRegular` in `Logos/Parser/Core.lean`), which is exactly the case where the instances
are infinite. In particular, a block where each argument of a datatype of the block is a
parameter or a ground sort is always accepted. A sort given to `declare-const` or
`declare-fun` that applies a parametric sort to too few or too many arguments is refused.
The shared elaboration in `Logos/Parser/Datatypes.lean` supplies these hooks and infers
constructor instances from arguments and selector instances from their operand's type.
Parameter lists and datatype templates live in parser metadata, with no parametric
datatype constructor in `Eo.Term`. The parser instantiates sort applications as it reads
them, so assumptions and proof commands contain monomorphic declarations. If parameters
remain unresolved when reading an assumption or proof command, the parser reports an error.
An ambiguous constructor such as `nil` needs an ascription such as `(as nil (List Int))`.
Instantiating `(A Int Bool)` first finds the instances it needs, by instantiating the
fields of each instance found until no new one appears, and then declares them: instances
that refer to each other in a cycle form one block, and a block is declared after the
blocks it refers to. In the block `((A 2) (B 2))` with fields `(B Y X)` and `(A Y X)`,
`(A Int Bool)` and `(B Bool Int)` form one block; in `L` with a field `(L Int)`, `(L Bool)`
refers to a separate, earlier block for `(L Int)`. A datatype of arity zero in a
parametric block has one instance, declared with the block.
Each instance receives a name of the form `.par_1_P`, numbered in the order instances are
found. Its identity is cached by the declaration block, the datatype and the complete list
of type arguments, including unused parameters: `(P Int)` and `(P Bool)` remain distinct
even if their fields have identical types. Every instance found by one instantiation is
registered, so a later application of another datatype of the block at the same arguments
reuses it, and their recursive references, constructors and selectors use the generated
names. The parser retains the template and arguments for constructor inference;
open applications in templates are named only after their arguments are ground.
To prevent collisions, source datatype names beginning with `.` acquire one extra
leading dot internally. This also applies to their recursive references and does
not change how those names are written in proof files.
`Spec.lean` translates those declarations directly;
it does not instantiate parametric datatypes. Clients constructing EO terms without the
parser must supply the instantiated declarations themselves.
The order of a `declare-datatypes` block matters: the specification witnesses a datatype only
through references to entries declared *later* in its block (`smt_type_default` and
`smt_inhabited_type`, `docs/smt-model-definitions.tex`), so a block declaring a datatype before the ones witnessing
it has no well-formed type at all.  The parser therefore reorders a block that was not written
that way, by decreasing rank in the saturation `productiveOrder` describes, which leaves a
block that is already productive exactly as it was.  A block denotes the same datatypes
however it is sorted, so this is the order and nothing else; but it is the parser that says so,
and the parser is not verified.  The native front end (`docs/lean-native-proofs.md`) does not
go through here and is not normalized: a script names its declaration block directly, and one
not in a productive order is reported `incomplete`.
The conclusion a `step` or `step-pop` may state is read as a term and, as in Ethos, checked
against the one its rule derives: the parser emits the calculus's `check_proven` command
(`Commands.checkProven`) after the step, which leaves the checker stuck unless the two are
the same term.  A configuration without that command reads the conclusion and drops it,
so a malformed conclusion is refused but a well-formed wrong one is not.

## Terms

An expression headed by `_` uses indexed-operator syntax when a matching indexed declaration
exists (for example, `(_ extract 1 0)`); otherwise `_` is a higher-order application marker,
so `(_ BitVec 4)` is equivalent to `(BitVec 4)`.
Parameterized operators also accept Eunoia's flat application syntax, which is what cvc5 emits:
for example, `(extract 1 0 x)` is equivalent to `((_ extract 1 0) x)`. SMT-LIB type
ascriptions such as `(as set.empty (Set Int))` supply the ascribed sort as the operator index.
Ordinary qualified identifiers such as `(as x Int)` select the symbol of the given type,
and `((as f Int) x)` can select a function application by its result type. A bare
ascription checks the operator itself, so `(as and Bool)` and `(as or Bool)` are rejected.

In Eunoia, a direct application of a chainable relation to one argument, such as
`(= 7)`, has no pairs to compare and yields the connector's nil (`true` in CPC).
The argument must still have all its datatype parameters resolved. A partial
application such as `(_ = 7)` is rejected. The SMT-LIB reader (`readInputs`)
requires at least two operands for a chainable relation.

As in Ethos, a proof has no `let`: `let` is an ordinary symbol, so `(let ((y t)) b)` is
refused, even if the proof declares a `let`.  Ethos's `eo::define` is refused as well, as is
every `eo::` symbol.  Shared subterms are written with `define`.
A reference input is the exception, as in Ethos, which lexes `let` in a reference file:
`Logos.Parser.parseProofWithReference` reads the commands a reference translates to with
SMT-LIB's `let` (parallel bindings, scoped to the body, substituted as terms), and then the
proof, in the state they leave, without it.  There `|let|` keeps its bars, as `|par|` does,
and a proof refers to it as `|let|` or `let`, which Ethos reads as one symbol in a proof.
A name bound by a `let`, a binder or a macro parameter opens a scope, as in Ethos: until it
ends, the name denotes its bound term only, and an operator or a macro of that name is hidden.
A reference has declarations and `assume`s only: `define` and proof commands are refused, and the
proof cannot cite the reference's assumptions as premises.
A macro argument is substituted as a term.  Variables are identified by name and type, so
an argument mentioning a bound variable `x`, substituted under a binder of the macro body
that rebinds `x`, is captured by it: after `(define f ((y Int)) (exists ((x Int)) (P y x)))`,
`(exists ((x Int)) (f x))` denotes `∃x.∃x. P x x`.  This is how Ethos reads it, since a
`define` is a macro; SMT-LIB's `define-fun` would rename the inner variable instead.
An operator with Eunoia's `:binder` attribute (`forall` and `exists` in CPC) may be
applied to a sorted variable list, as in `(forall ((x Int) (y Int)) F)`.  As in Ethos,
that denotes `(forall (@list x y) F)`, where each variable is `(@var "x" Int)`, the same
term wherever its name and type are, and is bound in the rest of the application; a
first argument that is not a variable list is an ordinary term.  The configuration
supplies the list constructor (`OpDecl.binder`) and the variables (`Builder.var`).
`lambda` is a binder in CPC too and is read the same way; an application of one is
written `(_ (lambda ((x Int)) t) a)`.
A name may be declared more than once, as SMT-LIB allows, and a proof's own symbol may
carry the name of one of the signature's operators; every declaration of a name is kept,
and a use of it means the reading the calculus gives a type to (`Builder.wellTyped`, which
the datatype elaboration decides with the configuration's type query, `__eo_typeof` in
`Cpc.Parser`).  A name with only one reading is never rejected
this way, so a partially applied operator, which has no type, still parses.  A bound
variable and a macro parameter shadow instead of overloading.

A proof has no annotations. A client reading SMT-LIB text can set `Builder.annotate`
to receive each annotated term `(! t :k v …)` with its attributes. The parser reads
the terms of `:pattern` and `:no-pattern` in the scope of `t` and passes other values
through as written. Attributes introduce no bindings. The builder may ignore
attributes or refuse them as an error of the term.

## Reading SMT-LIB inputs

`Logos.Parser.readInputs` takes a list of declarations, definitions and individual terms.
A client translates script commands to Eunoia commands (for instance, `define-fun` to
`define`) and passes the terms it asserts or queries as separate inputs. A command error
stops the reading. A term error is reported for that input and reading continues. For
example, if the type parameters of `nil` cannot be inferred, supply its sort explicitly
with `(as nil (L Int))`.

Sorts have their own namespace. A variable, constant or function called `Array` leaves
`(Array Int Int)` unchanged in a sort position, including a datatype field or an
`as` expression. A macro can abbreviate a sort when there is no competing sort
declaration or signature operator. The parser uses `Builder.isSort` to distinguish
sorts from terms, including the arguments of a macro. For example, given
`(define emp ((T Type)) (as set.empty (Set T)))`, the call `(emp Int)` uses
`(Set Int)` even if there is a declared sort called `T`. CPC gets `isSort` from
the datatype elaboration layer. Without this test, the parser accepts any macro
argument as a sort and cannot distinguish declarations by namespace.

Clients can translate `define-sort` to `define`. A definition without parameters
gives no result type, so its body can be ambiguous. If `U` names both a sort and
a constant, `(define MyU () U)` makes `MyU` stand for the sort in
`(declare-const z MyU)` and for the constant in a term. The parser resolves both
readings at the definition site. Where both are valid, an existing declaration
of `MyU` keeps priority in its own namespace.

A `let` binds its names in parallel. When a binder reuses an enclosing variable name,
the parser gives the inner variable a fresh name. This prevents capture of variables
in `let` values and macro arguments. For instance,
`(forall ((x Int)) (let ((y x)) (forall ((x Int)) (= x y))))` has the same reading as
`(forall ((x Int)) (forall ((x!1 Int)) (= x!1 x)))`.

## Literals

Literals are lexed by `Logos.Parser.Literal.ofString`, which a configuration only has to map
into its own term language: integers (`12`, `-12`), rationals in both fractional and decimal
form (`1/2`, `-1.25`), bit-vectors in binary and hexadecimal (`#b0110`, `#x1f`) and strings
with the SMT-LIB `""` escape.  A string literal's `\u{d…}` and `\ud₃d₂d₁d₀` escapes are
decoded as well, since they belong to the SMT-LIB theory of strings rather than to its
syntax: `"\u{a}"` is one character, not six.  A malformed escape stands for its own
characters, as in Ethos.  A string literal is read as a list of code points rather than a
Lean `String`, because SMT-LIB's alphabet (`0` to `0x2FFFF`) includes the surrogates `0xd800`
to `0xdfff`, which a Lean `Char` cannot be: `"\u{d800}"` is the one character 55296.

`readInputs` also sends SMT-LIB's indexed constants to `Builder.literal`. For example,
`(_ bv5 8)` gives the same bit-vector as `#x05`, and `(_ char #x41)` the same string as
`"A"`. The [bit-vector value](https://smt-lib.org/logics-all.shtml#QF_BV) must fit in
the given positive width. A [character index](https://smt-lib.org/theories-UnicodeStrings.shtml)
has one to five hexadecimal digits and denotes a code point below `0x30000`.

## Reference checking

Logos does not implement reference checking, intentionally, as it is not intended to be a
feature complete proof checker. Reference checking is left to Pathos and Kairos.  Questions
about how an SMT-LIB input is read therefore fall to them and not to Logos, for instance
whether an input whose `let` values would be captured by a binder was read correctly.
`parseProofWithReference` substitutes a `let` value as a term, so a value mentioning a bound
variable `x`, used under a binder that rebinds `x`, is captured, as in Ethos; a reference
checker that needs SMT-LIB's reading refuses such an input itself.
