# How the correctness proof reaches the executable

The front page's [Correctness](../README.md#correctness) section says what
Logos's correctness theorem establishes, what it relies on, and what lies outside
it. This page says how the proof is put together: how the theorem about the
checker becomes a theorem about the `logos` executable, how the side conditions
are decided, and how the proof is divided by rule.

## The checker theorem

The correctness proof for the checker lives in `Cpc/Proofs/Checker.lean`. Its
final theorem, `correct___eo_is_refutation`, is stated about an assumption list
`F`, a command list, and two side conditions (`TranslatableAssumptionList F` and
`CmdListTranslationOk`, defined in `Cpc/TranslationChecks.lean`, which restrict
the proof to terms the SMT-LIB formalization gives a meaning to). Its conclusion
is about `argListAssumes F`, the conjunction of that list.

## From the theorem to the executable

Three further files connect that statement to what the executable actually
runs, so that the `correct` it prints is the theorem's conclusion rather than an
informal argument about it:

- `Cpc/Api.lean` is everything `logos` does with a proof file, as one function
  `Eo.logos_check_proof : String -> Except String Verdict`: parse the text, then
  run the three checks that stand for the theorem's hypotheses — the refutation
  check and the two side conditions.
- `Cpc/ApiChecks.lean` proves that each check gives the component it stands for.
  In particular it proves that folding the guarded assumption push over the
  parser's list builds the same state as `__eo_invoke_assume_list` on the
  corresponding `CArgList`, which is what lets the executable use a fold
  (constant stack) rather than a recursion over the list.
- `Cpc/ApiCorrect.lean` assembles those into `correct___logos_check_proof`,
  stated about the text of a proof file (see
  [the front page](../README.md#from-the-theorem-to-the-executable) for its
  statement).

`Main.lean` reads the file, prints the verdict and picks an exit status; it also
explains `incorrect` and `incomplete` verdicts on stderr.

## The side conditions

The side conditions are not re-implemented for the executable to run: they are
the predicates of `Cpc/TranslationChecks.lean`, and that file also derives the
`Decidable` instances that decide them, so the per-rule conditions the rule
proofs assume and the ones the executable checks are one definition, written
down once.

The side conditions are *checked at run time*: computing them needs the static
interface's `__eo_to_smt` and SMT typing functions. These live in `SmtSyntax`,
`SmtTyping`, and `SmtTranslate`, which contain no semantic values, model
evaluator, or external mathematical dependencies. Type inhabitation is a
structural predicate; `Proofs/StaticTyping.lean` proves that it holds exactly
when the semantic default generator constructs a value, and that on well-formed
types this value has the requested type. The proof rules remain syntactic
manipulations.

A proof that Logos accepts but whose side conditions fail is reported as
`incomplete` rather than `correct`. The parser normalizes datatype instances and
uninterpreted sort applications before these checks; clients constructing EO
terms directly must supply the instantiated types themselves.

## How the proof is divided by rule

The proof of the core checker is agnostic to the proof rules being used: the
core definition of Logos and its correctness do not depend on the particular
rules of the calculus. The proofs of correctness of each proof rule are in
`Cpc/Proofs/Rules/`. The dispatcher that case splits on these rules is in
`Cpc/Proofs/RuleLemmas.lean`, which is also generated from the calculus.
[`modularity.md`](modularity.md) says how far that separation goes.
