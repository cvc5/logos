module

public import Cpc.SmtTranslate
import all Cpc.SmtTranslate
public import Cpc.Logos
import all Cpc.Logos
public import Cpc.CmdTranslation
import all Cpc.CmdTranslation

@[expose] public section

open Eo
open SmtEval
open Smtm

/--
The conjunction of an input assumption list, as one term.

The checker takes a proof's assumptions as a `CArgList` and pushes them one at a
time, so nothing it runs builds this term.  Soundness is a statement about the
formula those assumptions stand for, and that is this `and`-chain: it is what
`stateAssumes` reads back off the state `__eo_invoke_assume_list` builds from the
list (`stateAssumes_invoke_assume_list`, `Proofs/CheckerState.lean`), and it is
the term `correct___eo_is_refutation` concludes about.

The head of the list is the outermost conjunct because `__eo_invoke_assume_list`
pushes it last, which is where `stateAssumes` then finds it.
-/
def argListAssumes : CArgList -> Term
  | CArgList.nil => Term.Boolean true
  | CArgList.cons A as =>
      Term.Apply (Term.Apply (Term.UOp UserOp.and) A) (argListAssumes as)

/-- Predicate asserting that translating an EO term yields a non-`None` SMT term. -/
def eoHasSmtTranslation (t : Term) : Prop :=
  __smtx_typeof (__eo_to_smt t) ≠ SmtType.None

/-- Predicate asserting that every element of an EO list has an SMT translation. -/
def EoListAllHaveSmtTranslation : Term -> Prop
  | Term.__eo_List_nil => True
  | Term.Apply (Term.Apply Term.__eo_List_cons t) ts =>
      eoHasSmtTranslation t ∧ EoListAllHaveSmtTranslation ts
  | _ => False

/-! ## The side conditions, as the generated checks

What each rule asks of its arguments is no longer written here. `ethos-eoc`
infers it from the types the rule declares its arguments at (`list` for an
`@List`, `type` for a `Type`, `term` otherwise), the semantics of the calculus,
`install/defs/Cpc.eos`, says what no type says with
`define-rule <rule> :args (<kind> ...)`, and both are compiled into
`__eo_translatable_rule_args` of the generated `Cpc/CmdTranslation.lean`, beside
the other translation checks (`__eo_translatable_term`, `__eo_translatable_list`,
`__eo_translatable_args`, `__eo_translatable_cmd`, ...).  The predicates below
are those generated checks read as propositions, under the names the soundness
statement and the rule proofs use for them.
-/

/-- Predicate asserting that every argument in a checker argument list is translation-safe. -/
def cArgListTranslationOk (args : CArgList) : Prop :=
  __eo_translatable_args args = true

/-- Predicate asserting that a checker command meets the translation side conditions used by the rule proofs. -/
def cmdTranslationOk (c : CCmd) : Prop :=
  __eo_translatable_cmd c = true

/--
Every entry of an input assumption list has an SMT translation: the first side
condition of `correct___eo_is_refutation`.

A proof's input assumptions reach the checker as a `CArgList`, the same list type
a rule's arguments come in, so this is `cArgListTranslationOk` under the name the
soundness statement uses for it rather than a second copy of it.
-/
abbrev TranslatableAssumptionList : CArgList -> Prop := cArgListTranslationOk

/-- Inductive predicate asserting that every command in a checker command list satisfies `cmdTranslationOk`. -/
inductive CmdListTranslationOk : CCmdList -> Prop
  | nil : CmdListTranslationOk CCmdList.nil
  | cons (c : CCmd) (cs : CCmdList) :
      cmdTranslationOk c ->
      CmdListTranslationOk cs ->
      CmdListTranslationOk (CCmdList.cons c cs)

/-! ## Deciding the side conditions

The executable has to decide the predicates above at run time: `Cpc/Api.lean`
runs `decide (cmdTranslationOk c)` and `decide (eoHasSmtTranslation A)` on the
parser's output, and `Cpc/ApiChecks.lean` turns those into the hypotheses of
`correct___eo_is_refutation`.

`cArgListTranslationOk` and `cmdTranslationOk` are a generated `Bool` being
`true`, so they are decided by evaluating it; there is no second copy of the
per-rule side conditions here to keep in sync with the generated one.
-/

/-- Decides `eoHasSmtTranslation`. -/
instance instDecidableEoHasSmtTranslation (t : Term) : Decidable (eoHasSmtTranslation t) := by
  unfold eoHasSmtTranslation; infer_instance

/-- Decides `cArgListTranslationOk`, by running `__eo_translatable_args`. -/
instance instDecidableCArgListTranslationOk (args : CArgList) :
    Decidable (cArgListTranslationOk args) := by
  unfold cArgListTranslationOk; infer_instance

/-- Decides `cmdTranslationOk`, by running `__eo_translatable_cmd`. -/
instance instDecidableCmdTranslationOk (c : CCmd) : Decidable (cmdTranslationOk c) := by
  unfold cmdTranslationOk; infer_instance

/-- Decides `CmdListTranslationOk`. -/
instance instDecidableCmdListTranslationOk :
    (cmds : CCmdList) -> Decidable (CmdListTranslationOk cmds)
  | CCmdList.nil => isTrue CmdListTranslationOk.nil
  | CCmdList.cons c cmds =>
      if hc : cmdTranslationOk c then
        match instDecidableCmdListTranslationOk cmds with
        | isTrue hcs => isTrue (CmdListTranslationOk.cons c cmds hc hcs)
        | isFalse hcs => isFalse fun h => hcs (by cases h; assumption)
      else isFalse fun h => hc (by cases h; assumption)
