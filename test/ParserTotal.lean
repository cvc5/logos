import Lean
import Cpc.Parser

/-!
Nothing the parser uses may be `partial`, so that a client can prove what it
reads.  Lean makes a `partial` function an `opaque` constant, about which nothing
can be proved, nor about a function that calls it.

Searching for the word is not enough, since the function may be a library's
(`Std.Internal.Parsec.many`) or generated (`deriving BEq` for `Logos.Sexp`).  So
this visits every constant the parser's entry points depend on.
-/

open Lean

namespace Logos.Parser.Tests

/-- The opaque constants of Lean's library that the parser may depend on. -/
private def allowed : List Name := [
  -- How `Std.Internal.Parsec.String.Parser.run` writes the offset of a lexical
  -- error.  Nothing else depends on it, so only the text of that error is opaque.
  `Std.Format.be, `String.Internal.append, `String.Internal.length, `String.Internal.pushn,
  -- The hash of a string.  The lemmas about hash tables hold for any hash function.
  `String.hash,
  -- The number of bits of a `USize`, from the hash tables.
  `System.Platform.getNumBits,
  -- Both from the iterators of `String.toNat?` and `String.toInt?`, whose results
  -- are described in `Std.Data.String.ToNat` and `Std.Data.String.ToInt`.
  `Std.Internal.idOpaque,
  `WellFounded.opaqueFix]

private def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/--
The constants that `roots` depend on through definitions, each with one that uses
it.  Theorems are not entered.
-/
private def reachable (env : Environment) (roots : List Name) : NameMap Name := Id.run do
  let mut todo := roots.map fun r => (r, r)
  let mut seen : NameMap Name := {}
  while true do
    let (c, user) :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c user
    if let some (.defnInfo v) := env.find? c then
      todo := v.value.getUsedConstants.toList.map (·, c) ++ todo
  return seen

run_cmd do
  let env ← getEnv
  let roots := [``Eo.parseProof, ``Eo.parseProofWithReference,
    ``Logos.Parser.parseProofWithDeclarations, ``Logos.Parser.readInputs]
  let seen := reachable env roots
  -- The search is of no use if it does not enter the parser.
  for c in [``Logos.Parser.parseTermCore, ``Logos.Sexp.Parser.skipMisc] do
    unless seen.contains c do throwError "the search did not reach {c}"
  for (c, user) in seen do
    match env.find? c with
    | some (.opaqueInfo _) =>
      unless allowed.contains (privateToUserName c) do
        throwError "the parser depends on {c}, used by {user}, which is opaque: is it partial?"
    | some (.axiomInfo _) =>
      unless standardAxioms.contains c do
        throwError "the parser depends on the axiom {c}, used by {user}"
    | _ => pure ()

/-!
The functions have the equations and the induction principle that a proof about
them starts from.
-/

-- The induction principle of the term reader, which is one mutual block, and that of
-- the lexer.  Lean makes them on demand, and the kernel checks them only when a
-- theorem uses them.
theorem inductionPrinciples : True := by
  have := @parseSort.mutual_induct
  have := @Sexp.Parser.manySexpsFrom.induct
  trivial

variable {m : Type → Type} [Monad m] {H T R C CL : Type}

example (cfg : Config m H T R C CL) (level : Nat) :
    parseTermCore cfg level (.expr []) = throw "Error: empty s-expression" := by
  rw [parseTermCore]

example (cfg : Config m H T R C CL) (level : Nat) (a : String) :
    parseTermCore cfg level (.atom a) = parseAtom cfg a := by
  rw [parseTermCore]

example (lexLet : Bool) (ss : List Sexp) :
    canonicalSexp lexLet (.expr ss) = .expr (ss.map (canonicalSexp lexLet)) := by
  rw [canonicalSexp]

/--
A function that recurses through a list maps over `List.attach`, which records
that each element is in the list.  In a lawful monad that is the plain map.
-/
example [LawfulMonad m] (cfg : Config m H T R C CL) (level : Nat) (ss : List Sexp) :
    (ss.attach.mapM fun ⟨s, _⟩ => parseTerm cfg level s) = ss.mapM (parseTerm cfg level) := by
  simp

end Logos.Parser.Tests
