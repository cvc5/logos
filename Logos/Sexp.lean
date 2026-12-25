module

/-
Copyright (c) 2021-2022 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Nawrocki, Abdalrhman Mohamed, Henrik Böving
Source: https://github.com/ufmg-smite/lean-smt/blob/main/Smt/Data/Sexp.lean

The AUTHORS and LICENSE referred to above are those of lean-smt; copies are
kept in `licenses/lean-smt-AUTHORS` and `licenses/lean-smt-LICENSE`.

This file has been modified from the original by the Logos authors: it is
placed in the `Logos` namespace, the `ToSexp` class is removed, and `strLit`
is rewritten to preserve `""` escapes inside string literals.
-/

public import Std.Internal.Parsec.String

public section

namespace Logos

/-- The type of S-expressions. -/
inductive Sexp where
  | atom : String → Sexp
  | expr : List Sexp → Sexp
deriving Repr, Inhabited

namespace Sexp

-- `deriving BEq` would make a `partial` function of this, since `Sexp` is a
-- nested inductive type, and Lean could not prove what it returns.
mutual

/-- Whether two s-expressions are equal. -/
def beq : Sexp → Sexp → Bool
  | .atom a, .atom b => a == b
  | .expr xs, .expr ys => beqList xs ys
  | _, _ => false

/-- Whether two lists of s-expressions are equal. -/
def beqList : List Sexp → List Sexp → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqList xs ys
  | _, _ => false

end

instance : BEq Sexp := ⟨beq⟩

mutual

theorem eq_of_beq : ∀ {x y : Sexp}, beq x y = true → x = y
  | .atom _, .atom _, h => by simpa [beq] using h
  | .expr _, .expr _, h => by simpa using eq_of_beqList (by simpa [beq] using h)
  | .atom _, .expr _, h | .expr _, .atom _, h => by simp [beq] at h

theorem eq_of_beqList : ∀ {xs ys : List Sexp}, beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [beqList, Bool.and_eq_true] at h
    rw [eq_of_beq h.1, eq_of_beqList h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [beqList] at h

end

mutual

theorem beq_refl : ∀ x : Sexp, beq x x = true
  | .atom _ => by simp [beq]
  | .expr xs => by simpa [beq] using beqList_refl xs

theorem beqList_refl : ∀ xs : List Sexp, beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [beqList, beq_refl x, beqList_refl xs]

end

instance : LawfulBEq Sexp where
  eq_of_beq := eq_of_beq
  rfl := beq_refl _

def isAtom : Sexp → Bool
  | atom _ => true
  | _      => false

def isExpr : Sexp → Bool
  | expr _ => true
  | _      => false

def serialize : Sexp → String
  | atom s  => s
  | expr ss => "(" ++ (" ".intercalate <| ss.map serialize) ++ ")"

def serializeMany (ss : List Sexp) : String :=
  ss.map serialize |> "\n".intercalate

instance : ToString Sexp :=
  ⟨serialize⟩

namespace Parser

open Std.Internal.Parsec String

/-!
The s-expression grammar.  The token kinds are more or less as in
https://smtlib.cs.uiowa.edu/papers/smt-lib-reference-v2.6-r2021-05-12.pdf:
- parentheses `(`/`)`
- symbols `abc`
- quoted symbols `|abc|`
- string literals `"abc"`
- comments `; abc`

The functions below recurse on the position in the input, and none is `partial`,
so that Lean can prove what they read.  They do not use `many` and its variants
from `Std.Internal.Parsec`, which are `partial`, nor `while`, whose unfolding
lemma (`Lean.Loop.forIn_eq_of_monadTail`) does not apply to `Parsec`.
-/

variable {s : String}

/--
The first position from `p` on that is in neither whitespace nor a comment.
`inComment` says whether `p` is in a comment, which extends to the end of its line.
-/
def skipMisc (inComment : Bool) (p : s.Pos) : s.Pos :=
  if h : p.IsAtEnd then p
  else
    let c := p.get h
    if inComment then skipMisc (c != '\n') (p.next h)
    else if c.isWhitespace then skipMisc false (p.next h)
    else if c == ';' then skipMisc true (p.next h)
    else p
termination_by p

/--
The position after the string literal whose opening quote ends at `p`, or `none`
if it is not closed.  A `""` in it is an escaped quote and does not close it.
-/
def strLitEnd (p : s.Pos) : Option s.Pos :=
  if h : p.IsAtEnd then none
  else if p.get h != '"' then strLitEnd (p.next h)
  else if h' : (p.next h).IsAtEnd then some (p.next h)
  else if (p.next h).get h' == '"' then strLitEnd ((p.next h).next h')
  else some (p.next h)
termination_by p

/--
The position after the quoted symbol whose opening bar ends at `p`, or `none` if
it is not closed.
-/
def quotedSymEnd (p : s.Pos) : Option s.Pos :=
  if h : p.IsAtEnd then none
  else if p.get h == '|' then some (p.next h)
  else quotedSymEnd (p.next h)
termination_by p

/-- Whether `c` may occur in an atom written without delimiters, such as a symbol or a numeral. -/
def isSymChar (c : Char) : Bool :=
  !c.isWhitespace && c != '(' && c != ')' && c != '|' && c != '"' && c != ';'

/-- The first position from `p` on whose character is not one of a symbol (`isSymChar`). -/
def symEnd (p : s.Pos) : s.Pos :=
  if h : p.IsAtEnd then p
  else if isSymChar (p.get h) then symEnd (p.next h)
  else p
termination_by p

theorem le_skipMisc (inComment : Bool) (p : s.Pos) : p ≤ skipMisc inComment p := by
  fun_induction skipMisc inComment p with
  | case1 | case5 => exact Std.le_refl _
  | case2 | case3 | case4 =>
    exact Std.le_trans (Std.le_of_lt String.Pos.lt_next) (by assumption)

theorem le_symEnd (p : s.Pos) : p ≤ symEnd p := by
  fun_induction symEnd p with
  | case1 | case3 => exact Std.le_refl _
  | case2 _ _ _ ih => exact Std.le_trans (Std.le_of_lt String.Pos.lt_next) ih

theorem lt_strLitEnd {p q : s.Pos} (h : strLitEnd p = some q) : p < q := by
  fun_induction strLitEnd p with
  | case1 => simp at h
  | case2 _ _ _ ih => exact Std.lt_trans String.Pos.lt_next (ih h)
  | case3 | case5 => cases h; exact String.Pos.lt_next
  | case4 _ _ _ _ _ ih => exact Std.lt_trans String.Pos.lt_next_next (ih h)

theorem lt_quotedSymEnd {p q : s.Pos} (h : quotedSymEnd p = some q) : p < q := by
  fun_induction quotedSymEnd p with
  | case1 => simp at h
  | case2 => cases h; exact String.Pos.lt_next
  | case3 _ _ _ ih => exact Std.lt_trans String.Pos.lt_next (ih h)

/--
The position after the atom that starts at `p`, or an error and its position.  An
atom is the text it is written with, so a string literal keeps its quotes and
each `""` escape in it, and a quoted symbol its bars.
-/
def atomEnd (p : s.Pos) : Except (s.Pos × Error) {q : s.Pos // p < q} :=
  if h : p.IsAtEnd then .error (p, .eof)
  else
    if p.get h == '"' then
      match h' : strLitEnd (p.next h) with
      | some q => .ok ⟨q, Std.lt_trans String.Pos.lt_next (lt_strLitEnd h')⟩
      | none => .error (s.endPos, .eof)
    else if p.get h == '|' then
      match h' : quotedSymEnd (p.next h) with
      | some q => .ok ⟨q, Std.lt_trans String.Pos.lt_next (lt_quotedSymEnd h')⟩
      | none => .error (s.endPos, .eof)
    else if isSymChar (p.get h) then
      .ok ⟨symEnd (p.next h), Std.lt_of_lt_of_le String.Pos.lt_next (le_symEnd _)⟩
    else .error (p, .other "condition not satisfied")

def atom : Parser Sexp := fun ⟨s, p⟩ =>
  match atomEnd p with
  | .ok q => .success ⟨s, q⟩ (.atom (s.extract p q))
  | .error (q, e) => .error ⟨s, q⟩ e

/--
Read s-expressions from `p` on, up to the end of the input or a `)` that closes
none of them.  `curr` are the ones read in the innermost open list, and `stack`
those of the lists around it, all in reverse.
-/
def manySexpsFrom (p : s.Pos) (stack : List (List Sexp)) (curr : List Sexp) :
    ParseResult (List Sexp) (Sigma String.Pos) :=
  let q := skipMisc false p
  if h : q.IsAtEnd then
    if stack.isEmpty then .success ⟨s, q⟩ curr.reverse
    else .error ⟨s, q⟩ (.other "expected ')'")
  else if q.get h == '(' then manySexpsFrom (q.next h) (curr :: stack) []
  else if q.get h == ')' then
    match stack with
    | [] => .success ⟨s, q⟩ curr.reverse
    | outer :: stack => manySexpsFrom (q.next h) stack (.expr curr.reverse :: outer)
  else
    match atomEnd q with
    | .ok ⟨r, _⟩ => manySexpsFrom r stack (.atom (s.extract q r) :: curr)
    | .error (r, e) => .error ⟨s, r⟩ e
termination_by p
decreasing_by
  all_goals have := le_skipMisc false p
  · exact Std.lt_of_le_of_lt this String.Pos.lt_next
  · exact Std.lt_of_le_of_lt this String.Pos.lt_next
  · exact Std.lt_of_le_of_lt this (by assumption)

/--
Parse all the s-expressions in the given string. For example, `"(abc) (def)"`
contains two. Note that the string may contain extra data, but parsing will
always succeed.
-/
def manySexps : Parser (List Sexp) := fun ⟨_, p⟩ => manySexpsFrom p [] []

def expr : Parser Sexp := do
  skipChar '('
  let sexps ← manySexps
  skipChar ')'
  return Sexp.expr sexps

/--
Parse a single s-expression. Note that the string may contain extra data, but
parsing will succeed as soon as a single s-expr is complete.
-/
def sexp : Parser Sexp :=
  atom <|> expr

/--
Parse all the s-expressions in the given string. For example, `"(abc) (def)"`
contains two. Parsing fails if there is any extra data after the last s-expr.
-/
def manySexps! : Parser (List Sexp) := do
  let sexps ← manySexps
  eof
  return sexps

/--
Parse a single s-expression. Parsing fails if there is any extra data after the
s-expr.
-/
def sexp! : Parser Sexp := do
  let s ← sexp
  eof
  return s

end Sexp.Parser

end Logos
