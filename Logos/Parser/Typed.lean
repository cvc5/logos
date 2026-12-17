module

public section

/-!
Terms with their types, for a calculus whose `Builder` types the terms it
builds.

The parser asks for the type of a term it has built, to choose between the
meanings of an overloaded name (`Builder.wellTyped`) and to elaborate datatypes,
and the term may be large: typing it from scratch each time would retype it in
full.  A `Typed` term carries its type, computed at most once and from the types
of its parts.  The type of an application is that of its *skeleton*: the
application with each argument whose value typing does not inspect replaced by
a small term of the same type (`Typing.placeholder`).
-/

namespace Logos.Parser

/-- How a calculus types its terms, for `Typed`. -/
structure Typing (T : Type) where
  typeOf : T → T
  /-- The application of a term to one argument. -/
  apply : T → T → T
  /--
  Whether typing an application inspects the *value* of an argument of the given
  type, which its skeleton then keeps, rather than only its type; in CPC, a type
  or the list of variables a binder binds.
  -/
  inspects : T → Bool
  /-- A small term of the given type, which typing cannot tell from any other. -/
  placeholder : T → T

/-- A term, with the skeleton its type is computed from and its type, each computed at most once. -/
structure Typed (T : Type) where
  value : T
  skel : Thunk T
  type : Thunk T

namespace Typed

variable {T : Type}

instance [BEq T] : BEq (Typed T) := ⟨fun a b => a.value == b.value⟩

instance [Inhabited T] : Inhabited (Typed T) := ⟨⟨default, Thunk.pure default, Thunk.pure default⟩⟩

/-- A term that is its own skeleton. -/
def ofTerm (typing : Typing T) (t : T) : Typed T :=
  ⟨t, Thunk.pure t, Thunk.mk fun _ => typing.typeOf t⟩

/-- The application of `f` to `a`, typed from the skeleton of `f` and the type of `a`. -/
def app (typing : Typing T) (f a : Typed T) : Typed T :=
  let skel : Thunk T := Thunk.mk fun _ =>
    let ty := a.type.get
    typing.apply f.skel.get (if typing.inspects ty then a.value else typing.placeholder ty)
  ⟨typing.apply f.value a.value, skel, Thunk.mk fun _ => typing.typeOf skel.get⟩

end Typed

end Logos.Parser
