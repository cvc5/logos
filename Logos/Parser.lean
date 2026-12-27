module

/-
The shared proof parser. `Core` implements the grammar; `Datatypes` elaborates
datatype templates and sort constructors and provides the `parseProof` entry point;
`Typed` keeps the types of the terms a typed calculus builds.
-/

public import Logos.Parser.Datatypes
import all Logos.Parser.Datatypes
public import Logos.Parser.Typed
import all Logos.Parser.Typed
