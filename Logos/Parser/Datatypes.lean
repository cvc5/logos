module

public import Logos.Parser.Core
import all Logos.Parser.Core

public section

/-!
Shared elaboration of datatypes and uninterpreted sort constructors. A generated parser supplies the
views and constructors of its term representation through `DatatypeTerms`.
-/

namespace Logos.Parser

variable {m : Type → Type} [Monad m] {H T N R C CL : Type} [BEq T] [BEq N]

/-!
Elaboration takes terms apart with the client's `DatatypeTerms.view`, an action
of the monad `m`, so nothing here says that the parts of a term are smaller than
the term.  The functions that follow the structure of a term therefore recurse
on a bound on the number of nested calls, `depth`, and refuse the term with an
error if that runs out: they are not `partial`, so that Lean can prove what they
return, and they never return a wrong term.  The bound they are called with,
`maxDepth`, is more than the stack has room for.
-/

/-- The bound on nested calls that elaboration starts with. -/
private def maxDepth : Nat := 4294967296

/-- The error for a term nested more deeply than `maxDepth`. -/
private def nestingError : String := "Error: a sort or a term is nested too deeply"

private def mapFieldsM {n : Type → Type} [Monad n] (f : T → n T) (dd : DatatypeBlock T N) :
    n (DatatypeBlock T N) :=
  dd.mapM fun (s, d) => return (s, ← d.mapM (·.mapM f))

private def paramName (repr : DatatypeTerms m T) (k : Nat) : repr.Name :=
  repr.name ("@p" ++ toString k)

-- Keep source datatype names out of the generated `.par_` namespace. Doubling
-- the first dot is injective, including for names already starting with `..`.
private def sourceName (repr : DatatypeTerms m T) (s : String) : repr.Name :=
  repr.name (if s.startsWith "." then "." ++ s else s)

private def appSpine (repr : DatatypeTerms m T) :
    (depth : Nat) → DatatypeTermView m T repr.Name → List T →
      ExceptT String m (T × List T)
  | 0, _, _ => throw nestingError
  | n + 1, .apply f a, args => do appSpine repr n (← repr.view f) (a :: args)
  | _ + 1, f, args => return (← repr.build f, args)

private def subst (repr : DatatypeTerms m T) (templates : List T)
    (p : repr.Name) (a : T) :
    (depth : Nat) → DatatypeTermView m T repr.Name → ExceptT String m T
  | 0, _ => throw nestingError
  | _ + 1, .ref q => if p == q then pure a else repr.build (.ref q)
  | n + 1, .datatype s dd => do
      let t ← repr.build (.datatype s dd)
      if templates.contains t then return t
      repr.build (.datatype s (← mapFieldsM (fun t => do
        subst repr templates p a n (← repr.view t)) dd))
  | n + 1, .apply t u => do
      repr.build (.apply (← subst repr templates p a n (← repr.view t))
        (← subst repr templates p a n (← repr.view u)))
  | n + 1, .constructorType t u => do
      repr.build (.constructorType (← subst repr templates p a n (← repr.view t))
        (← subst repr templates p a n (← repr.view u)))
  | _ + 1, t => repr.build t

-- Replace the references `σ` names by their types, without entering datatypes:
-- a built instance is closed, and a reference inside it is to its own block.
private def closeRefs (repr : DatatypeTerms m T) (σ : List (repr.Name × T)) :
    (depth : Nat) → DatatypeTermView m T repr.Name → ExceptT String m T
  | 0, _ => throw nestingError
  | _ + 1, .ref q => match σ.find? (·.1 == q) with
    | some (_, t) => pure t
    | none => repr.build (.ref q)
  | n + 1, .apply t u => do
      repr.build (.apply
        (← closeRefs repr σ n (← repr.view t)) (← closeRefs repr σ n (← repr.view u)))
  | n + 1, .constructorType t u => do
      repr.build (.constructorType
        (← closeRefs repr σ n (← repr.view t)) (← closeRefs repr σ n (← repr.view u)))
  | _ + 1, t => repr.build t

-- Open arguments may use the same canonical parameter names as the template.
private def substs (repr : DatatypeTerms m T) (templates : List T)
    (names : List repr.Name) (args : List T) (body : T) : ExceptT String m T := do
  let fresh := names.zipIdx.map fun (_, i) => repr.name ("@inst" ++ toString i)
  let body ← (names.zip fresh).foldlM
    (fun t (p, q) => do
      subst repr templates p (← repr.build (.ref q)) maxDepth (← repr.view t)) body
  (fresh.zip args).foldlM (fun t (p, a) => do
    subst repr templates p a maxDepth (← repr.view t)) body

-- Rename references belonging to this block. Nested datatype declarations bind
-- their own references and must not be traversed.
private def renameRefs (repr : DatatypeTerms m T)
    (renames : List (repr.Name × repr.Name)) :
    (depth : Nat) → DatatypeTermView m T repr.Name → ExceptT String m T
  | 0, _ => throw nestingError
  | _ + 1, .ref p => repr.build (.ref ((renames.find? (fun (q, _) => p == q)).map Prod.snd |>.getD p))
  | n + 1, .apply f a => do
      repr.build (.apply (← renameRefs repr renames n (← repr.view f))
        (← renameRefs repr renames n (← repr.view a)))
  | n + 1, .constructorType f a => do
      repr.build (.constructorType (← renameRefs repr renames n (← repr.view f))
        (← renameRefs repr renames n (← repr.view a)))
  | _ + 1, t => repr.build t

private def renameBlock (repr : DatatypeTerms m T) (dd : DatatypeBlock T repr.Name)
    (names : List repr.Name) : ExceptT String m (DatatypeBlock T repr.Name) :=
  let renames := (dd.map Prod.fst).zip names
  (dd.zip names).mapM fun ((_, d), name) => do
    return (name, ← d.mapM (·.mapM fun t => do renameRefs repr renames maxDepth (← repr.view t)))

/--
What a generic form stands for: a sort, constructor or selector of a parametric
datatype, with the datatype's parameters, its template sort, and the source name
and arity of each datatype of its block; or a sort constructor of an arity.
-/
private inductive Generic (T N : Type) where
  | datatype : List N → T → List (String × Nat) → Generic T N
  | sort : Nat → Generic T N

/--
A term with the generic forms it contains, each with what it stands for: a term
is resolved, and leaves the parser, only when it contains none.
-/
private structure ElaboratedTerm (T N : Type) where
  value : T
  generics : List (T × Generic T N)

private abbrev TermElaborationM (m : Type → Type) (T N : Type) :=
  ElaborationM m (ElaboratedTerm T N)

-- Recursive datatype references are closed within their declaration block.
private def closedType (repr : DatatypeTerms m T) (bound : List repr.Name) :
    (depth : Nat) → DatatypeTermView m T repr.Name → ExceptT String m Bool
  | 0, _ => throw nestingError
  | _ + 1, .ref p => pure (bound.contains p)
  | n + 1, .apply f a | n + 1, .constructorType f a => do
      if !(← closedType repr bound n (← repr.view f)) then return false
      closedType repr bound n (← repr.view a)
  | n + 1, .datatype _ dd => do
      let bound := dd.map (·.1) ++ bound
      dd.allM fun (_, d) => d.allM fun c => c.allM fun t => do
        closedType repr bound n (← repr.view t)
  | _ + 1, _ => pure true

/-- Whether `a` is a closed type: what a datatype or a sort constructor may be applied to. -/
private def closedSort (repr : DatatypeTerms m T) (b : Builder m H T) (a : T) :
    ExceptT String m Bool := do
  if !(← closedType repr [] maxDepth (← repr.view a)) then return false
  return b.isType (← repr.typeOf a)

/-- A block of parametric datatypes being instantiated by `instanceOf`. -/
private structure Template (T N : Type) where
  /-- The block, with its datatypes under their internal names. -/
  dd : DatatypeBlock T N
  /-- The source name and arity of each datatype of the block. -/
  info : List (String × Nat)
  /-- The template sorts of the proof, which substitution does not enter. -/
  templates : List T

/-- The template sort of the `k`-th datatype of `tpl`, applied to `args`. -/
private def Template.app (repr : DatatypeTerms m T) (tpl : Template T repr.Name)
    (k : Nat) (args : List T) : m T := do
  let sort ← match tpl.dd[k]? with
    | some (name, _) => repr.build (.datatype name tpl.dd)
    | none => pure repr.stuck
  args.foldlM (fun f a => repr.build (.apply f a)) sort

/-- The parameters of the `k`-th datatype of `tpl`, as its fields write them. -/
private def Template.params (repr : DatatypeTerms m T) (tpl : Template T repr.Name) (k : Nat) :
    List repr.Name :=
  (List.range ((tpl.info[k]?.map (·.2)).getD 0)).map (paramName repr)

/--
The instances one call of `instanceOf` discovers, numbered in the order they are
found: each one's datatype position and arguments, its name, and the instances
its fields refer to.
-/
private structure Explore (T N : Type) where
  keys : Array (Nat × List T) := #[]
  names : Array N := #[]
  edges : Array (List Nat) := #[]
deriving Inhabited

private abbrev ExploreM (m : Type → Type) (T N : Type) :=
  StateT (Explore T N) (TermElaborationM m T N)

/-- A bound on the instances one instantiation may discover; `checkRegular` keeps it finite. -/
private def maxInstances : Nat := 10000

/-- The positions reachable from `i` along `edges`, including `i`. -/
private def reachable (edges : Array (List Nat)) (i : Nat) : List Nat :=
  go (edges.size + 1) [i] [i]
where
  go : Nat → List Nat → List Nat → List Nat
    | 0, _, seen => seen
    | fuel + 1, frontier, seen =>
      let next := (frontier.flatMap (edges.getD · [])).eraseDups.filter (!seen.contains ·)
      if next.isEmpty then seen else go fuel next (seen ++ next)

mutual
-- Open applications remain symbolic in datatype templates. Ground datatype
-- applications are instantiated by `instanceOf`, keyed by the template and *all*
-- arguments; ground uninterpreted applications get an ordinary sort from the
-- same table.
private def normalizeSort (repr : DatatypeTerms m T) (b : Builder m H T) :
    (depth : Nat) → DatatypeTermView m T repr.Name → TermElaborationM m T repr.Name T
  | 0, _ => throw nestingError
  | n + 1, .apply f a => do
      let f ← normalizeSort repr b n (← repr.view f)
      let a ← normalizeSort repr b n (← repr.view a)
      let t ← repr.build (.apply f a)
      let (head, args) ← (appSpine repr maxDepth (← repr.view t) [] : ExceptT String m _)
      let state ← get
      if let some (_, ty) := state.instances.find? (fun (app, _) => app.value == t) then
        return ty.value
      if let some template := state.datatypes.find? (fun d => d.value == head) then
        if let [(_, .datatype params _ info)] := template.generics then
          if args.length == params.length && (← (args.allM (closedSort repr b) : ExceptT String m _)) then
            if let .datatype s dd ← repr.view head then
              if let some j := dd.findIdx? (·.1 == s) then
                let tpl := { dd, info, templates := state.datatypes.map (·.value) }
                return ← instanceOf repr b tpl n j args
      if let some (_, arity) := state.constructors.find? (fun (c, _) => c.value == head) then
        if args.length == arity && (← (args.allM (closedSort repr b) : ExceptT String m _)) then
          let ty ← b.usort (state.count + 1)
          modify fun s => { s with
            count := state.count + 1,
            instances := (⟨t, []⟩, ⟨ty, []⟩) :: s.instances }
          return ty
      return t
  | n + 1, .datatype s dd => do
      let t ← repr.build (.datatype s dd)
      let state ← get
      -- The template of an arity-zero member of a parametric block stands for
      -- its one instance, built with the block (`datatypeBindings`).
      if let some (_, ty) := state.instances.find? (fun (app, _) => app.value == t) then
        return ty.value
      if state.datatypes.any (fun d => d.value == t) then return t
      let dd ← dd.mapM fun (name, d) => do
        let d ← d.mapM fun c => c.mapM fun t => do normalizeSort repr b n (← repr.view t)
        return (name, d)
      repr.build (.datatype s dd)
  | n + 1, .constructorType t u => do
      repr.build (.constructorType
        (← normalizeSort repr b n (← repr.view t)) (← normalizeSort repr b n (← repr.view u)))
  | _ + 1, t => repr.build t

/--
What a field refers to with the `k`-th datatype of `tpl` applied to `args`: the
instance, if it was built before, and otherwise a reference to the instance
being discovered, which is numbered if it is new.  `src` is the instance whose
field this is.
-/
private def refInstance (repr : DatatypeTerms m T) (b : Builder m H T)
    (tpl : Template T repr.Name) (depth : Nat) (src : Option Nat) (k : Nat) (args : List T) :
    ExploreM m T repr.Name T := do
  let n + 1 := depth | throw nestingError
  let args ← args.mapM fun a => do StateT.lift (normalizeSort repr b n (← repr.view a))
  let app ← (tpl.app repr k args : m _)
  if let some (_, ty) := (← StateT.lift get).instances.find? (fun (a, _) => a.value == app) then
    return ty.value
  let idx ← match (← get).keys.findIdx? (· == (k, args)) with
    | some idx => pure idx
    | none => do
      let id ← StateT.lift (modifyGet fun s =>
        (s.datatypeInstanceCount + 1, { s with datatypeInstanceCount := s.datatypeInstanceCount + 1 }))
      let name := repr.name (s!".par_{id}_" ++ (tpl.info[k]?.map (·.1)).getD "")
      modifyGet fun ex => (ex.keys.size,
        { ex with keys := ex.keys.push (k, args), names := ex.names.push name, edges := ex.edges.push [] })
  if let some src := src then
    modify fun ex => { ex with edges := ex.edges.modify src (idx :: ·) }
  repr.build (.ref ((← get).names.getD idx (repr.name "")))

/-- Replace each reference to a datatype of `tpl` in a field of instance `src` (`refInstance`). -/
private def replaceRefs (repr : DatatypeTerms m T) (b : Builder m H T)
    (tpl : Template T repr.Name) (src : Nat) (depth : Nat)
    (view : DatatypeTermView m T repr.Name) : ExploreM m T repr.Name T := do
  let n + 1 := depth | throw nestingError
  let (head, args) ← (appSpine repr maxDepth view [] : ExceptT String m _)
  if let .ref q ← repr.view head then
    if let some k := tpl.dd.findIdx? (·.1 == q) then
      if args.length == (tpl.params repr k).length then
        return ← refInstance repr b tpl n (some src) k args
  match view with
  | .apply f a =>
    repr.build (.apply (← replaceRefs repr b tpl src n (← repr.view f))
      (← replaceRefs repr b tpl src n (← repr.view a)))
  | .constructorType f a =>
    repr.build (.constructorType (← replaceRefs repr b tpl src n (← repr.view f))
      (← replaceRefs repr b tpl src n (← repr.view a)))
  | t => repr.build t

/--
The instance of the `j`-th datatype of `tpl` at the ground sorts `args`.

The instances it needs are discovered first: instantiating the fields of one
instance names the instances of the block's datatypes they refer to, and so on
until no new one appears.  Those that refer to each other in a cycle are built
together as one declaration block, ordered by `productiveOrder`, and blocks are
built after the blocks they refer to, so every reference is either within its
block or to an already built type.  Every instance built is registered, so a
later application with the same template and arguments reuses it.
-/
private def instanceOf (repr : DatatypeTerms m T) (b : Builder m H T)
    (tpl : Template T repr.Name) (depth : Nat) (j : Nat) (args : List T) :
    TermElaborationM m T repr.Name T := do
  let n + 1 := depth | throw nestingError
  let discover : ExploreM m T repr.Name (T × Array (List (List T))) := do
    let start ← refInstance repr b tpl n none j args
    let mut fields := #[]
    for i in [0:maxInstances] do
      if i ≥ (← get).keys.size then break
      let (k, as) := (← get).keys.getD i (0, [])
      let ctors := (tpl.dd[k]?.map (·.2)).getD []
      let ctors ← ctors.mapM fun c => c.mapM fun t => do
        let t ← (substs repr tpl.templates (tpl.params repr k) as t : ExceptT String m _)
        let t ← replaceRefs repr b tpl i n (← repr.view t)
        StateT.lift (normalizeSort repr b n (← repr.view t))
      fields := fields.push ctors
    return (start, fields)
  let ((start, fields), ex) ← discover.run {}
  if ex.keys.isEmpty then return start
  if fields.size < ex.keys.size then
    throw s!"Error: a parametric datatype needs more than {maxInstances} instances"
  let n := ex.keys.size
  let reach := (Array.range n).map (reachable ex.edges)
  let component (i : Nat) : List Nat :=
    (List.range n).filter fun k => (reach.getD i []).contains k && (reach.getD k []).contains i
  let name (i : Nat) : repr.Name := ex.names.getD i (repr.name "")
  let mut built : Array (Option T) := Array.replicate n none
  for _ in [0:n] do
    for i in [0:n] do
      let c := component i
      let deps := (c.flatMap (ex.edges.getD · [])).filter (!c.contains ·)
      if c.all (built.getD · none |>.isNone) && deps.all (built.getD · none |>.isSome) then
        -- References to instances of other blocks become their types.
        -- All at once, so a reference inside one built type, which names a
        -- member of its own block, is not replaced by another dependency.
        let σ := deps.eraseDups.filterMap fun d => (built.getD d none).map (name d, ·)
        let close (t : T) : ExceptT String m T := do closeRefs repr σ maxDepth (← repr.view t)
        let members ← (c.mapM fun mem => do
          return (name mem, ← (fields.getD mem []).mapM (·.mapM close)) : ExceptT String m _)
        let refs ← (members.mapM fun (mem, ctors) => do
          return (mem, ← ctors.mapM (·.filterMapM fun t => do
            match ← repr.view t with
            | .ref q => return if c.any (name · == q) then some q else none
            | _ => return none)) : ExceptT String m _)
        let block := (productiveOrder refs).filterMap (members[·]?)
        for mem in c do
          built := built.set! mem (some (← repr.build (.datatype (name mem) block)))
  let instances := (List.range n).filterMap fun i => do
    let (k, as) ← ex.keys[i]?
    let ty ← built.getD i none
    return (k, as, ty)
  let instances ← (instances.mapM fun (k, as, ty) => do
    return ((⟨← (tpl.app repr k as : m _), []⟩ : ElaboratedTerm T repr.Name),
      (⟨ty, []⟩ : ElaboratedTerm T repr.Name)) : ExceptT String m _)
  modify fun s => { s with instances := instances ++ s.instances }
  return (built.getD 0 none).getD repr.stuck
end

-- Recover the applications behind allocated sorts when inferring datatype
-- parameters, e.g. match Box A against the sort allocated for Box Int.
private def expandSorts (repr : DatatypeTerms m T)
    (templates : List T) (instances : List (T × T)) (depth : Nat)
    (view : DatatypeTermView m T repr.Name) : ExceptT String m T := do
  let n + 1 := depth | throw nestingError
  let t ← repr.build view
  if templates.contains t then return t
  if let some (app, _) := instances.find? (fun (_, ty) => ty == t) then
    return ← expandSorts repr templates instances n (← repr.view app)
  match view with
  | .apply f a =>
    repr.build (.apply (← expandSorts repr templates instances n (← repr.view f))
      (← expandSorts repr templates instances n (← repr.view a)))
  | .datatype s dd =>
    repr.build (.datatype s (← mapFieldsM (fun t => do
      expandSorts repr templates instances n (← repr.view t)) dd))
  | .constructorType t u =>
    repr.build (.constructorType (← expandSorts repr templates instances n (← repr.view t))
      (← expandSorts repr templates instances n (← repr.view u)))
  | _ => return t

private def sortInstances (s : SortState (ElaboratedTerm T N)) : List (T × T) :=
  s.instances.map fun (app, ty) => (app.value, ty.value)

-- Terms leaving the parser carry instantiated datatype declarations.
private def resolved (repr : DatatypeTerms m T) (t : ElaboratedTerm T repr.Name) : T :=
  if t.generics.isEmpty then t.value else repr.stuck

private def matchParam (names : List N) (p : N) (t : T)
    (bs : Array (Option T)) : Option (Array (Option T)) := do
  let (_, k) ← names.zipIdx.find? (fun (q, _) => p == q)
  let old ← bs[k]?
  if old.isNone || old == some t then some (bs.set! k (some t)) else none

mutual
private def matchType (repr : DatatypeTerms m T) (names : List repr.Name) :
    (depth : Nat) → DatatypeTermView m T repr.Name → DatatypeTermView m T repr.Name →
      Array (Option T) →
      OptionT (ExceptT String m) (Array (Option T))
  | 0, _, _, _ => OptionT.lift (throw nestingError)
  | _ + 1, .ref p, t, bs => do
      if names.contains p then return ← OptionT.mk (pure (matchParam names p (← repr.build t) bs))
      if (← repr.build (.ref p)) == (← repr.build t) then return bs
      match t with
      -- Typing resolves only a bare reference to its datatype, so a reference
      -- applied to arguments meets the operand's template sort by name.
      | .datatype s _ => if s == p then return bs else failure
      | _ => failure
  | n + 1, .apply f a, .apply g c, bs
  | n + 1, .constructorType f a, .constructorType g c, bs => do
      let bs ← matchType repr names n (← repr.view f) (← repr.view g) bs
      matchType repr names n (← repr.view a) (← repr.view c) bs
  -- A calculus may resolve bare parameter references into datatype types.
  | n + 1, .datatype s dd, .datatype t ee, bs => do
      if names.contains s then
        return ← OptionT.mk (pure (matchParam names s (← repr.build (.datatype t ee)) bs))
      if s == t && dd == ee then return bs
      if s == t then matchDecl repr names n dd ee bs else failure
  | _ + 1, .datatype s _, t, bs => do
      if names.contains s then OptionT.mk (pure (matchParam names s (← repr.build t) bs))
      else failure
  | _ + 1, t, u, bs => do if (← repr.build t) == (← repr.build u) then return bs else failure
private def matchDecl (repr : DatatypeTerms m T) (names : List repr.Name) :
    (depth : Nat) → DatatypeBlock T repr.Name → DatatypeBlock T repr.Name → Array (Option T) →
      OptionT (ExceptT String m) (Array (Option T))
  | 0, _, _, _ => OptionT.lift (throw nestingError)
  | _ + 1, [], [], bs => pure bs
  | n + 1, (s, d) :: dd, (t, e) :: ee, bs => do
      if s == t then matchDecl repr names n dd ee (← matchDt repr names n d e bs) else failure
  | _ + 1, _, _, _ => failure
private def matchDt (repr : DatatypeTerms m T) (names : List repr.Name) :
    (depth : Nat) → List (List T) → List (List T) → Array (Option T) → OptionT (ExceptT String m) (Array (Option T))
  | 0, _, _, _ => OptionT.lift (throw nestingError)
  | _ + 1, [], [], bs => pure bs
  | n + 1, c :: d, e :: f, bs => do
      matchDt repr names n d f (← matchCons repr names n c e bs)
  | _ + 1, _, _, _ => failure
private def matchCons (repr : DatatypeTerms m T) (names : List repr.Name) :
    (depth : Nat) → List T → List T → Array (Option T) → OptionT (ExceptT String m) (Array (Option T))
  | 0, _, _, _ => OptionT.lift (throw nestingError)
  | _ + 1, [], [], bs => pure bs
  | n + 1, t :: c, u :: d, bs => do
      matchCons repr names n c d (← matchType repr names n (← repr.view t) (← repr.view u) bs)
  | _ + 1, _, _, _ => failure
end

private def matchFields (repr : DatatypeTerms m T) (templates : List T)
    (instances : List (T × T)) (names : List repr.Name) :
    DatatypeTermView m T repr.Name → List T → Array (Option T) → OptionT (ExceptT String m) (Array (Option T))
  | _, [], bs => pure bs
  | .constructorType field rest, a :: args, bs => do
      let field ← (expandSorts repr templates instances maxDepth (← repr.view field) : ExceptT String m _)
      let actual ← (expandSorts repr templates instances maxDepth (← repr.view (← repr.typeOf a)) :
        ExceptT String m _)
      let bs ← matchType repr names maxDepth (← repr.view field) (← repr.view actual) bs
      matchFields repr templates instances names (← repr.view rest) args bs
  | _, _, _ => failure

private def instantiateOp (repr : DatatypeTerms m T) :
    DatatypeTermView m T repr.Name → DatatypeTermView m T repr.Name → m (Option T)
  | .constructor _ _ i, .datatype t dd => some <$> repr.build (.constructor t dd i)
  | .selector _ _ i j, .datatype t dd => some <$> repr.build (.selector t dd i j)
  | _, _ => pure none

private def instantiate (repr : DatatypeTerms m T) (instances : List (T × T))
    (generics : List (T × Generic T repr.Name))
    (op ty : T) : ExceptT String m (Option T) := do
  let some (_, .datatype _ body _) := generics.find? (fun (g, _) => g == op) | return none
  let some (app, _) := instances.find? (fun (_, inst) => inst == ty) | return none
  let (head, _) ← appSpine repr maxDepth (← repr.view app) []
  if head != body then return none
  return ← (instantiateOp repr (← repr.view op) (← repr.view ty) : m _)

private def finish (repr : DatatypeTerms m T) (term : ElaboratedTerm T repr.Name)
    (args : List T) (inst old : T) : m (ElaboratedTerm T repr.Name) := do
  let t ← args.foldlM (fun f a => repr.build (.apply f a)) inst
  return ⟨t, term.generics.eraseP (fun (g, _) => g == old)⟩

private def elaborateOperand (repr : DatatypeTerms m T) (term : ElaboratedTerm T repr.Name)
    (index : T) (rebuild : T → m T) :
    List T → TermElaborationM m T repr.Name (ElaboratedTerm T repr.Name)
  | a :: args => do
      let inst ← (instantiate repr (sortInstances (← get)) term.generics index (← repr.typeOf a) : ExceptT String m _)
      if let some inst := inst then
        return ← (finish repr term (a :: args) (← rebuild inst) index : ExceptT String m _)
      return term
  | [] => pure term

private def elaborateHead (repr : DatatypeTerms m T) (b : Builder m H T)
    (term : ElaboratedTerm T repr.Name) (head : T) (args : List T) :
    DatatypeTermView m T repr.Name → TermElaborationM m T repr.Name (ElaboratedTerm T repr.Name)
  | .datatype .. => do
      if let some (_, .datatype names _ _) := term.generics.find? (fun (g, _) => g == head) then
        if names.length == args.length then
          let ty ← normalizeSort repr b maxDepth (← repr.view term.value)
          return ← (finish repr term [] ty head : ExceptT String m _)
      return term
  | .constructor .. => do
      if let some (_, .datatype names body _) := term.generics.find? (fun (g, _) => g == head) then
        let ty ← repr.typeOf head
        let state ← get
        let bs ← (matchFields repr (state.datatypes.map (·.value))
            (sortInstances state) names (← repr.view ty) args
            (Array.replicate names.length none)).run
        if let some bs := bs then
          if let some types := bs.toList.mapM id then
            let app ← (types.foldlM (fun f a => repr.build (.apply f a)) body : ExceptT String m _)
            let ty ← normalizeSort repr b maxDepth (← repr.view app)
            let inst ← (instantiate repr (sortInstances (← get)) term.generics head ty : ExceptT String m _)
            if let some inst := inst then
              return ← (finish repr term args inst head : ExceptT String m _)
      return term
  | .selector .. => elaborateOperand repr term head pure args
  | .indexed rebuild index => elaborateOperand repr term index rebuild args
  | _ => pure term

private def elaborate (repr : DatatypeTerms m T) (b : Builder m H T)
    (term : ElaboratedTerm T repr.Name) : TermElaborationM m T repr.Name (ElaboratedTerm T repr.Name) := do
  if term.generics.isEmpty then return term
  let (head, args) ← (appSpine repr maxDepth (← repr.view term.value) [] : ExceptT String m _)
  if let some (_, .sort arity) := term.generics.find? (fun (g, _) => g == head) then
    if args.length == arity then
      let ty ← normalizeSort repr b maxDepth (← repr.view term.value)
      return ← (finish repr term [] ty head : ExceptT String m _)
    return term
  elaborateHead repr b term head args (← repr.view head)

private def ascribe (repr : DatatypeTerms m T) (isType : T → Bool)
    (op ty : ElaboratedTerm T repr.Name) :
    TermElaborationM m T repr.Name (Option (ElaboratedTerm T repr.Name)) := do
  if !isType (← repr.typeOf (resolved repr ty)) then return none
  if op.generics.isEmpty then
    return if (← repr.typeOf op.value) == ty.value then some op else none
  let .constructor .. ← repr.view op.value | return none
  let some inst ← (instantiate repr (sortInstances (← get)) op.generics op.value ty.value : ExceptT String m _)
    | return none
  return some ⟨inst, []⟩

private def datatypeBindings (repr : DatatypeTerms m T) (b : Builder m H T)
    (dts : List (DatatypeSpec (ElaboratedTerm T repr.Name))) :
    TermElaborationM m T repr.Name (Option (List (String × ElaboratedTerm T repr.Name))) := do
  let fields := dts.map fun d =>
    (sourceName repr d.name, d.constructors.map fun c => c.selectors.map fun (_, t) => resolved repr t)
  -- The sort, constructors and selectors of `d`, whose sort is `sort`.
  let ops (d : DatatypeSpec (ElaboratedTerm T repr.Name)) (sort : T)
      (wrap : T → ElaboratedTerm T repr.Name) : m (List (String × ElaboratedTerm T repr.Name)) := do
    match ← repr.view sort with
    | .datatype name block =>
      let ctors ← d.constructors.zipIdx.mapM fun (c, i) => do
        let sels ← c.selectors.zipIdx.mapM fun ((sel, _), j) => do
          return (sel, wrap (← repr.build (.selector name block i j)))
        return (c.name, wrap (← repr.build (.constructor name block i))) :: sels
      return (d.name, wrap sort) :: ctors.flatten
    | _ => return [(d.name, wrap sort)]
  if dts.all (·.arity == 0) then
    let sort (d : DatatypeSpec (ElaboratedTerm T repr.Name)) : m T :=
      repr.build (.datatype (sourceName repr d.name) fields)
    let bindings ← (dts.mapM fun d => do ops d (← sort d) (⟨·, []⟩) : ExceptT String m _)
    return some bindings.flatten
  -- A parametric block is a template: its datatypes get internal names, and a
  -- use of one is instantiated (`instanceOf`).
  let id := (← get).datatypeCount + 1
  modify fun s => { s with datatypeCount := id }
  let members := dts.zipIdx.map fun (_, i) => repr.name s!"@datatype{id}_{i}"
  let block ← (renameBlock repr fields members : ExceptT String m _)
  let info := dts.map fun d => (d.name, d.arity)
  let generic (d : DatatypeSpec (ElaboratedTerm T repr.Name)) (sort op : T) :
      ElaboratedTerm T repr.Name :=
    ⟨op, [(op, .datatype ((List.range d.arity).map (paramName repr)) sort info)]⟩
  let sorts ← (members.mapM fun mem => repr.build (.datatype mem block) : ExceptT String m _)
  modify fun s =>
    { s with datatypes := (dts.zip sorts).map (fun (d, sort) => generic d sort sort) ++ s.datatypes }
  let tpl := { dd := block, info, templates := (← get).datatypes.map (·.value) }
  -- A datatype of arity zero has exactly one instance, built here.
  let bindings ← (dts.zip sorts).zipIdx.mapM fun ((d, sort), i) => do
    if d.arity == 0 then
      return ← ops d (← instanceOf repr b tpl maxDepth i []) (⟨·, []⟩)
    ops d sort (generic d sort)
  return some bindings.flatten

/--
The builder of the terms the parser reads when it elaborates datatypes: the
calculus's own, with each term carrying the generic forms it contains.  Whether
a term is well typed, and whether it is a sort, is decided here, by
`DatatypeTerms.typeOf`: the calculus's `Builder.isSort` is not consulted, and
its `Builder.wellTyped`, if it has one, only refuses more terms, such as the
partial applications that SMT-LIB does not have.
-/
private def elaborationBuilder (repr : DatatypeTerms m T) (b : Builder m H T) :
    Builder m H (ElaboratedTerm T repr.Name) where
  head h idxs := do
    return (← b.head h (idxs.map (·.value))).map (⟨·, idxs.flatMap (·.generics)⟩)
  nil op seed := do
    return ⟨← b.nil op.value (seed.map (·.value)), (seed.map (·.generics)).getD []⟩
  app f args := do
    return ⟨← b.app f.value (args.map (·.value)), f.generics ++ args.flatMap (·.generics)⟩
  literal l := do return (← b.literal l).map (⟨·, []⟩)
  type := do return ⟨← b.type, []⟩
  isType t := b.isType (resolved repr t)
  wellTyped := some fun t => do
    let t := resolved repr t
    if (← repr.typeOf t) == repr.stuck then return false
    match b.wellTyped with
    | some wellTyped => wellTyped t
    | none => return true
  isSort := some fun t => do
    -- Overload resolution looks up a sort constructor before it has arguments.
    -- A declaration still needs a fully applied sort (`checkSort`).
    match t.generics with
    | [(g, .sort _)] => return g == t.value
    | [(g, .datatype _ sort _)] => return g == sort && g == t.value
    | _ => return b.isType (← repr.typeOf (resolved repr t))
  usort i := do return ⟨← b.usort i, []⟩
  sortConstructor := some fun i arity => do
    let head ← b.usort i
    return ⟨head, [(head, .sort arity)]⟩
  uconst name i t := do
    let ty := resolved repr t
    let ty := if b.isType (← repr.typeOf ty) then ty else repr.stuck
    return ⟨← b.uconst name i ty, []⟩
  var := b.var.map fun mk name ty => do return ⟨← mk name (resolved repr ty), []⟩
  annotate := b.annotate.map fun annotate t attrs => do
    let attrs := attrs.map fun (k, a) => (k, a.map (resolved repr))
    return (fun v => ⟨v, t.generics⟩) <$> (← annotate t.value attrs)

/-- Internal configuration for terms carrying datatype templates. -/
private def elaborationConfig (repr : DatatypeTerms m T) (cfg : Config m H T R C CL) :
    Config m H (ElaboratedTerm T repr.Name) R C CL where
  ops := cfg.ops
  macros := cfg.macros
  builder := elaborationBuilder repr cfg.builder
  commands :=
    { rule := cfg.commands.rule
      assumePush := cfg.commands.assumePush ∘ resolved repr
      step := fun r ts ps => cfg.commands.step r (ts.map (resolved repr)) ps
      stepPop := fun r ts ps => cfg.commands.stepPop r (ts.map (resolved repr)) ps
      checkProven := cfg.commands.checkProven.map (· ∘ resolved repr)
      cmdList := cfg.commands.cmdList }
  datatypes := some
    { mkRef := fun s => do return ⟨← repr.build (.ref (sourceName repr s)), []⟩
      mkDecls := datatypeBindings repr cfg.builder
      mkParam := some fun k => do return ⟨← repr.build (.ref (paramName repr k)), []⟩
      elaborate := some (elaborate repr cfg.builder)
      ascribe := some (ascribe repr cfg.builder.isType)
      isGeneric := fun t => !t.generics.isEmpty }

/--
What a proof declares, assumes and proves, and the assertions of the reference
input it was read against, if any.
-/
structure ParsedProof (T CL : Type) where
  /-- The reference's assertions, in order. -/
  references : List T
  /--
  The sorts and constants that the reference and then the proof declare by
  `declare-sort` (of arity `0`), `declare-const` and `declare-fun`, in order.
  Each is its name, in its canonical spelling (`canonicalAtom`), with the term that
  the name denotes from there on.  A name declared twice is here twice.
  -/
  declarations : List (String × T)
  /-- The proof's assumptions, in order. -/
  assumptions : List T
  commands : CL

def ParsedProof.map {U : Type} (f : T → U) (p : ParsedProof T CL) : ParsedProof U CL where
  references := p.references.map f
  declarations := p.declarations.map fun (name, t) => (name, f t)
  assumptions := p.assumptions.map f
  commands := p.commands

/--
Read a reference input's commands (`parseReferenceCommands`), then a proof's
(`parseCommands`) in the state they leave.
-/
private def parseBoth (cfg : Config m H T R C CL) (reference ss : List Sexp) :
    ParserM m H T (ParsedProof T CL) := do
  let references ← try parseReferenceCommands cfg reference
    catch e => throw s!"Error in the reference: {e}"
  let (assumptions, commands) ← parseCommands cfg ss
  return { references, declarations := (← get).declared.reverse, assumptions, commands }

/--
Run `act` with the configuration the parser reads with: `cfg` itself or, when it
elaborates datatypes, `cfg` over terms carrying the generic forms they contain,
whose terms `act` resolves with the function it is given.
-/
private def withConfig {α : Type} (cfg : Config m H T R C CL)
    (act : {T' : Type} → Config m H T' R C CL → (T' → T) → ParserM m H T' α) :
    ExceptT String m α :=
  match cfg.datatypeTerms with
  | none => (act cfg id).run' (State.initial cfg.ops cfg.macros)
  | some repr =>
    let parserCfg := elaborationConfig repr cfg
    (act parserCfg (resolved repr)).run' (State.initial parserCfg.ops parserCfg.macros)

/--
Parse a proof against a reference input, given as the Eunoia commands it
translates to: declarations and an `assume` per assertion, whose terms may use
SMT-LIB's `let` (`parseReferenceCommands`).  A reference has no `define`.  The proof is read in
the state the reference leaves, so it uses the reference's symbols.  With an empty
reference, this parses a proof on its own.

The declarations in the result tell a client which term each declared name
denotes, so that it can compare the proof's terms with its own without knowing how
the parser numbers constants.
-/
def parseProofWithDeclarations (cfg : Config m H T R C CL) (reference : List Sexp)
    (input : String) : ExceptT String m (ParsedProof T CL) := do
  let ss ← ExceptT.mk (pure (Sexp.Parser.manySexps!.run input))
  withConfig cfg fun cfg res => return (← parseBoth cfg reference ss).map res

/--
Parse a proof against a reference input (`parseProofWithDeclarations`).  Returns
the reference's assertions, the proof's assumptions and its commands.
-/
def parseProofWithReference (cfg : Config m H T R C CL) (reference : List Sexp)
    (input : String) : ExceptT String m (List T × List T × CL) := do
  let p ← parseProofWithDeclarations cfg reference input
  return (p.references, p.assumptions, p.commands)

/-- Parse a proof into its assumptions and its list of commands. -/
def parseProof (cfg : Config m H T R C CL) (input : String) : ExceptT String m (List T × CL) := do
  let p ← parseProofWithDeclarations cfg [] input
  return (p.assumptions, p.commands)

/-- An input of `readInputs`. -/
inductive Input where
  /-- A declaration or a `define`, in Eunoia's syntax. -/
  | command (s : Sexp)
  /-- A term. -/
  | term (s : Sexp)

private def readInputsWith {T' : Type} (cfg : Config m H T' R C CL) (res : T' → T)
    (onInput : Nat → m Unit) (inputs : List Input) :
    ParserM m H T' (List (Option (Except String T))) := do
  modify fun s =>
    { s with
      lexLet := true, lexIndexedLiterals := true, allowUnaryChain := false
      sortsApart := true, binderNames := some {} }
  let mut out := #[]
  for (input, k) in inputs.zipIdx do
    onInput k
    match input with
    | .command s =>
      if let .error e := checkSexp s then throw s!"{e}\nError: failed to parse command {s}"
      let s := canonicalSexp (lexLet := true) s
      let count := (← get).ufCount
      match ← parseCommand cfg s with
      | .decl =>
        -- A declared constant is reported, as the term its name now denotes.
        if (← get).ufCount == count then
          out := out.push none
        else
          let .expr (_ :: .atom name :: _) := s
            | throw s!"Error: failed to parse command {s}"
          let some t := ((← get).terms.getD name []).head?
            | throw s!"Error: failed to parse command {s}"
          out := out.push (some (.ok (res t)))
      | _ => throw s!"Error: expected a declaration or a definition, got {s}"
    | .term s =>
      -- Keep lexical and elaboration errors local to this term too.
      let r ← try
          if let .error e := checkSexp s then throw e
          let t ← parseTermCore cfg (← macroLevel) (canonicalSexp (lexLet := true) s)
          let t ← checkResolved cfg t
          pure (Except.ok (res t))
        catch e => pure (.error e)
      out := out.push (some r)
  return out.toList

/--
Read SMT-LIB declarations, definitions and terms in order. A client reading a
script translates its commands to Eunoia's (e.g. `define-fun` to `define`) and
passes the terms it asserts or queries separately. Sorts have their own
namespace (`State.sortsApart`). A `let` binds its names in parallel. To avoid
capturing variables in a `let` value or macro argument, an inner binder that
reuses a variable name gets a fresh name. Indexed constants `(_ bvN w)` and
`(_ char #xN)` go through `Builder.literal`. Attributes passed to
`Builder.annotate` do not introduce bindings.

Each term yields the term or the reason it could not be read, without appending
the input term. An unresolved generic form is an error, for example a constructor
that needs an explicit `as`. Reading continues after a term error. A command
yields the constant it declared, or `none` if it declared none. A command error
stops the reading. `onInput k` runs before input `k` so a stateful builder can
tell the terms of one input from those of another.
-/
def readInputs (cfg : Config m H T R C CL) (inputs : List Input)
    (onInput : Nat → m Unit := fun _ => pure ()) :
    ExceptT String m (List (Option (Except String T))) :=
  withConfig cfg fun cfg res => readInputsWith cfg res onInput inputs

end Logos.Parser
