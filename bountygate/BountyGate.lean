/-
BountyGate: vet a Lean statement before anyone is paid to prove it.
Released under the Apache 2.0 license.

This file only imports `Lean`, so it can be compiled against any project's toolchain.
It adds two commands, which write JSON: `#bounty_scan` reads a source file without running
it, and `#bounty_vet` reports on the compiled file.

Every "vacuous", "trivial" and "false" verdict is backed by a proof term that the
kernel has accepted. If no such proof is found, the report says "unknown", not "fine".
-/
import Lean

open Lean Meta Elab Command

namespace BountyGate

structure Finding where
  code : String
  severity : String
  message : String
  detail : String := ""
  deriving ToJson, Inhabited

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-! ### Which constants come from the bounty file itself -/

def isLocal (env : Environment) (chal : Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]? == some chal
  | none => false

def isUserFacing (n : Name) : Bool :=
  !n.isInternalDetail && !n.hasMacroScopes

/-- The theorem to vet when the caller names none: the only one whose proof is `sorry`, or else
the only one in the file. -/
def chooseTheorem (chal : Name) : CoreM Name := do
  let env ← getEnv
  let theorems := env.constants.map₁.fold (init := #[]) fun acc n c =>
    match c with
    | .thmInfo v => if isLocal env chal n then acc.push (n, v) else acc
    | _ => acc
  let mut open_ : Array Name := #[]
  let mut all : Array Name := #[]
  for (n, v) in theorems do
    let shown := (privateToUserName? n).getD n
    if !isUserFacing shown || env.isProjectionFn n then continue
    if shown matches .str _ "witness" then continue
    if (← findDeclarationRanges? n).isNone then continue
    all := all.push n
    if v.value.hasSorry then open_ := open_.push n
  if let #[n] := open_ then return n
  if let #[n] := all then return n
  let found := if open_.isEmpty then all else open_
  let names := (found.map fun n => toString ((privateToUserName? n).getD n)).qsort (· < ·)
  throwError "name the theorem to vet (found: {if names.isEmpty then "none" else ", ".intercalate names.toList})"

/-- Constants whose meaning a statement depends on. Proofs are opaque, so we only follow their types. -/
def depsOf (ci : ConstantInfo) : Array Name := Id.run do
  let mut out := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => out := out ++ v.value.getUsedConstants
  | .opaqueInfo v => out := out ++ v.value.getUsedConstants
  | .inductInfo v => out := out ++ v.ctors.toArray
  | .ctorInfo v => out := out.push v.induct
  | .recInfo v => out := out ++ v.all.toArray
  | _ => pure ()
  return out

/-- The body of a definition or the proof of a theorem. -/
def bodyOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- All constants from the bounty file that the expression depends on, in a stable order. -/
partial def localClosure (env : Environment) (chal : Name) (e : Expr) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  let mut stack := e.getUsedConstants.toList
  while !stack.isEmpty do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n || !isLocal env chal n then continue
      seen := seen.insert n
      order := order.push n
      if let some ci := env.find? n then
        stack := (depsOf ci).toList ++ stack
  return order.qsort (fun a b => a.toString < b.toString)

/-- Does the full name of `n` contain the name of the file it is in? That is so for `private`
declarations and for unnamed instances of library classes. A submission is a different file, so
its copy gets a different name, and the judge then sees a different statement. -/
def isUnportable (chal n : Name) : Bool :=
  ((n.toString (escape := false)).toLower.splitOn (chal.toString.toLower)).length > 1

/-! ### Canonical form, used for the fingerprint

The theorem's own name, bound variable names, binder styles and metadata are dropped, so
renaming those does not change the fingerprint. Changing the meaning does. -/

structure SerState where
  ids : Std.HashMap Expr Nat := {}
  lines : Array String := #[]

partial def serLevel : Level → String
  | .zero => "0"
  | .succ l => s!"S({serLevel l})"
  | .max a b => s!"M({serLevel a},{serLevel b})"
  | .imax a b => s!"I({serLevel a},{serLevel b})"
  | .param n => s!"P({n})"
  | .mvar _ => "?"

/-- Lean names helper lemmas after the theorem, as in `foo._proof_1`. Leave that part out. -/
def neutralName (thm n : Name) : Name :=
  if n != thm && thm.isPrefixOf n && n.isInternalDetail then n.replacePrefix thm `_statement else n

partial def ser (thm : Name) (e : Expr) : StateM SerState Nat := do
  match e with
  | .mdata _ b => ser thm b
  | _ =>
    if let some i := (← get).ids[e]? then return i
    let line ← match e with
      | .bvar i => pure s!"b {i}"
      | .sort l => pure s!"s {serLevel l}"
      | .const n ls => pure s!"c {neutralName thm n} [{",".intercalate (ls.map serLevel)}]"
      | .app f a => do pure s!"@ {← ser thm f} {← ser thm a}"
      | .lam _ t b _ => do pure s!"L {← ser thm t} {← ser thm b}"
      | .forallE _ t b _ => do pure s!"A {← ser thm t} {← ser thm b}"
      | .letE _ t v b _ => do pure s!"let {← ser thm t} {← ser thm v} {← ser thm b}"
      -- Not a `match`: later versions of Lean have more kinds of literal.
      | .lit l => pure <|
        if let .natVal n := l then s!"n {n}" else if let .strVal s := l then s!"q {repr s}" else s!"lit {repr l}"
      | .proj s i b => do pure s!"p {s} {i} {← ser thm b}"
      | .fvar _ | .mvar _ => pure "hole"
      | .mdata _ _ => pure "unreachable"
    let i := (← get).lines.size
    modify fun s => { ids := s.ids.insert e i, lines := s.lines.push line }
    return i

def canonical (env : Environment) (chal : Name) (ci : ConstantInfo) : String := Id.run do
  let mut s : SerState := {}
  let (i, s') := (ser ci.name ci.type).run s
  s := s'
  let mut heads := #[s!"statement {ci.levelParams} : {i}"]
  let locals := (localClosure env chal ci.type).map fun n => (neutralName ci.name n, n)
  for (shown, n) in locals.qsort (fun a b => a.1.toString < b.1.toString) do
    let some d := env.find? n | continue
    let (t, s1) := (ser ci.name d.type).run s
    s := s1
    let mut h := s!"local {shown} {d.levelParams} : {t}"
    match d with
    | .defnInfo v => let (x, s2) := (ser ci.name v.value).run s; s := s2; h := h ++ s!" def {x}"
    | .opaqueInfo v => let (x, s2) := (ser ci.name v.value).run s; s := s2; h := h ++ s!" opaque {x}"
    | .inductInfo v => h := h ++ s!" inductive {v.numParams} {v.ctors}"
    | .ctorInfo v => h := h ++ s!" ctor {v.cidx}"
    | .axiomInfo _ => h := h ++ " axiom"
    | .thmInfo _ => h := h ++ " thm"
    | .recInfo _ => h := h ++ " rec"
    | .quotInfo _ => h := h ++ " quot"
    heads := heads.push h
  return "\n".intercalate (heads ++ s.lines).toList

/-! ### Automation, with every success re-checked by the kernel -/

/-- Tactics are parsed at run time. Any that the bounty's imports do not provide are skipped. -/
def portfolio : Array String := #[
  "assumption", "trivial", "rfl", "decide", "omega", "simp", "simp_all", "grind",
  "norm_num", "norm_num at *", "ring", "linarith", "positivity", "nlinarith", "tauto", "aesop",
  -- a goal `∃ x, ...` that a throwaway value satisfies
  "(refine ⟨0, ?_⟩; simp; done)", "(refine ⟨0, ?_⟩; grind)", "(refine ⟨1, ?_⟩; grind)"]

def limited (budget : Nat) (x : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) <|
    withCurrHeartbeats x

/-- Is `pf` a sorry-free proof of `ty`, using only standard axioms, that the kernel accepts? -/
def certified (ty pf : Expr) : MetaM Bool := do
  let pf ← instantiateMVars pf
  if pf.hasMVar || pf.hasFVar || pf.hasSorry then return false
  let saved ← getEnv
  try
    let name := `BountyGate.certificate
    let lvls := (collectLevelParams (collectLevelParams {} ty) pf).params.toList
    addDecl (.thmDecl { name, levelParams := lvls, type := ty, value := pf })
    let axs ← collectAxioms name
    return axs.all (standardAxioms.contains ·)
  catch _ => return false
  finally setEnv saved

def isPlainStructure (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.inductInfo v) => v.ctors.length == 1 && v.numIndices == 0 && !v.isRec
  | _ => false

/-- Split hypotheses whose type is a structure defined in the bounty file, so automation sees the fields. -/
partial def splitLocal (chal : Name) (g : MVarId) (fuel : Nat := 4) : MetaM (List MVarId) := do
  if fuel == 0 then return [g]
  g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if let some n := ty.getAppFn.constName? then
        if isLocal (← getEnv) chal n && isPlainStructure (← getEnv) n then
          let goals ← g.cases d.fvarId
          return (← goals.toList.mapM fun s => splitLocal chal s.mvarId (fuel - 1)).flatten
    return [g]

/-- Try to prove the closed proposition `ty`. Returns the tactic that worked and the proof. -/
def tryProve (chal : Name) (ty : Expr) (budget : Nat) (tactics := portfolio) :
    MetaM (Option (String × Expr)) := do
  for tac in tactics do
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic tac | continue
    let saved ← saveState
    let r ← tryCatchRuntimeEx
      (limited budget do
        let m ← mkFreshExprSyntheticOpaqueMVar ty
        let (_, g) ← m.mvarId!.intros
        let goals ← splitLocal chal g
        for g in goals do
          let (rest, _) ← Elab.runTactic g stx
          unless rest.isEmpty do throwError "unsolved goals"
        let pf ← instantiateMVars m
        if ← certified ty pf then return some (tac, pf) else return none)
      (fun _ => return none)
    saved.restore
    if r.isSome then return r
  return none

/-- The library lemma at the head of a proof found by `exact?`. -/
def headLemma (pf : Expr) : MetaM String := do
  lambdaTelescope (← instantiateMVars pf) fun _ body => do
    match body.getAppFn.constName? with
    | some n => return s!"`{n}` in the library already says this"
    | none => return "`exact?` finds it in the library"

/-! ### Small-case search -/

def candidates (ty : Expr) : MetaM (Option (Array Expr)) := do
  let ty ← whnfR ty
  if ty.isConstOf ``Nat then
    return some (#[0, 1, 2, 3, 4, 5, 6, 7, 10, 12].map mkRawNatLit |>.map fun n =>
      mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Nat) n (mkApp (mkConst ``instOfNatNat) n))
  if ty.isConstOf ``Int then
    return some ((#[0, 1, -1, 2, -2, 3, -3, 5] : Array Int).map toExpr)
  if ty.isConstOf ``Bool then
    return some #[mkConst ``true, mkConst ``false]
  return none

/-- Decide a closed proposition by kernel evaluation. -/
def decideProp (p : Expr) : MetaM (Option Bool) := do
  try
    let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
    let e := mkApp2 (mkConst ``Decidable.decide) p inst
    match Kernel.whnf (← getEnv) (← getLCtx) e with
    | .ok r =>
      if r.isConstOf ``true then return some true
      if r.isConstOf ``false then return some false
      return none
    | .error _ => return none
  catch _ => return none

structure Search where
  tries : Nat := 0
  witness : Option (Array (Name × Expr)) := none
  counter : Option (Array (Name × Expr) × Expr) := none

/-- Walk the binders of `ty`, plugging in small values. `h` proves the instantiated statement
from the assumption that the whole statement holds, which gives a certificate for a refutation. -/
partial def search (ty h : Expr) (vals : Array (Name × Expr)) (limit : Nat) : StateRefT Search MetaM Unit := do
  if (← get).counter.isSome || (← get).tries > limit then return
  modify fun s => { s with tries := s.tries + 1 }
  match ty with
  | .forallE n d b _ =>
    if ← isProp d then
      if (← decideProp d) == some true then
        let pf ← mkDecideProof d
        search (b.instantiate1 pf) (mkApp h pf) vals limit
    else
      let some cs ← candidates d | return
      for c in cs do
        search (b.instantiate1 c) (mkApp h c) (vals.push (n.eraseMacroScopes, c)) limit
  | .mdata _ b => search b h vals limit
  | _ =>
    if (← get).witness.isNone then modify fun s => { s with witness := some vals }
    if (← decideProp ty) == some false then
      let inst ← synthInstance (mkApp (mkConst ``Decidable) ty)
      let refute := mkApp3 (mkConst ``of_decide_eq_false) ty inst
        (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``false))
      modify fun s => { s with counter := some (vals, mkApp refute h) }

def showVals (vals : Array (Name × Expr)) : MetaM String := do
  if vals.isEmpty then return "no variables to choose"
  let parts ← vals.mapM fun (n, e) => do return s!"{n} := {← ppExpr e}"
  return ", ".intercalate parts.toList

/-! ### Reading traps: places where Lean's meaning differs from the usual one -/

def totalised : List (Name × String) := [
  (`Real.sqrt, "`Real.sqrt x` is 0 when x is negative"),
  (`Real.log, "`Real.log 0` is 0, and `Real.log x` is log|x| for negative x"),
  (`tsum, "an infinite sum `∑'` is 0 when the series does not converge"),
  (`finsum, "`∑ᶠ` is 0 when infinitely many terms are nonzero"),
  (`deriv, "`deriv f x` is 0 when f is not differentiable at x"),
  (`fderiv, "`fderiv` is 0 when f is not differentiable at the point"),
  (`MeasureTheory.integral, "an integral is 0 when the function is not integrable"),
  (`Nat.card, "`Nat.card` is 0 for infinite types"),
  (`Set.ncard, "`Set.ncard` is 0 for infinite sets"),
  (`Module.finrank, "`Module.finrank` is 0 for infinite-dimensional spaces"),
  (`SupSet.sSup, "over the reals, `sSup` of an empty or unbounded set is 0"),
  (`InfSet.sInf, "over the reals, `sInf` of an empty or unbounded set is 0; over ℕ the empty case is 0"),
  (`iSup, "over the reals, `⨆` of an unbounded family is 0"),
  (`iInf, "over the reals, `⨅` of an unbounded family is 0"),
  (`Nat.log, "`Nat.log b n` is rounded down, and is 0 when n = 0"),
  (`Nat.sqrt, "`Nat.sqrt` is rounded down")]

def isPosNumeral (e : Expr) : Bool :=
  match e.nat? with
  | some n => n > 0
  | none => match e.int? with
    | some i => i != 0
    | none => false

def readingTraps (e : Expr) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  let subterms := (e.foldlM (m := StateM (Array Expr)) (fun _ x => modify (·.push x)) ()) |>.run #[] |>.2
  let all := collectApps e #[] ++ subterms.flatMap (collectApps · #[])
  for x in all do
    let fn := x.getAppFn
    let args := x.getAppArgs
    let some c := fn.constName? | continue
    if c == ``HSub.hSub && args.size == 6 && args[0]!.isConstOf ``Nat then
      out := out.push ("nat-subtraction", "subtraction on ℕ stops at 0, so 2 - 5 = 0")
    if c == ``HDiv.hDiv && args.size == 6 then
      let t := args[0]!
      if t.isConstOf ``Nat || t.isConstOf ``Int then
        out := out.push ("integer-division", "division on ℕ and ℤ rounds, so 7 / 2 = 3")
      unless isPosNumeral args[5]! do
        out := out.push ("division-by-zero", "x / 0 is defined as 0, so check the divisor is assumed nonzero")
    if c == ``Inv.inv then
      out := out.push ("division-by-zero", "x / 0 is defined as 0, so check the divisor is assumed nonzero")
    if let some (_, msg) := totalised.find? (·.1 == c) then
      out := out.push ("junk-value", msg)
    -- `∃ x, P x → Q x` is nearly always meant to be `∃ x, P x ∧ Q x`
    if c == ``Exists && args.size == 2 then
      if let .lam _ _ (.forallE _ _ b _) _ := args[1]! then
        if !b.hasLooseBVar 0 then
          out := out.push ("exists-implies", "`∃ x, P x → Q x` holds as soon as some x fails P; `∃ x, P x ∧ Q x` is usually meant")
  let mut uniq : Array (String × String) := #[]
  for t in out do unless uniq.contains t do uniq := uniq.push t
  return uniq
where
  collectApps (e : Expr) (acc : Array Expr) : Array Expr :=
    match e with
    | .app f a => collectApps a (collectApps f (acc.push e))
    | .lam _ t b _ | .forallE _ t b _ => collectApps b (collectApps t acc)
    | .letE _ t v b _ => collectApps b (collectApps v (collectApps t acc))
    | .mdata _ b => collectApps b acc
    | .proj _ _ b => collectApps b acc
    | _ => acc

/-! ### The report -/

/-- Print `∃` with binder types, so the suggestion can be pasted back into a file. -/
def showExists (e : Expr) : MetaM Format :=
  withOptions (fun o => (o.setBool `pp.funBinderTypes true).setBool `pp.proofs true) (ppExpr e)

def oneLine (s : String) : String :=
  " ".intercalate ((s.split (·.isWhitespace)).toList.map (·.toString) |>.filter (· != ""))

def notationTypes : List Name :=
  [``ParserDescr, ``TrailingParserDescr, ``Macro, ``PrettyPrinter.Unexpander,
   ``Term.TermElab, ``PrettyPrinter.Delaborator.Delab]

def vet (chal thm : Name) (budget : Nat) : MetaM Json := do
  let env ← getEnv
  let some ci := env.find? thm
    | throwError "the file has no theorem named `{thm}`"
  let ty := ci.type
  unless ← isProp ty do
    throwError "`{thm}` is not a proposition, so there is nothing to prove"
  let mut fs : Array Finding := #[]
  let closure := localClosure env chal ty

  -- 1. Foundations: nothing the statement rests on may be assumed or left blank
  for n in closure do
    let some d := env.find? n | continue
    if d matches .axiomInfo _ then
      fs := fs.push { code := "axiom-in-statement", severity := "blocker", message := s!"the statement depends on `{n}`, an axiom declared in the file" }
    if ((bodyOf d).map (·.hasSorry)).getD false || d.type.hasSorry then
      fs := fs.push { code := "unfinished-definition", severity := "blocker", message := s!"the statement depends on `{n}`, which contains `sorry`" }
  if ty.hasSorry then
    fs := fs.push { code := "unfinished-statement", severity := "blocker", message := "the statement itself contains `sorry` or did not elaborate" }
  let rogue := env.constants.map₁.fold (init := #[]) fun acc n c =>
    if (c matches .axiomInfo _) && isLocal env chal n && !closure.contains n then acc.push n else acc
  for n in rogue do
    fs := fs.push { code := "extra-axiom", severity := "blocker", message := s!"the file declares an axiom `{n}`" }
  let broken := fs.any (·.severity == "blocker")
  let unportable := (closure.push thm).filter (isUnportable chal) |>.map fun n => (privateToUserName? n).getD n
  for n in unportable do
    unless unportable.any (fun m => m != n && m.isPrefixOf n) do
      fs := fs.push { code := "unportable-name", severity := "blocker", message := s!"`{n}` is private or has no name of its own, so no submission can match this statement and nobody could be paid", detail := "remove `private` (or add `public`, in a `module`), or give the instance a name" }

  -- 2. Shape of the statement
  let (needsWitness, constrained, unused, conclFalse, vacuity, expected, goal) ← forallTelescope ty fun xs concl => do
    -- `P → Q → False` says that P refutes Q. Q is the claim, so nobody should have to show that it can hold.
    let mut (xs, concl) := (xs, concl)
    if concl.isConstOf ``False && !xs.isEmpty then
      let claim ← inferType xs.back!
      if ← isProp claim then (xs, concl) := (xs.pop, mkNot claim)
    let mut needs := false      -- hypotheses the author wrote, which someone should show can hold
    let mut constrained := false -- those, or type class assumptions
    let mut unused : Array String := #[]
    for h : i in [0:xs.size] do
      let x := xs[i]
      let xt ← inferType x
      let bi ← x.fvarId!.getBinderInfo
      if bi.isInstImplicit then constrained := true
      if ← isProp xt then
        constrained := true
        unless bi.isInstImplicit do needs := true
      else
        if let some n := (← whnfR xt).getAppFn.constName? then
          if isLocal env chal n then
            needs := true
            constrained := true
        let mut used := concl.containsFVar x.fvarId!
        for y in xs[i+1:] do
          if (← inferType y).containsFVar x.fvarId! then used := true
        unless used || bi.isInstImplicit do unused := unused.push (toString (← x.fvarId!.getUserName))
    let vac ← mkForallFVars xs (mkConst ``False)
    let mut ex := mkConst ``True
    for x in xs.reverse do
      ex ← mkAppM ``Exists #[← mkLambdaFVars #[x] ex]
    let conclFalse := concl.isConstOf ``False
    return (needs && !conclFalse, constrained, unused, conclFalse, vac, ex, ← mkForallFVars xs concl)
  for u in unused do
    fs := fs.push { code := "unused-variable", severity := "warning", message := s!"variable `{u}` is never used, which often means a typo or a missing hypothesis" }

  let suggested := oneLine (toString (← showExists
    (expected.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero))))

  -- 3. Can the hypotheses hold together? Is the statement already settled?
  let mut hypStatus := if needsWitness then "unknown" else "none"
  let mut hypDetail := ""
  unless broken do
    if constrained && !conclFalse then
      if let some (tac, _) ← tryProve chal vacuity budget then
        hypStatus := "contradictory"
        fs := fs.push { code := "vacuous", severity := "blocker", message := "the hypotheses contradict each other, so the statement holds for no interesting reason", detail := s!"`{tac}` derives False from the hypotheses alone" }
    if hypStatus != "contradictory" then
      let (_, s) ← (tryCatchRuntimeEx (limited budget (do
          let r ← withLocalDeclD `h goal fun h => do
            let (_, s) ← (search goal h #[] 3000).run {}
            let c ← s.counter.mapM fun (v, pf) => do return (v, ← mkLambdaFVars #[h] pf)
            return { s with counter := c }
          return ((), r))) (fun _ => return ((), {})))
      let mut refuted := false
      if let some (vals, pf) := s.counter then
        if ← certified (mkNot goal) pf then
          refuted := true
          fs := fs.push { code := "false", severity := "blocker", message := "the statement is false as written", detail := s!"counterexample: {← showVals vals}" }
      unless refuted do
        if let some (tac, _) ← tryProve chal (mkNot ty) budget then
          refuted := true
          fs := fs.push { code := "false", severity := "blocker", message := "the statement is false as written", detail := s!"`{tac}` proves its negation" }
      unless refuted do
        if let some (tac, _) ← tryProve chal ty budget then
          fs := fs.push { code := "trivial", severity := "blocker", message := "standard automation already proves this, so there is nothing to pay for", detail := s!"closed by `{tac}`" }
        else if let some (_, pf) ← tryProve chal ty budget #["exact?"] then
          fs := fs.push { code := "known", severity := "blocker", message := "the library already contains this result", detail := ← headLemma pf }
      if needsWitness then
        if let some vals := s.witness then
          hypStatus := "satisfiable"
          hypDetail := s!"they hold at {← showVals vals}"
        else
          -- the author may supply `theorem <name>.witness : <expected>`
          let wn := thm ++ `witness
          let mut supplied := false
          if let some w := env.find? wn then
            let axs ← collectAxioms wn
            -- A witness in one universe is enough, so the author may write plain `Type`.
            let levels ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
            if (← isDefEq w.type (expected.instantiateLevelParams ci.levelParams levels)) && axs.all (standardAxioms.contains ·) then
              supplied := true
              hypStatus := "satisfiable"
              hypDetail := s!"proved by `{wn}`"
            else
              fs := fs.push { code := "bad-witness", severity := "blocker", message := s!"`{wn}` does not prove that the hypotheses can hold", detail := if axs.contains ``sorryAx then "its proof contains `sorry`" else s!"expected: {suggested}" }
          unless supplied do
            if let some (tac, _) ← tryProve chal expected budget then
              hypStatus := "satisfiable"
              hypDetail := s!"`{tac}` proves that they can hold together"
        if hypStatus == "unknown" && !fs.any (·.code == "bad-witness") then
          fs := fs.push { code := "no-witness", severity := "warning", message := "nobody has shown that the hypotheses can all hold at once", detail := s!"add this to the file: theorem {thm}.witness : {suggested} := ..." }

  -- 4. Definitions a reader has to trust
  let mut defs : Array Json := #[]
  for n in closure do
    let some d := env.find? n | continue
    let kind := match d with
      | .defnInfo _ => "def" | .inductInfo _ => "inductive" | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom" | .thmInfo _ => "theorem" | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor" | .quotInfo _ => "quotient"
    if isUserFacing n && !env.isProjectionFn n && ["def", "inductive", "opaque", "axiom"].contains kind then
      let doc := (← findDocString? env n).getD ""
      defs := defs.push (Json.mkObj [("name", toJson (toString n)), ("kind", toJson kind),
        ("type", toJson (toString (← ppExpr d.type))), ("doc", toJson doc.trimAscii.toString)])
      if doc.isEmpty then
        fs := fs.push { code := "undocumented-definition", severity := "info", message := s!"`{n}` has no docstring saying what it is meant to capture" }
    if d matches .opaqueInfo _ then
      fs := fs.push { code := "opaque-definition", severity := "warning", message := s!"`{n}` is opaque, so nothing can be proved from its definition" }
    if let .defnInfo v := d then
      let (cls, ignored, constant) ← lambdaTelescope v.value fun xs body => do
        let cls := (← isClass? (← inferType body)).isSome
        let mut ign : Array String := #[]
        for x in xs do
          if (← x.fvarId!.getBinderInfo).isExplicit && !body.containsFVar x.fvarId! then
            let mut later := false
            for y in xs do
              if (← inferType y).containsFVar x.fvarId! then later := true
            unless later do ign := ign.push (toString (← x.fvarId!.getUserName).eraseMacroScopes)
        return (cls, ign, body.isConstOf ``True || body.isConstOf ``False)
      if cls && !(d.type.getUsedConstants.any (isLocal env chal ·)) then
        fs := fs.push { code := "overridden-instance", severity := "warning", message := s!"`{n}` replaces standard behaviour: {← ppExpr d.type}", detail := "symbols such as + or < may not mean what they normally do" }
      else if isUserFacing n then
        if constant then
          fs := fs.push { code := "placeholder-definition", severity := "warning", message := s!"`{n}` is just `True` or `False`" }
        else if !ignored.isEmpty then
          fs := fs.push { code := "ignored-argument", severity := "warning", message := s!"`{n}` ignores its argument(s) {", ".intercalate ignored.toList}" }
  let customNotation := env.constants.map₁.fold (init := false) fun acc n c =>
    acc || (isLocal env chal n && (c.type.getAppFn.constName?.map notationTypes.contains).getD false)
  if customNotation then
    fs := fs.push { code := "custom-notation", severity := "warning", message := "the file defines its own notation, so review the raw form of the statement" }

  -- 5. Reading traps, in the statement and in the definitions behind it
  let mut traps := (readingTraps ty).map (·, "the statement")
  for n in closure do
    if let some (.defnInfo v) := env.find? n then
      if isUserFacing n then traps := traps ++ (readingTraps v.value).map (·, s!"`{n}`")
  for ((code, msg), place) in traps do
    fs := fs.push { code, severity := "warning", message := msg, detail := s!"appears in {place}" }

  -- 6. Is there anything left to prove?
  if let some v := bodyOf ci then
    if !v.hasSorry && !(← collectAxioms thm).contains ``sorryAx then
      fs := fs.push { code := "already-proved", severity := "warning", message := "the file already contains a complete proof" }

  let otherModules := (ty.getUsedConstants.filterMap fun n => do
      let idx ← env.getModuleIdxFor? n
      let m ← env.header.moduleNames[idx.toNat]?
      if m == chal || [`Init, `Std, `Lean, `Mathlib, `Batteries].contains m.getRoot then none else some (toString m))
  let raw ← withOptions (fun o => ((o.setBool `pp.notation false).setBool `pp.fullNames true).setBool `pp.funBinderTypes true) (ppExpr ty)
  return Json.mkObj [
    ("theorem", toJson (toString thm)),
    ("statement", toJson (toString (← ppExpr ty))),
    ("statement_raw", toJson (toString raw)),
    ("canonical", toJson (canonical env chal ci)),
    ("hypotheses", Json.mkObj [("status", toJson hypStatus), ("detail", toJson hypDetail)]),
    ("definitions", Json.arr defs),
    ("project_modules", toJson otherModules.toList.eraseDups),
    ("findings", toJson fs)]

/-! ### Can the file run code of its own?

Lean files can run code while they compile and again when they are imported, and such code can
forge the report above. So this part never compiles or imports the file. It parses the source with
the syntax of the file's imports, and lists everything that is not known to be harmless. -/

/-- Commands that declare or print something and run nothing that the file defines. -/
def plainCommands : List Name := [
  ``Parser.Command.declaration, ``Parser.Command.mutual, ``Parser.Command.in, ``Parser.Command.deriving,
  ``Parser.Command.section, ``Parser.Command.namespace, ``Parser.Command.end, ``Parser.Command.open,
  ``Parser.Command.export, ``Parser.Command.variable, ``Parser.Command.universe, ``Parser.Command.include,
  ``Parser.Command.omit, ``Parser.Command.set_option, ``Parser.Command.attribute, ``Parser.Command.notation,
  ``Parser.Command.mixfix, ``Parser.Command.moduleDoc, ``Parser.Command.addDocString, ``Parser.Command.check,
  ``Parser.Command.synth, ``Parser.Command.print, ``Parser.Command.printAxioms, ``Parser.Command.eoi,
  ``Parser.Command.assertNotExists, ``Parser.Command.assertNotImported,
  `lemma, `Batteries.Tactic.Lemma.lemmaCmd, `Batteries.Tactic.Alias.alias, `Batteries.Tactic.Alias.aliasLR,
  `Mathlib.Notation3.notation3]

def notationCommands : List Name := [
  ``Parser.Command.notation, ``Parser.Command.mixfix, `Mathlib.Notation3.notation3]

/-- What to carry out for `cmd`, so that the rest of the file is parsed as Lean will parse it.

The scan does not carry out a notation that contains active parts, because `notation3` elaborates
its right-hand side and would run them. Declarations do not belong here for the same reason.

The scan does not know the file's definitions, so `open A B` could stop at an `A` that comes from a
`structure` and leave the notation of `B` inactive. That is why this opens them one at a time. -/
partial def parsingSteps (cmd : Syntax) : List Syntax :=
  let openOne (ns : Syntax) : Syntax := Unhygienic.run `(command| open $(⟨ns⟩):ident)
  let openScoped (ns : Syntax) : Syntax := Unhygienic.run `(command| open scoped $(⟨ns⟩):ident)
  if cmd.isOfKind ``Parser.Command.open then
    let decl := cmd[1]
    if decl.isOfKind ``Parser.Command.openSimple then decl[0].getArgs.toList.map openOne
    else if decl.isOfKind ``Parser.Command.openScoped then decl[1].getArgs.toList.map openScoped
    else if decl.isOfKind ``Parser.Command.openOnly then []
    else [openOne decl[0]]
  else if cmd.isOfKind ``Parser.Command.in then
    let before := [``Parser.Command.open, ``Parser.Command.set_option]
    if before.contains cmd[0].getKind && definesNotation cmd[2] && !(parsingSteps cmd[2]).isEmpty then [cmd] else []
  else if [``Parser.Command.section, ``Parser.Command.namespace, ``Parser.Command.end, ``Parser.Command.set_option].contains
      cmd.getKind || definesNotation cmd then [cmd]
  else []
where
  definesNotation (cmd : Syntax) : Bool :=
    if cmd.isOfKind ``Parser.Command.in then definesNotation cmd[2] else notationCommands.contains cmd.getKind

/-- A second line of defence. With a symbol like `("`, a mistake above could make Lean and the scan
disagree on where a string ends, and code could hide in what looks like one. -/
def confusesText (cmd : Syntax) : Bool :=
  (cmd.find? fun x =>
    match x.isStrLit? with
    | some symbol => ["\"", "--", "/-", "«"].any fun mark => (symbol.splitOn mark).length > 1
    | none => false).isSome

/-- Attributes that do not hand a definition to Lean as part of a tactic, an elaborator or compiled code. -/
def plainAttributes : List String := [
  "simp", "ext", "instance", "reducible", "irreducible", "semireducible", "inline", "always_inline", "noinline",
  "specialize", "class", "default_instance", "elab_as_elim", "refl", "symm", "trans", "congr", "coe", "norm_cast",
  "push_cast", "simps", "simps!", "to_additive", "to_dual", "deprecated", "nolint", "match_pattern", "grind", "gcongr",
  "mono", "expose", "mk_iff", "instance_reducible", "induction_eliminator", "cases_eliminator",
  "inherit_doc", "macro_inline", "push", "parity_simps", "mfld_simps"]

/-- Keywords that run code from inside a term or a proof, or that replace a definition's code. -/
def activeKeywords : List String := ["by_elab", "run_tac", "eval%", "include_str", "unsafe", "tactic"]

/-- Code that reads or writes files, or that builds syntax, nearly always names one of these. -/
def activeNames : List String := ["IO", "BaseIO", "EIO", "FS", "Lean", "Lake"]

/-- `$(...)`. In a notation, Lean copies it into the macro that it generates, and so runs it.
Elsewhere it is part of a quotation, or of a term like `congr($h x)`, and does nothing by itself. -/
def isSplice (x : Syntax) : Bool :=
  match x.getKind with
  | .str _ s => s.startsWith "antiquot"
  | _ => false

/-- The word that a command or an attribute starts with, after any docstring, attributes and modifiers. -/
partial def firstWord? : Syntax → Option String
  | .atom _ w => some w.trimAscii.toString
  | .ident _ _ n _ => some (toString n)
  | .node _ k args =>
    if [``Parser.Command.declModifiers, ``Parser.Command.docComment, ``Parser.Term.attributes, ``Parser.Term.attrKind].contains k
    then none
    else args.findSome? firstWord?
  | .missing => none

def firstWord (stx : Syntax) : String := (firstWord? stx).getD (toString stx.getKind)

partial def activeParts (cmd : Syntax) : Array String := Id.run do
  let mut out := #[]
  if !plainCommands.contains cmd.getKind then out := out.push (firstWord cmd)
  if cmd.isOfKind ``Parser.Command.in then
    out := out ++ activeParts cmd[0] ++ activeParts cmd[2]
  if cmd.isOfKind ``Parser.Command.moduleDoc then return out
  for x in cmd.topDown do
    if x.isOfKind ``Parser.Term.attrInstance then
      let name := firstWord x[1]
      unless plainAttributes.contains name do out := out.push s!"@[{name}]"
    if parsingSteps.definesNotation cmd && isSplice x then out := out.push "$(...)"
    match x with
    | .atom _ w => if activeKeywords.contains w.trimAscii.toString then out := out.push w.trimAscii.toString
    | .ident _ _ n _ =>
      for part in n.components do
        if activeNames.contains part.toString then out := out.push part.toString
    | _ => pure ()
  return out

partial def scan (path : String) : IO (Array String) := do
  let input ← IO.FS.readFile path
  let ictx := Parser.mkInputContext input "file"
  let (header, start, messages) ← Parser.parseHeader ictx
  let (env, messages) ← processHeader header {} messages ictx
  for m in messages.toList do
    if m.severity == .error then throw <| IO.userError (← m.data.toString)
  let ctx : Command.Context := { fileName := "file", fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
  let rec go (state : Command.State) (at_ : Parser.ModuleParserState) (out : Array String) : IO (Array String) := do
    let scope := state.scopes.head!
    let (cmd, next, errors) := Parser.parseCommand ictx
      { env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } at_ {}
    -- What cannot be parsed uses syntax that the file defines, so nothing after it can be trusted either.
    if errors.hasErrors then return out.push "syntax of its own"
    let active := activeParts cmd
    let mut out := out ++ active
    if Parser.isTerminalCommand cmd then return out
    let steps := parsingSteps cmd
    if parsingSteps.definesNotation cmd then
      if confusesText cmd then out := out.push "a notation that contains a quote or a comment sign"
      -- Carrying out an active one could run its code here, and the rest cannot be read without it.
      if steps.isEmpty || !active.isEmpty then return out.push "syntax of its own"
    let mut state := state
    for step in steps do
      if let .ok (_, after) ← ((Command.elabCommand step).run ctx |>.run state).toIO' then state := after
    go state next out
  let found ← go (Command.mkState env {} {}) start #[]
  return found.toList.eraseDups.toArray

/-- The file's imports need their initializers, or their syntax is missing. The file itself is never imported. -/
unsafe def scanWithImportsUnsafe (path : String) : IO (Array String) := do
  enableInitializersExecution
  scan path

@[implemented_by scanWithImportsUnsafe]
opaque scanWithImports (path : String) : IO (Array String)

/-- `#bounty_scan "in.lean" "out.json"` -/
elab "#bounty_scan " file:str out:str : command => do
  IO.FS.writeFile out.getString (toJson (← scanWithImports file.getString)).compress
  -- The scan registered the imports' extensions, which this file's own environment does not have. Stop here.
  IO.Process.exit 0

/-- `#bounty_vet Module theorem budget "out.json"`. The theorem may be left out if it is clear. -/
elab "#bounty_vet " m:ident t:(ident)? b:num out:str : command => liftTermElabM do
  let thm ← match t with
    | some t => pure t.getId
    | none => chooseTheorem m.getId
  let j ← vet m.getId thm b.getNat
  IO.FS.writeFile out.getString j.pretty

end BountyGate
