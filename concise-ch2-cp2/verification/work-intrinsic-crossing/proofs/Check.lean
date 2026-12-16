import Lean

/- Read locally generated data without importing the source project.
   Recheck every declaration from an empty trust-zero environment.
   Run only on the hash-verified binary files for this Lean version. -/
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Lean

private def checkKernel (input : Std.HashMap Name ConstantInfo) (start : Environment) :
    IO Environment := do
  let mut pending : Array (Name × NameSet × Declaration) := #[]
  for (n, c) in input.toList do
    let mut deps := c.getUsedConstantsAsSet
    let decl : Declaration ← match c with
      | .thmInfo v => pure (.thmDecl v)
      | .defnInfo v => pure (.defnDecl v)
      | .opaqueInfo v => pure (.opaqueDecl v)
      | .inductInfo v => do
        if v.all.head? != some n then continue
        deps := {}
        let mut types := #[]
        for name in v.all do
          let info := input[name]!.inductiveVal!
          let mut ctors := #[]
          for dep in info.type.getUsedConstants do deps := deps.insert dep
          for key in info.ctors do
            let typ := input[key]!.type
            for dep in typ.getUsedConstants do deps := deps.insert dep
            ctors := ctors.push ({ name := key, type := typ } : Constructor)
          types := types.push ({ name, type := info.type, ctors := ctors.toList } : InductiveType)
        for name in v.all do deps := deps.erase name
        pure (.inductDecl v.levelParams v.numParams types.toList false)
      | .ctorInfo _ | .recInfo _ => continue
      | _ => throw (IO.userError s!"Unsupported {n}")
    pending := pending.push (n, deps, decl)
  let mut k := start.toKernelEnv
  while !pending.isEmpty do
    let mut todo := #[]
    for (n, deps, decl) in pending do
      if deps.toList.all (fun m => (k.find? m).isSome) then
        match k.addDeclCore 0 decl none with
        | .ok after => k := after
        | .error ex => throw (IO.userError s!"Kernel rejected {n}: {← ex.toMessageData {} |>.toString}")
      else
        todo := todo.push (n, deps, decl)
    if todo.size == pending.size then
      for (n, deps, decl) in todo do
        if let .inductDecl .. := decl then
          IO.println s!"Blocked {n} on {deps.toList.filter (fun m => (k.find? m).isNone)}"
      throw (IO.userError s!"Unresolved kernel dependencies for {todo[0]!.1} ({todo.size} pending)")
    pending := todo
  return Environment.ofKernelEnv k

private def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"
  | .opaqueInfo _ => "opaque"


/- Compare every graph in the standalone source with its checked declaration.
   This comparison adds nothing to the environment used for kernel replay. -/
private def compareGraphs (input : Std.HashMap Name ConstantInfo) (file : String) : IO Unit := do
  let (bare, _) ← readModuleData file
  unless bare.imports.size == 1 && bare.imports[0]!.module == `Init do
    throw (IO.userError "Incidence must have only the implicit Init import")
  let ns := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
  let roots : List Name := [`CrossAdd, `CrossAt, `Crossing, `CrossCube, `CrossDual, `CrossStar, `CrossPair, `CrossForm, `CrossDenominator, `CrossDomain, `CrossMetric, `CrossQuadrance, `CrossSpread, `CrossDifference, `CrossPower, `CrossBit, `CrossBoth, `CrossEitherBit, `CrossMul, `CrossSquare, `CrossStep, `CrossValue, `chordWord, `Chord]
  let drawn := roots.map (fun n => ns ++ n)
  let plane := `Concise.NativeIncidencePlane
  let primitives := [`Origin,`Radial,`Grid,`Same,`Corner].map (fun n => plane ++ n)
  let book := `Concise.NativeIncidenceDiagram.LocalBook
  let tree := book ++ `Profile.Seed.Expr
  let grammar := tree :: [`zero,`unit,`imag,`shift,`rec].map (fun n => tree ++ n)
  let names := drawn ++ primitives ++ [book ++ `SameRow] ++ grammar
  for n in names do
    let some c := bare.constants.find? (fun d => d.name == n)
      | throw (IO.userError s!"Missing standalone formula {n}")
    let some d := input[n]? | throw (IO.userError s!"Missing verified formula {n}")
    unless kindOf c == kindOf d && c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throw (IO.userError s!"Different formula {n}")
    match c, d with
    | .ctorInfo a, .ctorInfo b => unless a == b do throw (IO.userError s!"Constructor {n}")
    | .recInfo a, .recInfo b => unless a == b do throw (IO.userError s!"Recursor {n}")
    | .inductInfo a, .inductInfo b =>
      unless a.ctors == b.ctors && a.all == b.all do throw (IO.userError s!"Grammar {n}")
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throw (IO.userError s!"Unexpected kind {n}")

def main (args : List String) : IO Unit := do
  let file :: rest := args | throw (IO.userError "Expect a proof file")
  let (data,_) ← readModuleData file
  unless data.imports.isEmpty && data.entries.isEmpty && data.extraConstNames.isEmpty &&
      data.constNames == data.constants.map ConstantInfo.name do
    throw (IO.userError "Unexpected module content")
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  for c in data.constants do
    if c.isAxiom || c.isUnsafe || c.isPartial || c.name == `sorryAx || input.contains c.name then
      throw (IO.userError s!"Rejected {c.name}")
    if let .quotInfo _ := c then throw (IO.userError "Quotient primitive")
    if let .thmInfo _ := c then proofs := proofs+1
    input := input.insert c.name c
  let root := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cross_selection
  let some (.thmInfo _) := input[root]? | throw (IO.userError "Missing crossing selection theorem")
  match rest with
  | [] => pure ()
  | [bare] => compareGraphs input bare
  | _ => throw (IO.userError "Expect a proof and optional standalone formula file")
  let start ← mkEmptyEnvironment 0
  unless start.constants.toList.isEmpty && start.header.moduleNames.isEmpty &&
      start.header.trustLevel == 0 do throw (IO.userError "Expected empty environment")
  let checked ← checkKernel input start
  unless checked.header.moduleNames.isEmpty && checked.header.trustLevel == 0 do
    throw (IO.userError "Unexpected kernel configuration")
  for (n, c) in input.toList do
    let some d := checked.checked.get.find? n | throw (IO.userError s!"Not replayed {n}")
    match c, d with
    | .ctorInfo a, .ctorInfo b => unless a == b do throw (IO.userError s!"Constructor {n}")
    | .recInfo a, .recInfo b => unless a == b do throw (IO.userError s!"Recursor {n}")
    | .ctorInfo _, _ | .recInfo _, _ => throw (IO.userError s!"Wrong kind {n}")
    | _, _ => pure ()
    unless kindOf c == kindOf d && c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throw (IO.userError s!"Changed constant {n}")

  unless checked.constants.toList.length == input.size do
    throw (IO.userError "Unexpected final kernel size")
  IO.println s!"Checked {input.size} declarations including {proofs} proofs with no imports, no axioms and trust level zero"
