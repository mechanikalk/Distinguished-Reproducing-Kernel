import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean Elab Command
namespace LowerPreservation

def oldPrivate : Name := (Name.str (Name.str (Name.str (Name.num (Name.str (Name.str (Name.str Name.anonymous "_private") "Concise") "IncidenceValidity") 0) "Concise") "IncidenceValidity") "cross_nonzero_inputs")
def newPrivate : Name := (Name.str (Name.str (Name.str (Name.num (Name.str (Name.str (Name.str Name.anonymous "_private") "Concise") "IncidenceValidityBase") 0) "Concise") "IncidenceValidity") "cross_nonzero_inputs")
def rename (n : Name) : Name := if n == oldPrivate then newPrivate else n

partial def normalize (doRename : Bool) : Expr → Expr
  | .const n us => .const (if doRename then rename n else n) us
  | .app f a => .app (normalize doRename f) (normalize doRename a)
  | .lam _ t b bi => .lam .anonymous (normalize doRename t) (normalize doRename b) bi
  | .forallE _ t b bi => .forallE .anonymous (normalize doRename t) (normalize doRename b) bi
  | .letE _ t v b nd => .letE .anonymous (normalize doRename t) (normalize doRename v) (normalize doRename b) nd
  | .mdata _ b => normalize doRename b
  | .proj n i b => .proj (if doRename then rename n else n) i (normalize doRename b)
  | other => other

def kind : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"
  | .axiomInfo _ => "axiom"

def namesEq (a b : List Name) : Bool := a.map rename == b.map rename

def rulesNorm (a : List RecursorRule) : List RecursorRule :=
  a.map fun r => {r with ctor := rename r.ctor, rhs := normalize true r.rhs}

def metadataEq (a b : ConstantInfo) : Bool :=
  match a,b with
  | .defnInfo x,.defnInfo y => x.hints == y.hints && x.safety == y.safety && namesEq x.all y.all
  | .thmInfo x,.thmInfo y => namesEq x.all y.all
  | .opaqueInfo x,.opaqueInfo y => x.isUnsafe == y.isUnsafe && namesEq x.all y.all
  | .inductInfo x,.inductInfo y =>
      x.numParams == y.numParams && x.numIndices == y.numIndices && namesEq x.all y.all &&
      namesEq x.ctors y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x,.ctorInfo y => rename x.induct == rename y.induct && x.cidx == y.cidx &&
      x.numParams == y.numParams && x.numFields == y.numFields && x.isUnsafe == y.isUnsafe
  | .recInfo x,.recInfo y => namesEq x.all y.all && x.numParams == y.numParams &&
      x.numIndices == y.numIndices && x.numMotives == y.numMotives && x.numMinors == y.numMinors &&
      rulesNorm x.rules == rulesNorm y.rules && x.k == y.k && x.isUnsafe == y.isUnsafe
  | _,_ => kind a == kind b

def owned (env : Environment) (modules : Array Name) : Array Name :=
  (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if modules.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt

def refs (e : Expr) : Array String := (e.getUsedConstants.qsort Name.lt).map Name.toString

def owner (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx]!.toString
  | none => "<none>"


def normalizedRefs (e : Expr) : Array String := ((e.getUsedConstants.map rename).qsort Name.lt).map Name.toString

def modules : Array Name := #[`Concise.IncidenceValidityBase,`Concise.ProjectiveArithmetic,`Concise.CarriedArithmetic,`Concise.IncidenceReciprocalCoordinates,`Concise.IncidenceValidity,`Concise.ProjectiveReciprocal,`Concise.ProjectiveInterpretation,`Concise.CarriedInterpretation,`Concise.ProductSolution,`Concise.HermitianCycles,`Concise.ProjectorCertificateSemantics,`Concise.ClosedCycles,`Concise.CrossPole,`Concise.DiagonalPackets,`Concise.GramTriangle,`Concise.QuadranceSpread,`Concise.TrianglePhase,`Concise.BisectorDescent,`Concise.CompactProjectionOptimality,`Concise.ExteriorGeometry,`Concise.HyperbolicPositiveCone,`Concise.ProjectionCoefficientSemantics,`Concise.TraceProjectors,`Concise.ArbitraryHermitianGeometry,`Concise.BisectorReadouts,`Concise.CompactAngularDistance,`Concise.GeometricNormalization,`Concise.HyperbolicTriangle,`Concise.CarriedCertificate,`Concise.CarriedTransport,`Concise.CompactAngularTopology,`Concise.GenericTraceProjectors,`Concise.HyperbolicMetric,`Concise.PairingPreservingMaps,`Concise.ClosedProjectorCycles,`Concise.CommutatorSpread,`Concise.CompactDistance,`Concise.CompatibleCertificate,`Concise.HyperbolicBallEstimate,`Concise.PowerCertificateSemantics,`Concise.ProjectionSolution,`Concise.ProjectorCovariance,`Concise.StoredFactorTransport,`Concise.AffineStabilizerMoment,`Concise.FrameCompletion,`Concise.HyperbolicTopology,`Concise.IncidenceSolution,`Concise.PowerCertificateSolution,`Concise.ProjectorCertificateSolution,`Concise.FrameCompletionExtension,`Concise.SignedIncidenceSolution,`Concise.SignedMetricReadout,`Concise.FieldIncidenceSolution,`Concise.ProjectiveFrameCalibration,`Concise.RadialMoment,`Concise.RadialLogReadouts,`Concise.LogarithmDomain,`Concise.KernelModulus]
def changed : Array Name := #[`Concise.ProjectiveArithmetic.arithmetic_valid,`Concise.CarriedArithmetic.state_add_model,`Concise.CarriedArithmetic.state_mul_model,`Concise.CarriedArithmetic.state_neg_model,`Concise.CarriedArithmetic.state_sub_model,`Concise.CarriedArithmetic.state_arithmetic_valid]
def transfers : Array Name := #[`Concise.IncidenceValidity.valid_of_nonzero,`Concise.IncidenceValidity.valid_iff_nonzero,`Concise.IncidenceValidity.addition_of_formula,`Concise.IncidenceValidity.addition_of_accepted,`Concise.IncidenceValidity.multiplication_of_formula,`Concise.IncidenceValidity.multiplication_of_accepted,`Concise.IncidenceValidity.negation_of_formula,`Concise.IncidenceValidity.negation_of_accepted,`Concise.IncidenceValidity.subtraction_of_formula,`Concise.IncidenceValidity.subtraction_of_accepted,(Name.str (Name.str (Name.str (Name.num (Name.str (Name.str (Name.str Name.anonymous "_private") "Concise") "IncidenceValidity") 0) "Concise") "IncidenceValidity") "cross_nonzero_inputs")]

def focusedSyntax : CommandElabM Unit := do
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/next-lower-validity-review"
  let path ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((System.FilePath.mk "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/concise-candidate") :: path)
  let imports := #[{module := `Concise.CarriedArithmetic}, {module := `Concise.IncidenceValidity}]
  let old ← liftIO <| importModules imports {} 0
  liftIO <| searchPathRef.set path
  let new ← liftIO <| importModules imports {} 0
  let mut rows : Array Json := #[]
  for n in changed.push oldPrivate do
    let target := rename n
    let some a := old.find? n | throwError "Missing old focus"
    let some b := new.find? target | throwError "Missing new focus"
    unless a.type == b.type && a.levelParams == b.levelParams && kind a == kind b do
      throwError "Focused statement changed {n}"
    let some oldBody := a.value? (allowOpaque := true) | throwError "Old proof unavailable"
    let some newBody := b.value? (allowOpaque := true) | throwError "New proof unavailable"
    let oldRefs := refs oldBody
    let newRefs := refs newBody
    let removed := oldRefs.filter (!newRefs.contains ·)
    let added := newRefs.filter (!oldRefs.contains ·)
    let oldAxioms := (← withEnv old (collectAxioms n)).qsort Name.lt
    let newAxioms := (← withEnv new (collectAxioms target)).qsort Name.lt
    if n == oldPrivate then
      unless newAxioms.all oldAxioms.contains do throwError "Additional private-helper axiom"
      unless added.isEmpty && removed.size == 11 && oldBody != newBody do
        throwError "Unexpected private proof reference delta"
      let printBody := fun e => liftTermElabM <| withOptions
        (fun o => (o.setBool `pp.all true).set `pp.maxSteps (1000000 : Nat)) do
          return (← Meta.ppExpr e).pretty
      let oldDisplay ← withEnv old (printBody oldBody)
      let newDisplay ← withEnv new (printBody newBody)
      liftIO <| IO.FS.writeFile (directory / "private-helper-old-proof.txt") oldDisplay
      liftIO <| IO.FS.writeFile (directory / "private-helper-new-proof.txt") newDisplay
    else
      unless oldAxioms == newAxioms do throwError "Changed public proof axiom set {n}"
    for ax in newAxioms do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {n}: {ax}"
    rows := rows.push <| Json.mkObj [
      ("old_name",toJson n.toString),("new_name",toJson target.toString),
      ("raw_type_equal",toJson true),("universes_equal",toJson true),("kind_equal",toJson true),
      ("raw_body_equal",toJson (oldBody == newBody)),
      ("old_body_references",toJson oldRefs),("new_body_references",toJson newRefs),
      ("removed_body_references",toJson removed),("added_body_references",toJson added),
      ("old_builtin_axioms",toJson (oldAxioms.map Name.toString)),
      ("new_builtin_axioms",toJson (newAxioms.map Name.toString)),
      ("builtin_axiom_sets_equal",toJson (oldAxioms == newAxioms)),
      ("private_reelaboration",toJson (n == oldPrivate))]
  liftIO <| IO.FS.writeFile (directory / "focused-proof-and-axiom-review.json") (Json.pretty <| Json.mkObj [
    ("status",toJson "passed-focused-review"),("root_count",toJson rows.size),("rows",Json.arr rows),
    ("scope",toJson "Six public proof replacements and one copied private helper re-elaborated under narrower imports. Exact raw type/universe/kind checks and full direct proof references, plus built-in axiom collection in each private environment. Pretty-printed proof displays are diagnostic; exact raw Expr comparison reports the private proof difference honestly.")])
  logInfo "Focused seven-root raw-proof/reference/axiom comparison passed"
end LowerPreservation
