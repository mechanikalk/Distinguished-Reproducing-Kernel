import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean Elab Command
namespace AllOldTypes

partial def normalize : Expr → Expr
  | .app f a => .app (normalize f) (normalize a)
  | .lam _ t b bi => .lam .anonymous (normalize t) (normalize b) bi
  | .forallE _ t b bi => .forallE .anonymous (normalize t) (normalize b) bi
  | .letE _ t v b nd => .letE .anonymous (normalize t) (normalize v) (normalize b) nd
  | .mdata _ b => normalize b
  | .proj n i b => .proj n i (normalize b)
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

def owned (env : Environment) : Array Name :=
  (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    let mod := env.header.moduleNames[idx]!.toString
    if mod == "Concise" || mod.startsWith "Concise." then some n else none).toArray.qsort Name.lt

run_cmd do
  let originalPath ← liftIO searchPathRef.get
  let old ← liftIO <| importModules #[
    {module := `Concise.AffineStabilizerMoment},
    {module := `Concise.ArbitraryHermitianGeometry},
    {module := `Concise.BisectorDescent},
    {module := `Concise.CarriedArithmetic},
    {module := `Concise.CarriedCertificate},
    {module := `Concise.CarriedInterpretation},
    {module := `Concise.CarriedTransport},
    {module := `Concise.ChartAdmission},
    {module := `Concise.ClosedCycles},
    {module := `Concise.ClosedProjectorCycles},
    {module := `Concise.CommutatorSpread},
    {module := `Concise.CompactAngularDistance},
    {module := `Concise.CompactAngularTopology},
    {module := `Concise.CompactCubicCore},
    {module := `Concise.CompactDistance},
    {module := `Concise.CompactProjectionOptimality},
    {module := `Concise.CompatibleCertificate},
    {module := `Concise.CompatibleLogic},
    {module := `Concise.ComplexInterpretation},
    {module := `Concise.ConstructiveAProofDecoder},
    {module := `Concise.ConstructiveArithmeticDecoder},
    {module := `Concise.ConstructiveCertifiedSoundness},
    {module := `Concise.ConstructiveCodeChecker},
    {module := `Concise.ConstructiveCompleteness},
    {module := `Concise.ConstructiveFormulaDecoder},
    {module := `Concise.ConstructiveFormulaRoundtrip},
    {module := `Concise.ConstructiveNProofDecoder},
    {module := `Concise.ConstructiveScope},
    {module := `Concise.ConstructiveScopeBridge},
    {module := `Concise.ConstructiveSoundness},
    {module := `Concise.ConstructiveStoredFormula},
    {module := `Concise.ConstructiveTraceChecker},
    {module := `Concise.ConstructiveTraceDecoder},
    {module := `Concise.ConstructiveTraceEncoder},
    {module := `Concise.ConstructiveTreeChecker},
    {module := `Concise.ConstructiveWitness},
    {module := `Concise.CrossPole},
    {module := `Concise.CubicBridge},
    {module := `Concise.CubicCertificate},
    {module := `Concise.CubicCheckerBridge},
    {module := `Concise.CubicCheckerCore},
    {module := `Concise.CubicSolution},
    {module := `Concise.DiagonalPackets},
    {module := `Concise.ExteriorGeometry},
    {module := `Concise.FieldIncidenceSolution},
    {module := `Concise.FoundationBoundary},
    {module := `Concise.FourFamilySelection},
    {module := `Concise.FrameCompletion},
    {module := `Concise.FrameCompletionExtension},
    {module := `Concise.GenericTraceProjectors},
    {module := `Concise.GeometricNegation},
    {module := `Concise.GeometricNormalization},
    {module := `Concise.Geometry},
    {module := `Concise.GramTriangle},
    {module := `Concise.HamiltonianNormalization},
    {module := `Concise.HermitianCycles},
    {module := `Concise.HyperbolicArcosh},
    {module := `Concise.HyperbolicBallEstimate},
    {module := `Concise.HyperbolicMetric},
    {module := `Concise.HyperbolicPositiveCone},
    {module := `Concise.HyperbolicTopology},
    {module := `Concise.HyperbolicTriangle},
    {module := `Concise.IncidenceCertificateCore},
    {module := `Concise.IncidenceCoordinates},
    {module := `Concise.IncidenceNegSubCoordinates},
    {module := `Concise.IncidenceNegSubCore},
    {module := `Concise.IncidenceReciprocalCoordinates},
    {module := `Concise.IncidenceReciprocalCore},
    {module := `Concise.IncidenceSolution},
    {module := `Concise.KernelFromCore},
    {module := `Concise.KernelModulus},
    {module := `Concise.LogarithmDomain},
    {module := `Concise.LogicTransport},
    {module := `Concise.MemberGeometry},
    {module := `Concise.OptionLeafCore},
    {module := `Concise.PolynomialSemanticsCore},
    {module := `Concise.PowerCertificateCore},
    {module := `Concise.PowerCertificateSemantics},
    {module := `Concise.PowerCertificateSolution},
    {module := `Concise.ProductCertificateCore},
    {module := `Concise.ProductSolution},
    {module := `Concise.ProjectionCoefficientCore},
    {module := `Concise.ProjectionCoefficientSemantics},
    {module := `Concise.ProjectionSolution},
    {module := `Concise.ProjectiveArithmetic},
    {module := `Concise.ProjectiveConstruction},
    {module := `Concise.ProjectiveInterpretation},
    {module := `Concise.ProjectiveReciprocal},
    {module := `Concise.ProjectorCertificateCore},
    {module := `Concise.ProjectorCertificateSemantics},
    {module := `Concise.ProjectorCertificateSolution},
    {module := `Concise.ProjectorCovariance},
    {module := `Concise.QuadranceSpread},
    {module := `Concise.RadialLogReadouts},
    {module := `Concise.RadialMoment},
    {module := `Concise.ReciprocalConstruction},
    {module := `Concise.Selection},
    {module := `Concise.SignedCarrier},
    {module := `Concise.SignedIncidenceSolution},
    {module := `Concise.SignedMetricReadout},
    {module := `Concise.SolutionMembership},
    {module := `Concise.StoredFactorTransport},
    {module := `Concise.TraceProjectorData},
    {module := `Concise.TraceProjectors},
    {module := `Concise.TrianglePhase}
  ] {} 0
  liftIO <| searchPathRef.set ((System.FilePath.mk "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/.lake/build/lib/lean") :: originalPath)
  let new ← liftIO <| importModules #[{module := `Concise}] {} 0
  liftIO <| searchPathRef.set originalPath
  let before := owned old
  let after := owned new
  unless before.size == 4103 && after.size == 4255 do throwError "Wrong old/new owned census {before.size}/{after.size}"
  let mut rows : Array Json := #[]
  let mut passed := true
  let mut rawExact := 0
  let mut normalizedExact := 0
  for n in before do
    unless after.contains n do throwError "Missing original owned declaration {n}"
    let some a := old.find? n | throwError "Missing old declaration"
    let some b := new.find? n | throwError "Missing new declaration"
    let some ai := old.getModuleIdxFor? n | throwError "Missing old owner"
    let some bi := new.getModuleIdxFor? n | throwError "Missing new owner"
    let moduleA := old.header.moduleNames[ai]!
    let moduleB := new.header.moduleNames[bi]!
    let rawEq := a.type == b.type
    let normEq := normalize a.type == normalize b.type
    let universesEq := a.levelParams == b.levelParams
    let kindEq := kind a == kind b
    let ownerEq := moduleA == moduleB
    if rawEq then rawExact := rawExact + 1
    if normEq then normalizedExact := normalizedExact + 1
    if !(normEq && universesEq && kindEq && ownerEq) then passed := false
    rows := rows.push <| Json.mkObj [
      ("name",toJson n.toString),("module",toJson moduleA.toString),
      ("kind",toJson (kind a)),("raw_type_equal",toJson rawEq),
      ("normalized_type_equal",toJson normEq),("universes_equal",toJson universesEq),
      ("kind_equal",toJson kindEq),("owner_equal",toJson ownerEq)]
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/calibration/reviews/all-old-type-comparison.json" (Json.pretty <| Json.mkObj [
    ("status",toJson (if passed then "passed" else "failed")),
    ("old_owned_count",toJson before.size),("new_owned_count",toJson after.size),
    ("raw_exact_type_count",toJson rawExact),("normalized_equal_type_count",toJson normalizedExact),
    ("scope",toJson "Every predecessor module-owned declaration compared between independently imported old and fresh environments. Only types, universe parameters, kinds and owners are compared; no full-body or axiom comparison is claimed by this helper. Normalization ignores binder names and Expr metadata only, without constant renaming or definitional unfolding."),
    ("rows",toJson rows)])
  logInfo m!"All-old-type comparison {before.size}/{after.size}; raw-exact={rawExact}; passed={passed}"
  unless passed do throwError "Unexpected predecessor statement/type contract change"
end AllOldTypes
