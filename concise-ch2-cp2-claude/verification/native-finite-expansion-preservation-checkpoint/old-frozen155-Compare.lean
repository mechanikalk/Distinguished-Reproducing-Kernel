import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean Elab Command
namespace NativeCanonicalPreservation
def stems : Array String := #["NativeAdjointKernelCore","NativeAdjointKernelMeaning","NativeFiniteSumCore","NativeFiniteSumSemantics","NativeFiniteSumCodecs","NativeExpansionCore","NativeExpansionMeaning","NativeFiniteSumInterpretation","NativeFiniteSumMembership","NativeExpansionMembership","NativeSpecificationAssembly"]
def rename : Name → Name
  | .str (.str .anonymous "_private") s =>
      if stems.contains s then .str (.str (.str .anonymous "_private") "Concise") s
      else .str (.str .anonymous "_private") s
  | .str p s => .str (rename p) s
  | .num p i => .num (rename p) i
  | .anonymous => .anonymous
partial def renameExpr : Expr → Expr
  | .const n us => .const (rename n) us
  | .app f a => .app (renameExpr f) (renameExpr a)
  | .lam n t b bi => .lam n (renameExpr t) (renameExpr b) bi
  | .forallE n t b bi => .forallE n (renameExpr t) (renameExpr b) bi
  | .letE n t v b nd => .letE n (renameExpr t) (renameExpr v) (renameExpr b) nd
  | .mdata d b => .mdata d (renameExpr b)
  | .proj n i b => .proj (rename n) i (renameExpr b)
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
  a.map fun r => {r with ctor := rename r.ctor, rhs := renameExpr r.rhs}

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
  | .axiomInfo x,.axiomInfo y => x.isUnsafe == y.isUnsafe
  | .quotInfo x,.quotInfo y => match x.kind,y.kind with
    | .type,.type | .ctor,.ctor | .lift,.lift | .ind,.ind => true
    | _,_ => false
  | _,_ => false

def owned (env : Environment) (modules : Array Name) : Array Name :=
  (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if modules.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt


def owner (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!).getD Name.anonymous
def selected : Array Name := #[`Concise,`Concise.ChartAdmission,`Concise.ConstructiveStoredFormula,`Concise.NativeKernelReturnProblemMeaning,`Concise.NoncompactPairingMember,`Concise.ArbitraryHermitianGeometry,`Concise.GramTriangle,`Concise.ConstructiveTraceEncoder,`Concise.PhasePairingMember,`Concise.CompatibleCertificate,`Concise.ProjectiveReciprocal,`Concise.NativeKernelReturnMembership,`Concise.CarriedInterpretation,`Concise.ProjectiveConstruction,`Concise.ConstructiveArithmeticDecoder,`Concise.ProjectorCertificateCore,`Concise.PowerCertificateSolution,`Concise.NativeQuadranceMeaning,`Concise.NativeCompanionMeaning,`Concise.CarriedArithmetic,`Concise.PairingMember,`Concise.PolynomialSemanticsCore,`Concise.IncidenceReciprocalCore,`Concise.ConstructiveScope,`Concise.RadialMoment,`Concise.FrameCompletionExtension,`Concise.ProjectiveArithmetic,`Concise.KernelFromCore,`Concise.HyperbolicBallEstimate,`Concise.IncidenceNegSubCoordinates,`Concise.HamiltonianNormalization,`Concise.CompactCubicCore,`Concise.FoundationBoundary,`Concise.HyperbolicTopology,`Concise.IncidenceValidity,`Concise.KernelModulus,`Concise.ConstructiveCompleteness,`Concise.NativeUniquePairCore,`Concise.CompactAngularDistance,`Concise.ComplexInterpretation,`Concise.NativeGeometryCodecs,`Concise.NativeGeometryCarried,`Concise.NativeGeometryPacket,`Concise.DiagonalPackets,`Concise.PowerCertificateCore,`Concise.ProjectiveFrameCalibration,`Concise.Selection,`Concise.ConstructiveWitness,`Concise.NativeFrameKernelMembership,`Concise.ClosedProjectorCycles,`Concise.ConstructiveSoundness,`Concise.CompactDistance,`Concise.SolutionMembership,`Concise.ConstructiveNProofDecoder,`Concise.ConstructiveTreeChecker,`Concise.PairingPreservingMaps,`Concise.NativeGeometrySemantics,`Concise.NativeEqualityProblemInterpretation,`Concise.IncidenceValidityBase,`Concise.GeometricNegation,`Concise.NativeGeometryMeaning,`Concise.ExteriorGeometry,`Concise.IncidenceSolution,`Concise.ConstructiveScopeBridge,`Concise.ReciprocalConstruction,`Concise.MemberGeometry,`Concise.NativeUniquePairMembership,`Concise.CompactAngularTopology,`Concise.CrossPole,`Concise.CompatibleLogic,`Concise.FieldIncidenceSolution,`Concise.HyperbolicTriangle,`Concise.ConstructiveAProofDecoder,`Concise.NativeQuadranceMembership,`Concise.ProductCertificateCore,`Concise.ConstructiveCodeChecker,`Concise.ProjectorCertificateSolution,`Concise.CarriedTransport,`Concise.SignedMetricReadout,`Concise.ProjectionSolution,`Concise.LogicTransport,`Concise.ProjectorCertificateSemantics,`Concise.NativeKernelReturnProblemCore,`Concise.ProjectionCoefficientCore,`Concise.StoredFactorTransport,`Concise.TraceProjectorData,`Concise.SignedCarrier,`Concise.TrianglePhase,`Concise.NativeFrameKernelMeaning,`Concise.GeometricNormalization,`Concise.Geometry,`Concise.CubicCertificate,`Concise.IncidenceReciprocalCoordinates,`Concise.ConstructiveTraceDecoder,`Concise.NativeUniquePairInterpretation,`Concise.CubicCheckerCore,`Concise.NativeIdealSemantics,`Concise.CommutatorSpread,`Concise.FrameCompletion,`Concise.HyperbolicArcosh,`Concise.NativeEqualityProblemSemantics,`Concise.NativeEqualitySemantics,`Concise.AffineStabilizerMoment,`Concise.NativeFrameKernelCore,`Concise.OptionLeafCore,`Concise.NativeGeometryMembership,`Concise.GenericTraceProjectors,`Concise.NoncompactPairing,`Concise.IncidenceNegSubCore,`Concise.QuadranceSpread,`Concise.PowerCertificateSemantics,`Concise.ConstructiveScopeCompleteness,`Concise.ConstructiveFormulaRoundtrip,`Concise.BisectorReadouts,`Concise.NativeUniquePairSemantics,`Concise.CarriedCertificate,`Concise.NativeEqualityProblemMembership,`Concise.NativeKernelReturnCore,`Concise.ProductSolution,`Concise.ClosedCycles,`Concise.NativeEqualityCodecs,`Concise.FourFamilySelection,`Concise.NativeQuadranceCore,`Concise.RadialLogReadouts,`Concise.ConstructiveCertifiedSoundness,`Concise.ProjectiveInterpretation,`Concise.NativeGeometryCore,`Concise.PhaseRecovery,`Concise.ConstructiveTraceChecker,`Concise.BisectorDescent,`Concise.PairingRecovery,`Concise.CubicSolution,`Concise.IncidenceCoordinates,`Concise.ProjectionCoefficientSemantics,`Concise.CompactProjectionOptimality,`Concise.NativeKernelReturnMeaning,`Concise.CubicCheckerBridge,`Concise.NativeIdealCore,`Concise.IncidenceCertificateCore,`Concise.HyperbolicPositiveCone,`Concise.ProjectorCovariance,`Concise.TraceProjectors,`Concise.HyperbolicMetric,`Concise.NativeEqualityCore,`Concise.ConstructiveFormulaDecoder,`Concise.ConstructiveScopeLegacy,`Concise.NativeGeometryInterpretation,`Concise.NativeCompanionMembership,`Concise.NativeEqualityProblemCore,`Concise.LogarithmDomain,`Concise.CubicBridge,`Concise.SignedIncidenceSolution,`Concise.NativeCompanionCore,`Concise.HermitianCycles,`Concise.NativeUniquePairCodecs]
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do throwError "Toolchain mismatch"
  let oldPath ← IO.FS.readFile "MAIN_LEAN_PATH"
  let newPath ← IO.FS.readFile "NEW_LEAN_PATH"
  let initial ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((oldPath.trimAscii.toString.splitOn ":").map System.FilePath.mk)
  let old ← liftIO <| importModules #[{module := `Concise}] {} 0
  liftIO <| searchPathRef.set ((newPath.trimAscii.toString.splitOn ":").map System.FilePath.mk)
  let new ← liftIO <| importModules #[{module := `Concise}] {} 0
  liftIO <| searchPathRef.set initial
  let before := owned old selected
  unless before.size == 5926 do throwError "Wrong source ownership census {before.size}"
  let mut rows : Array Json := #[]
  let mut passed := true
  for n in before do
    let nn := rename n
    let some a := old.find? n | throwError "Missing old {n}"
    let some b := new.find? nn | throwError "Missing new {nn}"
    let rawType := a.type == b.type
    let rawBody := a.value? (allowOpaque := true) == b.value? (allowOpaque := true)
    let teq := rawType || renameExpr a.type == b.type
    let veq := rawBody || (a.value? (allowOpaque := true)).map renameExpr == b.value? (allowOpaque := true)
    let ueq := a.levelParams == b.levelParams
    let keq := kind a == kind b
    let meq := metadataEq a b
    let oldOwner := owner old n
    let expectedOwner := oldOwner
    let ownerEq := owner new nn == expectedOwner
    let ok := teq && veq && ueq && keq && meq && ownerEq && rawType && rawBody
    if !ok then passed := false
    rows := rows.push <| Json.mkObj [("old_name",toJson n.toString),("name",toJson nn.toString),
      ("old_owner",toJson oldOwner.toString),("canonical_owner",toJson (owner new nn).toString),
      ("owner_matches_branch",toJson ownerEq),("kind",toJson (kind a)),("kind_equal",toJson keq),
      ("raw_type_equal",toJson rawType),("raw_body_equal",toJson rawBody),
      ("private_rename_type_equal",toJson teq),("private_rename_body_equal",toJson veq),
      ("universes_equal",toJson ueq),("metadata_and_recursor_rules_equal",toJson meq),("passed",toJson ok)]
  IO.FS.writeFile "old-frozen155-comparison.json" (Json.pretty <| Json.mkObj [
    ("status",toJson (if passed then "passed" else "failed")),("variant_rows",toJson rows.size),
    ("comparison",toJson "Exact raw expression equality, or only structural private module prefix relocation. Binder names, Expr metadata, universe parameters, safety, mutual blocks and recursor rules retained. Frozen private canonical155 requires raw equality and exact ownership."),
    ("rows",toJson rows)])
  unless passed do throwError "Expression preservation failed"
end NativeCanonicalPreservation
