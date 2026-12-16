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

def preservationSyntax : CommandElabM Unit := do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected toolchain"
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/next-lower-validity-review"
  let path ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((System.FilePath.mk "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/concise-candidate") :: path)
  let old ← liftIO <| importModules #[{module := `Concise}] {} 0
  liftIO <| searchPathRef.set path
  let new ← liftIO <| importModules #[{module := `Concise}] {} 0
  unless !(old.header.moduleNames.contains `Concise.IncidenceValidityBase) &&
      new.header.moduleNames.contains `Concise.IncidenceValidityBase do
    throwError "Old/new environment separation failed"
  let before := owned old modules
  let after := owned new modules
  let mapped := (before.map rename).qsort Name.lt
  let missing := mapped.filter (!after.contains ·)
  let added := after.filter (!mapped.contains ·)
  let removedRawNames := before.filter (!after.contains ·)
  let addedRawNames := after.filter (!before.contains ·)
  liftIO <| IO.FS.writeFile (directory / "inventory.json") (Json.pretty <| Json.mkObj [
    ("old_owned_count",toJson before.size),("new_owned_count",toJson after.size),
    ("old_names",toJson (before.map Name.toString)),("new_names",toJson (after.map Name.toString)),
    ("missing_after_private_rename",toJson (missing.map Name.toString)),
    ("added_after_private_rename",toJson (added.map Name.toString)),
    ("raw_removed_names",toJson (removedRawNames.map Name.toString)),
    ("raw_added_names",toJson (addedRawNames.map Name.toString))])
  unless mapped == after && removedRawNames == #[oldPrivate] && addedRawNames == #[newPrivate] do
    throwError "Unexpected declaration census change"
  for n in changed ++ transfers do
    unless before.contains n && after.contains (rename n) do throwError "Missing contracted declaration {n}"
  let mut rows : Array Json := #[]
  let mut passed := true
  let mut rawTypes : Nat := 0
  let mut rawBodies : Nat := 0
  let mut normalizedBodiesBeforeRename : Nat := 0
  let mut normalizedBodiesAfterRename : Nat := 0
  let mut ownershipTransfers : Nat := 0
  let mut helperOnlyChanges : Nat := 0
  let mut privateReelaborations : Nat := 0
  let privateRemoved : Array String := #["Complex.instNormedAddCommGroup","Complex.instNormedField","ENormedAddCommMonoid.toESeminormedAddCommMonoid","ESeminormedAddCommMonoid.toAddCommMonoid","NormedAddCommGroup.toENormedAddCommMonoid","NormedCommRing.toSeminormedCommRing","NormedField.toNormedCommRing","PseudoMetricSpace.toUniformSpace","SeminormedCommRing.toSeminormedRing","SeminormedRing.toPseudoMetricSpace","UniformSpace.toTopologicalSpace"]
  for n in before do
    if rows.size % 50 == 0 then
      liftIO <| IO.FS.writeFile (directory / "comparison-progress.json") (Json.pretty <| Json.mkObj [
        ("completed_rows",toJson rows.size),("next_old_name",toJson n.toString),
        ("status",toJson "running; no final preservation claim")])
    let target := rename n
    let some a := old.find? n | throwError "Missing old declaration"
    let some b := new.find? target | throwError "Missing mapped new declaration"
    unless kind a != "axiom" && kind a != "quotient" do
      throwError "Unexpected owned primitive kind requiring additional metadata policy {n}"
    let oldBody := a.value? (allowOpaque := true)
    let newBody := b.value? (allowOpaque := true)
    let teq := a.type == b.type
    let tneq := if teq then true else normalize true a.type == normalize true b.type
    let rawBodyEq := oldBody == newBody
    let intentional := changed.contains n
    let helperOnly := n == `Concise.IncidenceValidity.valid_of_nonzero
    let privateReelaboration := n == oldPrivate
    let mayNormalize := intentional || helperOnly
    -- Exact equality implies equality under either deterministic normalization.
    -- Only the six replacements and named helper-reference change may need normalization.
    let beforeBodyEq := if rawBodyEq then true else if mayNormalize then
      oldBody.map (normalize false) == newBody.map (normalize false) else false
    let afterBodyEq := if rawBodyEq then true else if mayNormalize then
      oldBody.map (normalize true) == newBody.map (normalize true) else false
    let unexpectedRawDifference := !rawBodyEq && !mayNormalize && !privateReelaboration
    let ueq := a.levelParams == b.levelParams
    let keq := kind a == kind b
    let meq := metadataEq a b
    let rawTypeRefsEq := if teq then true else refs a.type == refs b.type
    let mappedTypeRefsEq := if teq then true else normalizedRefs a.type == normalizedRefs b.type
    let rawBodyRefsEq := if rawBodyEq then true else oldBody.map refs == newBody.map refs
    let mappedBodyRefsEq := if rawBodyEq then true else oldBody.map normalizedRefs == newBody.map normalizedRefs
    let transfer := transfers.contains n
    let oldOwner := owner old n
    let newOwner := owner new target
    let ownerOk := if transfer then
      oldOwner == "Concise.IncidenceValidity" && newOwner == "Concise.IncidenceValidityBase"
      else oldOwner == newOwner
    let privateRemovedObserved := if privateReelaboration then
      ((oldBody.map refs).getD #[]).filter (!((newBody.map refs).getD #[]).contains ·) else #[]
    let privateAddedObserved := if privateReelaboration then
      ((newBody.map refs).getD #[]).filter (!((oldBody.map refs).getD #[]).contains ·) else #[]
    let bodyOk := if intentional then !beforeBodyEq && !afterBodyEq && !mappedBodyRefsEq
      else if privateReelaboration then
        !rawBodyEq && !rawBodyRefsEq && !mappedBodyRefsEq &&
          privateRemovedObserved == privateRemoved && privateAddedObserved.isEmpty
      else if helperOnly then !rawBodyEq && !beforeBodyEq && afterBodyEq && !rawBodyRefsEq && mappedBodyRefsEq
      else beforeBodyEq && afterBodyEq && mappedBodyRefsEq
    let rowPassed := teq && tneq && ueq && keq && meq && rawTypeRefsEq && mappedTypeRefsEq && ownerOk && bodyOk
    passed := passed && rowPassed
    if teq then rawTypes := rawTypes + 1
    if rawBodyEq then rawBodies := rawBodies + 1
    if beforeBodyEq then normalizedBodiesBeforeRename := normalizedBodiesBeforeRename + 1
    if afterBodyEq then normalizedBodiesAfterRename := normalizedBodiesAfterRename + 1
    if transfer then ownershipTransfers := ownershipTransfers + 1
    if helperOnly && bodyOk then helperOnlyChanges := helperOnlyChanges + 1
    if privateReelaboration && bodyOk then privateReelaborations := privateReelaborations + 1
    let mut fields := [
      ("old_name",toJson n.toString),("new_name",toJson target.toString),
      ("old_owner",toJson oldOwner),("new_owner",toJson newOwner),("kind",toJson (kind a)),
      ("raw_type_equal",toJson teq),("normalized_type_equal_after_private_rename",toJson tneq),
      ("raw_body_equal",toJson rawBodyEq),
      ("normalized_body_equal_before_private_rename",if unexpectedRawDifference || privateReelaboration then Json.null else toJson beforeBodyEq),
      ("normalized_body_equal_after_private_rename",if unexpectedRawDifference || privateReelaboration then Json.null else toJson afterBodyEq),
      ("normalization_inferred_from_raw_equality",toJson rawBodyEq),
      ("body_normalization_evaluated",toJson (!rawBodyEq && mayNormalize)),
      ("unexpected_raw_body_difference_not_normalized",toJson unexpectedRawDifference),
      ("private_helper_reelaboration",toJson privateReelaboration),
      ("private_removed_body_references",toJson privateRemovedObserved),
      ("private_added_body_references",toJson privateAddedObserved),
      ("universes_equal",toJson ueq),("kind_equal",toJson keq),
      ("metadata_equal_after_private_rename",toJson meq),
      ("raw_type_references_equal",toJson rawTypeRefsEq),
      ("type_references_equal_after_private_rename",toJson mappedTypeRefsEq),
      ("raw_body_references_equal",toJson rawBodyRefsEq),
      ("body_references_equal_after_private_rename",toJson mappedBodyRefsEq),
      ("intentional_proof_replacement",toJson intentional),
      ("intentional_owner_transfer",toJson transfer),
      ("generic_private_helper_reference_only",toJson helperOnly),("passed",toJson rowPassed)]
    if intentional || transfer || !rowPassed then
      fields := fields ++ [
        ("old_type_references",toJson (refs a.type)),("new_type_references",toJson (refs b.type)),
        ("old_body_references",toJson ((oldBody.map refs).getD #[])),
        ("new_body_references",toJson ((newBody.map refs).getD #[]))]
    rows := rows.push (Json.mkObj fields)
  unless ownershipTransfers == 11 && helperOnlyChanges == 1 && privateReelaborations == 1 do
    passed := false
  liftIO <| IO.FS.writeFile (directory / "preservation.json") (Json.pretty <| Json.mkObj [
    ("status",toJson (if passed then "passed" else "failed")),
    ("old_owned_count",toJson before.size),("new_owned_count",toJson after.size),
    ("raw_type_equal_count",toJson rawTypes),("raw_body_equal_count",toJson rawBodies),
    ("normalized_body_equal_before_private_rename_count",toJson normalizedBodiesBeforeRename),
    ("normalized_body_equal_after_private_rename_count",toJson normalizedBodiesAfterRename),
    ("owner_transfer_count",toJson ownershipTransfers),("generic_helper_reference_only_count",toJson helperOnlyChanges),
    ("private_helper_reelaboration_count",toJson privateReelaborations),
    ("allowed_proof_replacements",toJson (changed.map Name.toString)),
    ("scope",toJson "All declarations owned by the58 affected module names in two private imported environments. Raw types and universes compared in memory. Exact raw body equality short-circuits deterministic normalization/reference equality. Only six intended proof replacements and the named generic helper-reference change may be normalized (binder names/metadata plus one private-helper relocation); unexpected other raw body differences fail without a normalized-equality claim. Six public proof bodies intentionally differ. One copied private helper also re-elaborates with exactly11 removed norm/topology references and no additions; its body is explicitly nonidentical, and normalized-equality fields are null. No global dependency-absence claim."),
    ("rows",Json.arr rows)])
  unless passed do throwError "Compiled expression preservation failed; see preservation.json"
  let mut axRows : Array Json := #[]
  for n in changed.push oldPrivate do
    let oldAxioms := (← withEnv old (collectAxioms n)).qsort Name.lt
    let newAxioms := (← withEnv new (collectAxioms (rename n))).qsort Name.lt
    unless oldAxioms == newAxioms do throwError "Changed axiom set at replaced proof {n}"
    for ax in newAxioms do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {n}: {ax}"
    axRows := axRows.push <| Json.mkObj [("name",toJson n.toString),("new_name",toJson (rename n).toString),
      ("private_helper_reelaboration",toJson (n == oldPrivate)),
      ("old_builtin_axioms",toJson (oldAxioms.map Name.toString)),
      ("new_builtin_axioms",toJson (newAxioms.map Name.toString)),("equal",toJson true)]
  liftIO <| IO.FS.writeFile (directory / "focused-axiom-comparison.json") (Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("root_count",toJson (changed.size + 1)),("rows",Json.arr axRows),
    ("scope",toJson "Built-in Lean.collectAxioms in each imported environment for precisely the six intentionally replaced public proof roots and the one explicitly reviewed private helper re-elaboration; not an all-owned axiom sweep.")])
  logInfo m!"Preserved {before.size} declarations: {rawTypes} raw types, {ownershipTransfers} ownership transfers, six proof replacements and one generic helper-reference relocation; one explicitly nonidentical private helper re-elaboration; seven built-in axiom sets unchanged"
end LowerPreservation
