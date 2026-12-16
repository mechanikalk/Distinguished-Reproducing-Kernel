"""Recheck these theorems and the prior replay without writing any Lean objects."""
from pathlib import Path
import sys,hashlib,subprocess,re,json
root=Path(__file__).resolve().parent
prev=root.parent/'work-intrinsic-script-limits'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
if sha(prev/'checkpoint.json')!='9b67397c2ff62939ef64102ae8564c3427a657a417e0014e969cebd8e7f501fa':
    raise RuntimeError('predecessor')
if sha(prev/'TurnAdjoint.olean')!='c69e99434ac0eb7bf6afc2d90494ff1ca1f4b1abc0493ec0d521d6c70a4692ac':
    raise RuntimeError('compiled import')
for p,d in json.loads((prev/'checkpoint.json').read_text())['local_files'].items():
    if sha(prev/p)!=d:raise RuntimeError(p)
model=prev.parent/'work-intrinsic-phase-growth'/'GrowthModel.olean'
if sha(model)!='a6066d55e461e571a511da5bc1b6de5fb29aeee59419f8629af700d1992cecc8':
    raise RuntimeError('signed countermodel import')
extra='FibreReversal FibreMatch FibreRadius FibreThermal FibreEscape FibreScaleSelection FibreModels AngularReadMoments AngularReadQuartic AngularReadTest AngularReadAll AngularReadLogic AngularReadAdjoint AngularReadPair AngularReadCases AngularPairMoment AngularPairBit AngularSpread AngularMetric AngularRowReturn AngularRetain AngularProbes AngularProbesForward AngularSupport AngularUnit AngularDefect AngularOne AngularMark AngularSelection AngularOrder GaugeMass GaugeLift GaugeLoss LiftCubic SliceBase SliceNodes SliceFour SliceSix PencilAngular PencilMoments PencilLift PencilLive PencilPath PencilRule PencilCancel PencilSelection PencilSpread PencilLoss PencilPair PencilSupport PencilSigned PencilCycle PencilEdge PencilTable RayBuild RayIncidence RayScalar RayPerp RayQuadrance RayCriteria RaySplit RayUnit RayMirror RayCells RayRadius RayNegative RayTransport RayCubic RayRetain RaySigned RayClassify RayInside RayTranspose RayAxes RayProbe RayModels BalanceGram BalanceResponse BalancePower BalanceCone BalanceArch BalanceColumns BalanceNesting BalanceError BalanceMeeting BalanceChart BalanceProbe BalanceSelection BalanceSkew BalanceTurn BalanceRate BalanceDifference BalanceApprox BalanceAttain BalanceDesign BalanceEuclid BalanceGround BalanceModels StreamBase StreamDescent StreamSum StreamProduct StreamInverse StreamSlope StreamSquare StreamSigns StreamSplit StreamCancel StreamDichotomy StreamStrict StreamUnit StreamPair StreamTransport StreamPlane StreamPole StreamCap StreamReturn StreamThermal StreamSelection StreamModels GlueNative GlueHistory GlueAverage GlueCubic GlueMoment GlueLocal GlueSigned GluePropagation GlueTriangle GlueCandidate GlueSymmetry GlueStep GlueOrbit GlueResolution GlueReuse GlueFixed GlueStanding GlueUniqueness GlueReturn GlueBranches GlueModels FramePair FrameBlock FrameLine FramePlane FrameSpan FramePencil FrameUnit FrameChart FrameMarks FrameBridgeCalculate FrameBridgeForm FrameBridgeOperations FrameBridgeMetrics FrameGraphs FrameCoordinates FrameReturn FrameNativeNorm FrameNativePole FrameNativeScale FrameNativeReturn FrameNativeTriangle FrameNativeTest FrameNativeFixed FrameContact FrameImages FrameRerun FrameEvent FrameArithmetic FrameUnique FrameBoost FrameSquare FramePull FrameDiagonal FrameSelection FrameExamples FrameSummary RowsSpanGraph RowsSpanAxes RowsCut RowsSolve RowsRead RowsField RowsGraphAxis RowsAssemble RowsDivide RowsGraphGrid RowsGraphTables RowsGraphGram RowsInternal RowsArithmetic RowsProgram RowsPolarity RowsOrder RowsDuality RowsRebuild RowsFold RowsOther RowsTurnArea RowsTurnCentre RowsTurnSign RowsTurnOperator RowsTurnLine RowsTurnLive RowsTurnRoots RowsTurnBasis RowsTurnSelection RowsPole RowsJoint RowsPhase RowsOperators RowsModel RowsExamples RowsEntry PolarHeat PolarHeatGraph PolarTransport PolarHalf PolarMirror PolarExchange PolarLiftRule PolarHomRead PolarHomSwap PolarHomSelection PolarHomControl PolarHeatLift PolarThermal PolarThermalPair PolarThermalMake PolarThermalRatio PolarThermalTriangle PolarSpectralProject PolarSpectralSplit PolarSpectralAction PolarSpectralPolarity PolarSpectralSymmetry PolarSpectralResolution PolarSpectralDirections PolarSpectralTwo PolarCodeBase PolarCodeCut PolarCodeOps PolarCodeLaws PolarCodeChart PolarThermalIff PolarThermalMean PolarExamples PolarCodePair PolarCodeSigns PolarCodeDual PolarCodeRead PolarCodeForced PolarEntry OrderedBase OrderedCongr OrderedLinear OrderedWords OrderedMark OrderedProbe OrderedPhase OrderedPhaseRatio OrderedProducts OrderedPowers OrderedComplex OrderedCentre OrderedSteps OrderedSites OrderedGrowth OrderedChord OrderedReverse OrderedCycleBuild OrderedCycle OrderedSplitRead OrderedSplitParts OrderedSplitOps OrderedSplitLaws OrderedSplitRoots OrderedHeatRatio OrderedHeatPoint OrderedHeat OrderedHeatSigns OrderedSelection OrderedModels OrderedGeometryPoint OrderedGeometryMetrics OrderedGeometryPole OrderedGeometryPhase OrderedGeometryImage OrderedGeometryDouble OrderedGeometryReturn OrderedEntry PositiveBase PositiveStep PositiveHeat PositiveFresh PositiveBalance PositiveSampleMove PositiveSampleDifference PositiveSample PositivePoint PositiveFour PositiveOpposite PositiveBound PositiveSkew PositiveNodes PositiveLarge PositiveBlock PositiveDilute PositiveConstruct PositiveJoint PositiveExit PositiveWeights PositiveExpansion PositiveModelCells PositiveReal PositiveModel PositiveAreaMoments PositiveAreaDet PositiveArea PositiveExamples PositiveCarry PositiveCoverage PositiveRegionSample PositiveRegionFlag PositiveRegion PositiveForms PositiveEntry ScriptSignNear ScriptSignInterval ScriptSignStream ScriptSignGraph ScriptSignAlgebra ScriptSignArrive ScriptSignCoverFlag ScriptSignCover ScriptSignConverse ScriptSignPolar ScriptSignPair ScriptSignLink ScriptSignDouble ScriptSignSites ScriptSignFilter ScriptSignGrowth ScriptSignQuadraticShift ScriptSignQuadraticMonic ScriptSignQuadratic ScriptSignReturn ScriptSignImages ScriptSignHistory ScriptSignModels ScriptSignLaw ScriptSignEntry JointBasics JointAxes JointClash JointBlocks JointRelation JointCancel JointPhase JointTrace JointPair JointLinear JointClosureHeat JointClosureFresh JointHullRadius JointHullPolar JointHullFixed JointDegreeLadder JointDegreeOpposite JointDegreeShell JointDegreeSelect JointDegreeShare JointDegreeThermal JointDegreePowers JointDegreeTransfer JointDegreeModels JointZeroShell JointCeiling JointCap JointFirstDecay JointThreshold JointSelection JointClosure JointClosureGap JointEntry'.split()
def source(k):
    return (root/k).read_text()
mods=source("growth-modules.txt").splitlines()+extra
if len(mods)!=404 or len(set(mods))!=404:
    raise RuntimeError("module inventory")
headers=[]
state="Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre"
names=set()
parts=['import TurnAdjoint\nimport GrowthModel\nimport Lean\n']
for m in mods:
    src=source(m+'.lean')
    th=re.findall(r'^theorem (\w+)',src,re.M)
    owned=re.findall(r'^(?:theorem|def) (\w+)',src,re.M)
    if owned!=re.findall(r'^#print axioms (\w+)',src,re.M) or names.intersection(th):
        raise RuntimeError('audit list mismatch for '+m)
    if re.search(r'\b(sorry|admit|axiom|unsafe|partial)\b',src):
        raise RuntimeError('unsupported source declaration in '+m)
    names.update(th)
    if '--inventory' in sys.argv:
        print(m)
        for t in th:
            start=re.search(r'^theorem '+re.escape(t)+r'\s',src,re.M).start()
            lines=[]
            for line in src[start:].splitlines():
                if line.startswith('theorem ') and lines:
                    raise RuntimeError("unterminated statement "+t)
                if ' :=' in line and not line.lstrip().startswith('let '):
                    lines.append(line.rsplit(' :=',1)[0])
                    break
                lines.append(line)
            print('\n'.join(lines)+'\n')
    if m in extra:
        ns=re.search(r'^namespace (\S+)',src,re.M)[1]
        members=', '.join('`'+ns+'.'+t for t in owned)
        headers.append('      if ['+members+'].any (fun u => u.isPrefixOf n) then some `'+m+' else')
    parts.append(re.sub(r'^(?:import [^\n]*\n)+','',src))
audit=source('GrowthReplay.txt')
# A single branch per file used to nest the source lookup more than 400
# levels deep. Keep the same ordered prefix tests in small groups.
groups=[]
calls=[]
for start in range(0,len(headers),24):
    name='jointOwners'+str(start//24)
    groups.append('private def '+name+' (n : Name) : Option Name :=\n'+
                  '\n'.join(headers[start:start+24])+'\n      none\n')
    calls.append('      if let some m := '+name+' n then some m else')
audit=audit.replace('private def source?', '\n'.join(groups)+'\nprivate def source?',1)
audit=audit.replace('    | _ =>\n      if [','    | _ =>\n'+'\n'.join(calls)+'\n      if [',1)
audit=re.sub(r'let mods : Array Name := #\[.*\]','let mods : Array Name := #['+', '.join('`'+m for m in mods)+']',audit)
old=state.rsplit('.',1)[0]+'.OrbitGrowth'
for x,y in [('cycle_global','recovered_cycle'),('split_iff','selected_scale')]:
    a='\n  `'+old+'.'+x
    if audit.count(a)!=1: raise RuntimeError(x)
    audit=audit.replace(a,'\n  `'+state+'.'+y)
audit=audit.replace('One closed path to full invariance and growth uses','Recovery from persistent visibility uses').replace('the two-step criterion uses','the scale theorem uses')
audit=audit.replace('  for m in env.header.moduleNames do', '  for m in env.header.moduleNames do\n    if mods.contains m then throwError "Name collision {m}"')
audit=audit.replace('  let previous :=', '  unless proofs.size == 1426 do throwError "Wrong theorem count {proofs.size}"\n  let previous :=')
marker='  unless report.compress.length > 0 do throwError "Bad inventory"'
if audit.count(marker)!=1: raise RuntimeError("missing inventory")
audit=audit.replace(marker,'  IO.println ("JOINT_REPORT " ++ report.compress)')
anchor='  let (mixed, _) ← collectChecked env [mixedRoot] blocked true'
if audit.count(anchor)!=1:raise RuntimeError('ray gate')
audit=audit.replace(anchor,anchor+"""
  let directRays := proofs.toList.filter fun n =>
    Name.isPrefixOf `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle n
  unless directRays.length == 59 do throwError "Native ray inventory mismatch"
  let (rayCore, _) ← collectChecked env directRays blocked true
  IO.println s!"Checked {directRays.length} native ray theorems with {rayCore.size} field-free declarations"
""")
audit=audit.replace('("native_core", named core.keys)', '("native_core", named core.keys),("ray_core", named rayCore.keys)')
verify='  let proofNames := input.toList.filterMap fun (n,c) =>'
if audit.count(verify)!=1:raise RuntimeError("balance closure")
audit=audit.replace(verify,"""  let approach := `Concise.FieldModel.SectionBalance.approach_return
  let (approx, _) ← collectChecked env [approach] blocked false
  for n in approx.keys do
    if [`Concise.FieldModel.SectionBalance.one_meeting,
        `Concise.FieldModel.SectionBalance.balance_complex,
        `Concise.FieldModel.SectionBalance.meeting_root,
        `Concise.FieldModel.SectionBalance.projection_selection,
        `Concise.FieldModel.SectionBalance.table_balance_iff,
        `Concise.FieldModel.SectionBalance.unit_reply,
        `Concise.FieldModel.SectionArch.ground_obstruction,
        `Concise.FieldModel.SectionPower.euclid_normal,
        `Concise.FieldModel.PhaseGrowth.bounded_six].contains n then
      throwError "Exact or example dependency in approximation {n}"
  IO.println s!"Checked finite approximation separately in {approx.size} declarations"
"""+verify)
audit=audit.replace('("ray_core", named rayCore.keys)', '("ray_core", named rayCore.keys),("approximation", named approx.keys)')
audit=audit.replace(verify,"""  let mainTurn := `Concise.FieldModel.SectionLimit.common_turn
  let (turnDeps, _) ← collectChecked env [mainTurn] blocked false
  let mainTest := `Concise.FieldModel.SectionLimit.thermal_selection
  let (testDeps, _) ← collectChecked env [mainTest] blocked false
  for n in turnDeps.keys ++ testDeps.keys do
    if [`Concise.FieldModel.SectionBalance.one_meeting,
        `Concise.FieldModel.SectionBalance.balance_complex,
        `Concise.FieldModel.SectionBalance.meeting_root,
        `Concise.FieldModel.SectionBalance.projection_selection,
        `Concise.FieldModel.SectionBalance.table_balance_iff,
        `Concise.FieldModel.SectionBalance.unit_reply,
        `Concise.FieldModel.SectionBalance.all_columns,
        `Concise.FieldModel.SectionBalance.phase_without_meeting,
        `Concise.FieldModel.SectionBalance.approximation_without_phase,
        `Concise.FieldModel.SectionArch.ground_obstruction,
        `Concise.FieldModel.SectionPower.euclid_normal,
        `Concise.FieldModel.PhaseGrowth.bounded_six,
        `Concise.FieldModel.SectionLimit.descent_selection,
        `Concise.FieldModel.SectionLimit.thermal_reply_iff].contains n then
      throwError "Unexpected selection or example dependency {n}"
  IO.println s!"Checked common turn in {turnDeps.size} declarations and thermal selection in {testDeps.size} declarations"
"""+verify)
audit=audit.replace('("approximation", named approx.keys)', '("approximation", named approx.keys),("turn", named turnDeps.keys),("test", named testDeps.keys)')
audit=audit.replace(verify,"""  let historyRoots := proofs.toList.filter fun n =>
    Name.isPrefixOf `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SharedMiddle n
  unless historyRoots.length == 14 do throwError "Shared middle theorem count"
  let (historyCore, _) ← collectChecked env historyRoots blocked true
  let (rigid, _) ← collectChecked env [`Concise.FieldModel.SectionGlue.invariant_unique,
    `Concise.FieldModel.SectionGlue.full_transport,
    `Concise.FieldModel.SectionGlue.stage_two_iff,
    `Concise.FieldModel.SectionGlue.recurrent_fixed] blocked false
  for n in rigid.keys do
    if [`Concise.FieldModel.PhaseGrowth.Reproducing,
        `Concise.FieldModel.SectionLimit.JointTail,
        `Concise.FieldModel.SectionLimit.thermal_selection,
        `Concise.FieldModel.SectionBalance.unit_reply,
        `Concise.FieldModel.SectionBalance.all_columns,
        `Concise.FieldModel.SectionGlue.recurrent_iff_reply,
        `Concise.FieldModel.SectionGlue.ordered_recurrence,
        `Concise.FieldModel.SectionGlue.individual_without_reuse,
        `Concise.FieldModel.SectionGlue.recurrence_without_descent,
        `Concise.FieldModel.PhaseGrowth.bounded_six].any (fun p => p.isPrefixOf n) then
      throwError "Unexpected analytic or example dependency in rigidity {n}"
  IO.println s!"Rechecked {historyRoots.length} shared middle results in {historyCore.size} field-free declarations and fixed relation results in {rigid.size} declarations"
"""+verify)
audit=audit.replace('("test", named testDeps.keys)', '("test", named testDeps.keys),("history_core", named historyCore.keys),("rigidity_core", named rigid.keys)')
audit=audit.replace(verify,"""  let frameProofs := proofs.toList.filter fun n =>
    [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameBridge,
     `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame,
     `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EventFrame,
     `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameJoint].any (fun p => p.isPrefixOf n)
  unless frameProofs.length == 62 do throwError "Native frame theorem count"
  let (frameCore, _) ← collectChecked env frameProofs blocked true
  let (marks, _) ← collectChecked env [`Concise.FieldModel.EventFrame.marked_chart,
    `Concise.FieldModel.EventFrame.align_laws,
    `Concise.FieldModel.EventFrame.intrinsic_length_one] blocked false
  let (generator, _) ← collectChecked env [`Concise.FieldModel.EventFrame.generated_basis] blocked false
  for n in marks.keys do
    if [`Concise.FieldModel.EventFrame.Generated,
        `Concise.FieldModel.EventFrame.generated_basis,
        `Concise.FieldModel.EventFrame.shared_event,
        `Concise.FieldModel.EventFrame.return_balance].contains n then
      throwError "Motion dependency in marked coordinates {n}"
  for n in generator.keys do
    if [`Concise.FieldModel.EventFrame.marked_chart,
        `Concise.FieldModel.EventFrame.mark_expansion,
        `Concise.FieldModel.EventFrame.axis_bridge].contains n then
      throwError "Marked coordinate dependency in pair recovery {n}"
  for n in marks.keys ++ generator.keys do
    if [`Concise.FieldModel.PhaseGrowth.Reproducing,
        `Concise.FieldModel.SectionGlue.Reuse,
        `Concise.FieldModel.SectionGlue.Recurrent,
        `Concise.FieldModel.EventFrame.frame_centre,
        `Concise.FieldModel.EventFrame.constructed_event,
        `Concise.FieldModel.EventFrame.twist_event].any (fun p => p.isPrefixOf n) then
      throwError "Unexpected return or sample input {n}"
  IO.println s!"Checked {frameProofs.length} native frame proofs in {frameCore.size} field-free declarations, marked coordinates in {marks.size} and the independent pair argument in {generator.size}"
"""+verify)
audit=audit.replace('("rigidity_core", named rigid.keys)', '("rigidity_core", named rigid.keys),("frame_core", named frameCore.keys),("marked_core", named marks.keys),("generator_core", named generator.keys)')
audit=audit.replace(verify,"""  let rowProofs := proofs.toList.filter fun n =>
    [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows,
     `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsSpan,
     `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn].any (fun p => p.isPrefixOf n)
  unless rowProofs.length == 92 do throwError "Native row theorem count"
  let (rowCore, _) ← collectChecked env rowProofs blocked true
  let (axisBuild, _) ← collectChecked env [`Concise.FieldModel.RowField.rows_internal] blocked false
  let (rowTest, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows.rows_datum] blocked true
  let (dualOperators, _) ← collectChecked env [`Concise.FieldModel.RowField.rows_dual_operators] blocked false
  for n in axisBuild.keys ++ dualOperators.keys do
    if [`Concise.FieldModel.EventFrame.twist_event,
        `Concise.FieldModel.EventFrame.constructed_event,
        `Concise.FieldModel.RowField.rows_model_cut,
        `Concise.FieldModel.RowField.rows_split,
        `Concise.FieldModel.EventFrame.model_span,
        `Concise.FieldModel.ReflectionExamples.model_frame].any (fun p => p.isPrefixOf n) then
      throwError "Unexpected model in intrinsic axis construction {n}"
  IO.println s!"Checked {rowProofs.length} native row proofs in {rowCore.size} field-free declarations, the joint criterion in {rowTest.size}, the axis construction in {axisBuild.size} and the ordered operators in {dualOperators.size}"
"""+verify)
audit=audit.replace('("generator_core", named generator.keys)', '("generator_core", named generator.keys),("row_core", named rowCore.keys),("internal_core", named axisBuild.keys),("row_test_core", named rowTest.keys),("operators_core", named dualOperators.keys)')
audit=audit.replace(verify,"""  let polarProofs := proofs.toList.filter fun n =>
    [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode,`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal,`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral].any (fun p => p.isPrefixOf n)
  unless polarProofs.length == 88 do throwError "Native polar theorem count"
  let (polarCore, _) ← collectChecked env polarProofs blocked true
  let (thermalPair, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal.polar_thermal_iff] blocked true
  let (codeLaws, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode.polar_code_laws, `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode.polar_code_table] blocked true
  let (polarDual, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode.polar_code_dual, `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode.polar_code_forced] blocked true
  let (liftRule, _) ← collectChecked env [`Concise.FieldModel.PolarLift.polar_lift_iff] blocked false
  IO.println s!"Checked {polarProofs.length} native polar proofs in {polarCore.size} field-free declarations, the thermal pair in {thermalPair.size}, scalar laws and table in {codeLaws.size}, both adjoints and their uniqueness in {polarDual.size}, the lift rule in {liftRule.size}"
"""+verify)
audit=audit.replace('("operators_core", named dualOperators.keys)', '("operators_core", named dualOperators.keys),("polar_core", named polarCore.keys),("pair_core", named thermalPair.keys),("code_core", named codeLaws.keys),("polar_dual_core", named polarDual.keys),("lift_core", named liftRule.keys)')
audit=audit.replace(verify,"""  let orderedProofs := proofs.toList.filter fun n =>
    (Name.isPrefixOf `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered n) && n != `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered.ordered_exists
  unless orderedProofs.length == 111 do throwError "Native ordered theorem count"
  let (orderedCore, _) ← collectChecked env orderedProofs blocked true
  let (unmarkedCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered.ordered_cycle_iff] blocked true
  let (reproductionCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered.ordered_reproduction] blocked true
  let (complexCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered.ordered_complex_iff, `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered.ordered_split_laws, `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered.ordered_split_fixed] blocked true
  let (thermalCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered.ordered_thermal_iff] blocked true
  let (witnessCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered.ordered_exists] blocked false
  IO.println s!"Checked {orderedProofs.length} native ordered proofs in {orderedCore.size} field-free declarations, the unmarked cycle in {unmarkedCore.size}, reproduction in {reproductionCore.size}, complex coordinates in {complexCore.size}, thermal selection in {thermalCore.size}, the closed witness in {witnessCore.size}"
"""+verify)
audit=audit.replace('("lift_core", named liftRule.keys)', '("lift_core", named liftRule.keys),("ordered_core", named orderedCore.keys),("cycle_core", named unmarkedCore.keys),("reproduction_core", named reproductionCore.keys),("complex_core", named complexCore.keys),("heat_core", named thermalCore.keys),("witness_core", named witnessCore.keys)')
audit=audit.replace(verify,"""  let positiveProofs := proofs.toList.filter fun n =>
    Name.isPrefixOf `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive n
  unless positiveProofs.length == 81 do throwError "Native positive theorem count"
  let (positiveCore, _) ← collectChecked env positiveProofs blocked true
  let (fourCellCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive.positive_four_iff] blocked true
  let (ladderCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive.positive_heat_iff] blocked true
  let (expandCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive.positive_expand_iff] blocked true
  let (solutionCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive.positive_solution] blocked true
  let (formsCore, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive.positive_forms_adjoints] blocked true
  let (angularCore, _) ← collectChecked env [`Concise.FieldModel.PositiveArea.positive_area_reproduction] blocked false
  IO.println s!"Checked {positiveProofs.length} native positive proofs in {positiveCore.size} field-free declarations, four cells in {fourCellCore.size}, two diagonals in {ladderCore.size}, expansion in {expandCore.size}, joint selection in {solutionCore.size}, both forms in {formsCore.size}, two evaluations in {angularCore.size}"
"""+verify)
audit=audit.replace('("witness_core", named witnessCore.keys)', '("witness_core", named witnessCore.keys),("positive_core", named positiveCore.keys),("four_core", named fourCellCore.keys),("ladder_core", named ladderCore.keys),("expand_core", named expandCore.keys),("solution_core", named solutionCore.keys),("forms_core", named formsCore.keys),("angular_core", named angularCore.keys)')
audit=audit.replace(verify,"""  let signProofs := proofs.toList.filter fun n =>
    Name.isPrefixOf `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign n
  unless signProofs.length == 88 do throwError "Native sign theorem count"
  let (signCore, _) ← collectChecked env signProofs blocked true
  let (zeroRoot, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign.script_sign_graph] blocked true
  let (coverageSign, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign.script_sign_coverage] blocked true
  let (allSquare, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign.script_sign_squares_iff] blocked true
  let (pairedSign, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign.script_sign_history_iff] blocked true
  let (bothSign, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign.script_sign_enlarge] blocked true
  let (quadSign, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign.script_sign_split] blocked true
  let (markFree, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign.script_sign_unmarked] blocked true
  let (entrySign, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign.script_sign_entry] blocked true
  IO.println s!"Checked {signProofs.length} native script and paired growth proofs in {signCore.size} field-free declarations, graph in {zeroRoot.size}, coverage in {coverageSign.size}, squares_iff in {allSquare.size}, history_iff in {pairedSign.size}, enlarge in {bothSign.size}, split in {quadSign.size}, unmarked in {markFree.size}, entry in {entrySign.size}"
"""+verify)
audit=audit.replace('("angular_core", named angularCore.keys)', '("angular_core", named angularCore.keys),("sign_core", named signCore.keys),("graph_sign_core", named zeroRoot.keys),("coverage_sign_core", named coverageSign.keys),("squares_iff_sign_core", named allSquare.keys),("history_iff_sign_core", named pairedSign.keys),("enlarge_sign_core", named bothSign.keys),("split_sign_core", named quadSign.keys),("unmarked_sign_core", named markFree.keys),("entry_sign_core", named entrySign.keys)')
audit=audit.replace(verify,"""  let jointProofs := proofs.toList.filter fun n =>
    Name.isPrefixOf `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint n &&
    n != `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_degree_independent && n != `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_exists
  unless jointProofs.length == 95 do throwError "Native joint theorem count"
  let (jointCore, _) ← collectChecked env jointProofs blocked true
  let (jcheck0, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_classify] blocked true
  let (jcheck1, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_linear] blocked true
  let (jcheck2, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_recover] blocked true
  let (jcheck3, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_cycle] blocked true
  let (jcheck4, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_degree_thermal] blocked true
  let (jcheck5, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_threshold] blocked true
  let (jcheck6, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_threshold_all] blocked true
  let (jcheck7, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_closure_dual] blocked true
  let (jcheck8, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_closure_ceiling] blocked true
  let (jcheck9, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_hull_search] blocked true
  let (jcheck10, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_selection] blocked true
  let (jcheck11, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_pair_iff] blocked true
  let (jcheck12, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_represent] blocked true
  let (jcheck13, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.joint_entry] blocked true
  IO.println s!"Checked {jointProofs.length} native joint proofs in {jointCore.size} declarations without field models"
  IO.println s!"Joint goals classify {jcheck0.size}, linear {jcheck1.size}, recover {jcheck2.size}, cycle {jcheck3.size}, degree_thermal {jcheck4.size}"
  IO.println s!"Joint goals threshold {jcheck5.size}, threshold_all {jcheck6.size}, closure_dual {jcheck7.size}, closure_ceiling {jcheck8.size}, hull_search {jcheck9.size}"
  IO.println s!"Joint goals selection {jcheck10.size}, pair_iff {jcheck11.size}, represent {jcheck12.size}, entry {jcheck13.size}"
"""+verify)
audit=audit.replace('("sign_core", named signCore.keys)', '("sign_core", named signCore.keys),("joint_core", named jointCore.keys),("classify_joint_core", named jcheck0.keys),("linear_joint_core", named jcheck1.keys),("recover_joint_core", named jcheck2.keys),("cycle_joint_core", named jcheck3.keys),("degree_thermal_joint_core", named jcheck4.keys),("threshold_joint_core", named jcheck5.keys),("threshold_all_joint_core", named jcheck6.keys),("closure_dual_joint_core", named jcheck7.keys),("closure_ceiling_joint_core", named jcheck8.keys),("hull_search_joint_core", named jcheck9.keys),("selection_joint_core", named jcheck10.keys),("pair_iff_joint_core", named jcheck11.keys),("represent_joint_core", named jcheck12.keys),("entry_joint_core", named jcheck13.keys)')
# Every local declaration was checked in the union above. Recollect the
# individual traces directly and check that they sit inside that same union.
# Avoid repeating the module lookup for every ancestor of each local proof.
trace_pass = """  for n in names.qsort Name.lt do
    let some _ := source? env n | throwError "Unknown source {n}"
    let (_, trace) := ((CollectAxioms.collect n).run env).run {}
    unless trace.axioms.isEmpty do throwError "Axioms in {n}"
    let deps := trace.visited.toList
    unless deps.all (fun m => input.contains m) do throwError "Trace outside checked union {n}"
    let dependencies := deps.filter (fun m => types.contains m && m != n)
    traces := traces.push (Json.mkObj [("root",toJson n.toString),
      ("size",toJson deps.length),("local",named dependencies)])
"""
i=audit.index('  for n in names.qsort Name.lt do',audit.index('  let mut traces :='))
j=audit.index('  let report :=',i)
audit=audit[:i]+trace_pass+audit[j:]
fields=re.findall(r'\("([a-z0-9_]+)",',audit[audit.index('  let report :='):])
if len(set(fields))!=len(fields) or 'row_test_core' not in fields: raise ValueError('audit key collision')
parts.append(audit)
if len(names)!=1421: raise RuntimeError('theorem inventory')
if '--inventory' in sys.argv: raise SystemExit(0)
digest=hashlib.sha256('\n'.join(parts).encode()).hexdigest()
print('Replay input',digest,flush=True)
ret=subprocess.run(['sh','lean.sh','-s','65536','--stdin'],input='\n'.join(parts),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=prev)
print('\n'.join(q for q in ret.stdout.splitlines() if 'does not depend on any axioms' not in q and not q.startswith('JOINT_REPORT ')))
if 'including 1426 theorem roots' not in ret.stdout or ret.returncode or 'Corrupted proof rejected' not in ret.stdout or 'depends on axioms:' in ret.stdout or ret.stdout.count('does not depend on any axioms')!=1516:
    if ret.returncode: print('Lean exit',ret.returncode,ret.stdout[-540:])
    raise SystemExit(1)

items=[json.loads(q[len("JOINT_REPORT "):]) for q in ret.stdout.splitlines() if q.startswith("JOINT_REPORT ")]
if len(items)!=1: raise RuntimeError('kernel inventory')
report=items[0]
if report['theorems']!=len(names)+5 or report['imports'] or report['trust']: raise RuntimeError('root check')
helpers={t['name'] for t in report['rows'] if t['is_theorem'] and '._proof_' in t['name']}
expected={state.rsplit('.',1)[0]+'.PolarCode.polar_code_'+part+'._proof_1'
          for part in ('of','bind','cut','zero','one')}
if helpers!=expected: raise RuntimeError('generated proof inventory')
report['generated_proofs']=sorted(helpers)
if {t['name'].split('.')[-1] for t in report['rows'] if t['is_theorem'] and t['name'] not in helpers}!=names: raise RuntimeError('theorem names')
if any(t['axioms'] for t in report['rows']): raise RuntimeError('axiom check')
if set(mods)!={t['module'] for t in report['rows']}: raise RuntimeError('coverage')
for stage in ('verified-bit','first-step and all radial fixed-state'):
    if f"Verified {report['proofs']} {stage} memberships" not in ret.stdout: raise RuntimeError(stage)
report['replay_input']=digest
report['control_rejected']='Corrupted proof rejected' in ret.stdout
report['memberships']=[s for s in ret.stdout.splitlines() if ' memberships each on ' in s]
report['sources']={m+'.lean':sha(root/(m+'.lean')) for m in mods}
for f in ('GrowthReplay.txt','growth-modules.txt','run_joint.py'):
    report['sources'][f]=sha(root/f)
if '--save' in sys.argv:
    path=root/'joint-audit.json'
    tmp=path.with_suffix('.json.tmp')
    tmp.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    tmp.replace(path)
print(f"Confirmed {len(names)} named theorem statements and {len(helpers)} generated proofs across {len(mods)} modules, all axiom lists empty.")
