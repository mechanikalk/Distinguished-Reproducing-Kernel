from pathlib import Path
import hashlib,re,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=D/'PhaseAmbiguity.lean';assert sha(source)==json.loads((D/'compile-3-result.json').read_text())['source_sha256']
export=R/'scripts/verification/ExportConciseDependencies.lean';assert sha(export)=='8a0d4329c17624951504c0181df5a7d4692db1dfe8b1dd7885110e29c4d16648'
text=export.read_text();memo=text[text.index('structure Node where'):text.index('def ownedModule')]
N='Concise.PhaseAmbiguity.';headers=[N+n for n in re.findall(r'^(?:def|theorem) ([A-Za-z0-9_]+)',source.read_text(),re.M)];assert len(headers)==10
arr=lambda xs:'#['+','.join('`'+n for n in xs)+']'
old=['Concise.PairingRecovery.real_cube_injective','Concise.PairingRecovery.compact_kernel_pairing_unique','Concise.PairingRecovery.form_eq_of_diagonal_cubes','Concise.NoncompactPairing.noncompact_kernel_pairing_unique','Concise.NoncompactPairing.noncompact_kernel_pairing_exists_unique']
core=['phaseForm_compatible']
routes=[
 (N+'zeta_cube',['Real.sq_sqrt']),
 (N+'phaseForm_compatible',['Concise.PhaseRecovery.kernel_compatible_of_phase',N+'zeta_cube']),
 (N+'phaseForm_ne_signed',[N+'zeta_ne_one','Concise.PhaseRecovery.signed_anchor']),
 (N+'phaseForm_normalized',['Concise.PhaseRecovery.kernel_pairing_normalized']),
 (N+'phaseForm_projector',['Concise.PhaseRecovery.kernel_projector']),
 (N+'phaseForm_quadrance_spread',['Concise.PhaseRecovery.kernel_quadrance_spread']),
 (N+'raw_pairing_ambiguity',[N+'phaseForm_compatible',N+'phaseForm_ne_signed',N+'phaseForm_normalized',N+'phaseForm_projector'])]
code='import Lean\nimport PhaseAmbiguity\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace PhaseAudit\nopen Lean\n'+memo+'''
def reachable (graph : Graph) (root : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let n := pending[cursor]!
    cursor := cursor + 1
    if seen.contains n then continue
    seen := seen.insert n
    pending := pending ++ ((graph.nodes.find? n).map Node.dependencies).getD #[]
  return seen
'''
code+='def headers : Array Name := '+arr(headers)+'\n'
code+='def oldSuppliers : Array Name := '+arr(old)+'\n'
code+='def coreRoots : Array Name := '+arr([N+n for n in core])+'\n'
code+='def routeSpecs : Array (Name × Array Name) := #['+','.join('(`'+n+','+arr(req)+')' for n,req in routes)+']\n'
code+='''end PhaseAudit
open Lean Elab Command PhaseAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do throwError "Wrong toolchain"
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `PhaseAmbiguity then some n else none).toArray.qsort Name.lt
  for n in headers do
    unless names.contains n do throwError "Missing phase source declaration {n}"
  for n in oldSuppliers do
    unless env.contains n do throwError "Unknown forbidden supplier {n}"
  let graph := buildGraph env names
  let memo := collectAll graph
  let mut axioms : Array Json := #[]
  for n in names do
    let builtin := (← collectAxioms n).qsort Name.lt
    let cached := sorted memo n
    unless builtin == cached do throwError "Builtin/memo disagreement {n}"
    unless builtin.all (#[``propext,``Classical.choice,``Quot.sound].contains ·) do throwError "Unexpected axiom {n}:{builtin}"
    let found := oldSuppliers.filter (reachable graph n).contains
    unless found.isEmpty do throwError "Old Hermitian-class uniqueness supplies new phase proof {n}:{found}"
    let some info := env.find? n | throwError "Missing owned declaration"
    let bodyRefs := match info.value? (allowOpaque := true) with | some e => e.getUsedConstants | none => #[]
    axioms := axioms.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),
      ("builtin_axioms",toJson (builtin.map Name.toString)),("memoized_axioms",toJson (cached.map Name.toString)),
      ("equal",toJson true),("type_references",toJson (info.type.getUsedConstants.map Name.toString)),
      ("body_references",toJson (bodyRefs.map Name.toString)),("old_hermitian_suppliers_reached",toJson (found.map Name.toString))]
  let mut core : Array Json := #[]
  for root in coreRoots do
    let reached := reachable graph root
    let forbidden := graph.names.filter fun n => reached.contains n && (
      n.toString.startsWith "Concise.QuadranceSpread." || n.toString.startsWith "Concise.TraceProjectors." ||
      #[`Concise.GenericTraceProjectors.projector,`Concise.GenericTraceProjectors.rankOne,
        `Concise.GenericTraceProjectors.functional,`Concise.GenericTraceProjectors.centered].contains n)
    unless forbidden.isEmpty do throwError "Projection/quadrance/spread circularity {root}:{forbidden}"
    core := core.push <| Json.mkObj [("root",toJson root.toString),("full_imported_closure_count",toJson reached.size),
      ("projection_quadrance_spread_dependencies",toJson (forbidden.map Name.toString))]
  let mut routes : Array Json := #[]
  for (root,required) in routeSpecs do
    let reached := reachable graph root
    for n in required do
      unless env.contains n && reached.contains n do throwError "Missing phase route {root}:{n}"
    routes := routes.push <| Json.mkObj [("root",toJson root.toString),
      ("required_present",toJson (required.map Name.toString)),("full_imported_closure_count",toJson reached.size)]
  IO.FS.writeFile "'''+str(D/'owned-audit.json')+'''" <| Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("owned_count",toJson names.size),("source_headers_checked",toJson headers.size),
    ("full_graph_nodes",toJson graph.names.size),("full_graph_edges",toJson graph.edgeCount),
    ("rows",Json.arr axioms),("core_no_projection_routes",Json.arr core),("routes",Json.arr routes),
    ("old_hermitian_uniqueness_suppliers_absent",toJson (oldSuppliers.map Name.toString)),
    ("scope",toJson "Every compiled explicit-phase-ambiguity declaration, including private/generated, audited by built-in and memoized checked-kernel traversal. Full imported TYPE/BODY closures. The compatible-form witness does not use projector/quadrance/spread or old Hermitian-class uniqueness. This is only a raw scalar-phase ambiguity within supplied scalar/chart/kernel semantics, not a counterexample to a primitive fixed point.")]
  logInfo m!"All {names.size} phase-owned declarations audited; {core.size} core exclusions and {routes.size} positive route requirements passed"
set_option pp.universes true
set_option format.width 160
'''
code+='\n'.join('#check '+n for n in headers)+'\n'
(D/'Audit.lean').write_text(code)
(D/'audit-inputs.json').write_text(json.dumps({'source_sha256':sha(source),'artifact_sha256':sha(D/'PhaseAmbiguity.olean'),'audit_source_sha256':sha(D/'Audit.lean'),'memo_source_sha256':sha(export),'headers':headers,'core_roots':[N+n for n in core],'route_specs':routes,'old_forbidden':old},indent=2)+'\n')
