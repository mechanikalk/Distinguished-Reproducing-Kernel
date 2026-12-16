from pathlib import Path
import re,json,hashlib
I=Path(__file__).parent;s=(I/'RadialLogReadouts.lean').read_text();decs=[]
for k,l in enumerate(s.splitlines(),1):
 m=re.match(r'(theorem|def) ([A-Za-z_]+)',l)
 if m:decs.append({'name':'Concise.RadialLogReadoutsDraft.'+m[2],'kind':m[1],'line':k})
(I/'source-inventory.json').write_text(json.dumps(decs,indent=2)+'\n')
a=Path('/private/tmp/CH2RadialMoment/Audit.lean').read_text();a=a[:a.index('open Lean Elab Command ConciseAuditMemo in')];a=a.replace('import RadialSourceDraft','import RadialLogReadouts')
a+='''open Lean Elab Command ConciseAuditMemo in
run_cmd do
 let env ← getEnv
 let mut names : Array Name := #[]
 for (n,_) in env.constants.toList do
  let some idx := env.getModuleIdxFor? n | continue
  if env.header.moduleNames[idx]! == `RadialLogReadouts then names := names.push n
 unless names.size ≥ 20 do throwError "Incomplete own census"
 let graph := buildGraph env names
 let memo := collectAll graph
 for n in graph.names do
  if n.toString.contains "MetricFromKernel" || n.toString.contains "CH2Distance" then
   throwError "Forbidden assumed metric supplier {n}"
 let mut rows : Array Json := #[]
 for n in names do
  let axs := (← collectAxioms n).qsort Name.lt
  unless axs == sorted memo n do throwError "Builtin/memo mismatch {n}"
  for ax in axs do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected axiom {n}:{ax}"
  rows := rows.push (Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),
   ("axioms",toJson (axs.map Name.toString))])
 IO.FS.writeFile "/private/tmp/CH2RadialLogReadouts/owned-axioms.json" (Json.arr rows).pretty
 let specs : Array (Name × Array Name) := #[
 (`Concise.RadialLogReadoutsDraft.normalizer_valid, #[`Concise.RadialLogReadoutsDraft.rawKernel_diagonal,`Concise.RadialLogReadoutsDraft.diagonal_positive,`Drk.FPL.KernelJetCarrier.kernel]),
 (`Concise.RadialLogReadoutsDraft.normalized_origin_norm, #[`Concise.RadialLogReadoutsDraft.normalizedOverlap,`Concise.RadialLogReadoutsDraft.rawKernel_origin,`Concise.RadialLogReadoutsDraft.rawKernel_diagonal,`Drk.FPL.KernelJetCarrier.kernel_origin]),
 (`Concise.RadialLogReadoutsDraft.radial_contrast, #[`Concise.RadialLogReadoutsDraft.normalized_origin_norm,`Concise.RadialLogReadoutsDraft.diagonal_positive,`Real.log_sqrt,`Real.log_pow]),
 (`Concise.RadialLogReadoutsDraft.compact_log_readout, #[`Concise.RadialLogReadoutsDraft.compact_radial_contrast,`Concise.RadialMoment.compact_radial_cos_sq,`Concise.SignedMetricReadout.compact_metric_readout,`Concise.CompactAngularDistance.angularDistance]),
 (`Concise.RadialLogReadoutsDraft.noncompact_log_readout, #[`Concise.RadialLogReadoutsDraft.noncompact_radial_contrast,`Concise.RadialMoment.noncompact_radial_cosh_sq,`Concise.SignedMetricReadout.noncompact_metric_readout,`Concise.HyperbolicMetric.distance]),
 (`Concise.RadialLogReadoutsDraft.radial_contrast_pair, #[`Concise.RadialLogReadoutsDraft.compact_radial_contrast,`Concise.RadialLogReadoutsDraft.noncompact_radial_contrast,`Drk.FPL.KernelJetCarrier.kernel]),
 (`Concise.RadialLogReadoutsDraft.radial_geodesic_readouts, #[`Concise.RadialLogReadoutsDraft.compact_log_readout,`Concise.RadialLogReadoutsDraft.noncompact_log_readout,`Concise.RadialMoment.rho_eq_tan_radius,`Concise.RadialMoment.rho_eq_tanh_radius])]
 let mut routeRows : Array Json := #[]
 for (root,required) in specs do
  let g := buildGraph env #[root]
  let mut paths : Array Json := #[]
  for n in required do
   let p := pathTo g root n
   unless !p.isEmpty do throwError "Missing route {root}->{n}"
   paths := paths.push (Json.mkObj [("target",toJson n.toString),("path",toJson (p.map Name.toString))])
  routeRows := routeRows.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),("passed",toJson true)])
 IO.FS.writeFile "/private/tmp/CH2RadialLogReadouts/routes.json" (Json.arr routeRows).pretty
 logInfo m!"All {names.size} owned declarations standard-three-only; builtin/memo exact; {routeRows.size} routes passed"
set_option pp.universes true
'''
for d in decs:a+='#check @'+d['name']+'\n'
(I/'Audit.lean').write_text(a);print(len(decs),'source names; source SHA',hashlib.sha256((I/'RadialLogReadouts.lean').read_bytes()).hexdigest())
