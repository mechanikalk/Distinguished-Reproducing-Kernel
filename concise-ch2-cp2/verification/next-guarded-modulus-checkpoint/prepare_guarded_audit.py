from pathlib import Path
import json,re
D=Path(__file__).resolve().parent
prefix=(D/'Audit.lean').read_text().split('open Lean Elab Command ConciseAuditMemo in\nrun_cmd do')[0].replace('import LogDomain','import GuardedModulus')
ns='Concise.GuardedModulusDraft.'
base='Concise.RadialLogReadouts.'
forbidden=['Concise.RadialLogReadouts.radial_contrast_pair','Concise.RadialLogReadouts.radial_geodesic_readouts','Concise.RadialLogReadouts.compact_log_readout','Concise.RadialLogReadouts.noncompact_log_readout']
routes=[
 {'root':ns+'overlap_norm_sq','required':[base+'rawKernel_signed',base+'rawKernel_diagonal',base+'diagonal_positive','Drk.FPL.KernelJetCarrier.kernel','Real.sq_sqrt'],'forbidden':forbidden},
 {'root':ns+'source_modulus_pair','required':[ns+'overlap_modulus',ns+'overlap_norm_sq',base+'rawKernel_signed','Drk.FPL.KernelJetCarrier.kernel'],'forbidden':forbidden},
 {'root':ns+'guarded_logarithm','required':[ns+'overlap_modulus','Concise.LogDomainDraft.pair_log_domain_iff','Real.log_rpow'],'forbidden':forbidden},
 {'root':ns+'source_guarded_log_pair','required':[ns+'guarded_logarithm','Concise.LogDomainDraft.noncompact_denominator_nonzero','Concise.SignedMetricReadout.noncompact_metric_readout'],'forbidden':forbidden}
]
(D/'guarded-route-config.json').write_text(json.dumps({'global_forbidden_name_fragments':['MetricFromKernel','CH2Distance'],'routes':routes},indent=2)+'\n')
def arr(xs):return '#['+','.join('`'+x for x in xs)+']'
spec=',\n'.join(' (`'+r['root']+','+arr(r['required'])+','+arr(r['forbidden'])+')' for r in routes)
body='''open Lean Elab Command ConciseAuditMemo in
run_cmd do
 let env ← getEnv
 let mut names : Array Name := #[]
 for (n,_) in env.constants.toList do
  let some idx := env.getModuleIdxFor? n | continue
  if env.header.moduleNames[idx]! == `GuardedModulus then names := names.push n
 unless names.size ≥ 6 do throwError "Incomplete census"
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
  rows := rows.push (Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),("axioms",toJson (axs.map Name.toString))])
 IO.FS.writeFile "/private/tmp/CH2NextLogDomain/guarded-owned-axioms.json" (Json.arr rows).pretty
 let specs : Array (Name × Array Name × Array Name) := #[
SPEC]
 let mut routeRows : Array Json := #[]
 for (root,required,forbidden) in specs do
  let g := buildGraph env #[root]
  for n in forbidden do
   unless !(g.names.contains n) do throwError "Forbidden route {root}->{n}"
  let mut paths : Array Json := #[]
  for n in required do
   let p := pathTo g root n
   unless !p.isEmpty do throwError "Missing route {root}->{n}"
   paths := paths.push (Json.mkObj [("target",toJson n.toString),("path",toJson (p.map Name.toString))])
  routeRows := routeRows.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),("forbidden_absent",toJson (forbidden.map Name.toString)),("passed",toJson true)])
 IO.FS.writeFile "/private/tmp/CH2NextLogDomain/guarded-routes.json" (Json.arr routeRows).pretty
 logInfo m!"All {names.size} owned declarations standard-three-only; builtin/memo exact; {routeRows.size} routes passed"
set_option pp.universes true
'''.replace('SPEC',spec)
source=(D/'GuardedModulus.lean').read_text()
names=re.findall(r'^theorem (\w+)',source,re.M)
(D/'GuardedAudit.lean').write_text(prefix+body+''.join('#check @'+ns+n+'\n' for n in names))
(D/'guarded-source-inventory.json').write_text(json.dumps([{'name':ns+n,'kind':'theorem','line':next(i for i,l in enumerate(source.splitlines(),1) if l.startswith('theorem '+n+' '))} for n in names],indent=2)+'\n')
print('Prepared',len(names),'source queries and',len(routes),'routes')
