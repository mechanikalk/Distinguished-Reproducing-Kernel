"""Prepare a read-only direct-proof-artifact NativeJoint audit. Never install or build sources."""
from pathlib import Path
import hashlib,json
A=Path(__file__).resolve().parent;I=A.parent;R=I.parents[1];J=R/'verification/work-native-joint-specification'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
application=I/'main-application-plan/plan.json';ap=read(application);im=I/'import-manifest.json';manifest=read(im)
assert ap['target_root']==str(R) and len(ap['install_sources'])==121
assert sha(im)==ap['source_manifest_sha256']
modules=sorted(row['module'] for row in ap['install_sources']);assert len(set(modules))==121
assert all(row['target']==str(R/'Joint'/(row['module']+'.lean')) for row in ap['install_sources'])
fallback=I/'main-proof-fallback-plan-v2/plan.json';fallback_runner=fallback.parent/'run_proof_build.py'
assert read(fallback)['contract']=='direct-lean-olean-only-v2'
pins={str(fallback):sha(fallback),str(fallback_runner):sha(fallback_runner),str(A/'v2-origin.json'):sha(A/'v2-origin.json'),str(A/'v3-origin.json'):sha(A/'v3-origin.json'),str(application):sha(application),str(im):sha(im),str(I/'main-preservation.json'):sha(I/'main-preservation.json')}
packages={p['label']:p for p in manifest['packages']}
selected={
 'raw_complete_certificate':'audits/final-raw-audit-3',
 'compositional_original_identity_acceptance':'evidence/audit_2',
 'exact_semantic_interpretation':'audit-3',
 'fixed_solution_membership':'fixed-audit-code3-sidecars',
 'quarter_turn':'audit','real_scalar_separation':'audit','operator-certificate':'audit',
 'operator-membership':'audit','scalar-reconstruction':'reflection-audit',
 'reflection-certificate':'audit','operator-cubic':'audit','scalar-reconstruction-initial':'audit'}
provenance=[]
for label,rel in selected.items():
 p=packages['scalar-reconstruction' if label=='scalar-reconstruction-initial' else label];mf=Path(p['manifest']);assert sha(mf)==p['sha256'];m=read(mf);pins[str(mf)]=sha(mf)
 files={}
 for basename in ['full-graph.json','owned-axioms.json','owned-expression-fingerprints.json','compiled-inventory.json','routes.json','summary.json','result.json','inputs.json']:
  key=rel+'/'+basename
  if key not in m['files']:continue
  f=mf.parent/key;assert sha(f)==m['files'][key];pins[str(f)]=m['files'][key];files[basename]={'path':str(f),'sha256':m['files'][key]}
 assert all(n in files for n in ['full-graph.json','owned-axioms.json','owned-expression-fingerprints.json'])
 provenance.append({'label':label,'manifest':str(mf),'manifest_sha256':sha(mf),'files':files})
source_rows={}
for row in ap['install_sources']:
 n=row['module'];p=Path(row['source']);assert sha(p)==row['source_sha256'];pins[str(p)]=sha(p)
 old=manifest['modules'].get(n)
 if old:
  q=Path(old['source_snapshot']);assert sha(q)==row['source_sha256']==old['source_sha256'];pins[str(q)]=sha(q)
  source_rows[n]={'source_sha256':row['source_sha256'],'frozen_source':str(q),'frozen_artifact_sha256':old['artifact_sha256'],'frozen_artifact':old['artifact_snapshot'],'contexts':old['contexts']}
 else:
  assert n in {'NativeJoint','NativeJointRaw'}
  source_rows[n]={'source_sha256':row['source_sha256'],'new_import_only_umbrella':True}
for p in [J/'membership-audit/context-sets.json',J/'membership-checkpoint/manifest.json']:
 pins[str(p)]=sha(p)
collector_template=J/'conditional-halving/audit/Audit.lean'
s=collector_template.read_text();first=s.index('import Lean');s='\n'.join('import '+n for n in modules)+'\n'+s[first:]
s=s.replace('NativeJointConditionalHalvingAudit','NativeJointMainIntegrationAudit')
start=s.index('  let directory : System.FilePath :=');end=s.index('\n  let env ← getEnv',start)
s=s[:start]+'''  let some outputDirectory ← IO.getEnv "NATIVEJOINT_AUDIT_DIR" | throwError "Audit output directory is required"
  let directory : System.FilePath := outputDirectory''' +s[end:]
start=s.index('    if #[ `NativeJointConditionalHalving');end=s.index('.contains env.header.moduleNames[idx]!',start)
s=s[:start]+'    if #['+', '.join('`'+n for n in modules)+']'+s[end:]
s=s.replace('Empty conditional-halving ownership inventory','Empty installed NativeJoint ownership inventory')
s=s.replace('conditional-halving certificate and member owners','installed NativeJoint owners')
s=s.replace('    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty','    if rows.size % 512 == 0 || rows.size == names.size then\n      IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty')
needle='  IO.FS.writeFile (directory / "compiled-inventory.json")'
pos=s.index(needle)
s=s[:pos]+'''  let planned : Array Name := #['''+', '.join('`'+n for n in modules)+''']
  unless planned.all env.header.moduleNames.contains do throwError "Some planned modules were not imported"
  let moduleCounts := planned.map fun moduleName => Json.mkObj [
    ("module", toJson moduleName.toString),
    ("owned_declarations", toJson (names.filter fun n =>
      ((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous == moduleName).size)]
  IO.FS.writeFile (directory / "module-ownership.json") (Json.pretty <| toJson moduleCounts)
''' + s[pos:]
(A/'Audit.lean').write_text(s)
probe='\n'.join('import '+n for n in modules)+'''\nimport Lean
open Lean Elab Command in
run_cmd do
  let some outputDirectory ← IO.getEnv "NATIVEJOINT_AUDIT_DIR" | throwError "Audit output directory is required"
  let env ← getEnv
  IO.FS.writeFile (System.FilePath.mk outputDirectory / "probe-imports.json")
    (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
'''
(A/'Probe.lean').write_text(probe)
(A/'provenance-catalog.json').write_text(json.dumps({'packages':provenance,'sources':source_rows},indent=2)+'\n')
(A/'preparation-inputs.json').write_text(json.dumps({'files':pins,'collector_template':str(collector_template),'collector_template_sha256':sha(collector_template),'collector_adaptation':'Only explicit imports/121-module ownership, output directory environment, per-module inventory and batched progress writes differ. Complete type/body graph traversal and builtin/memo axiom agreement remain unchanged.'},indent=2)+'\n')
plan={'status':'prepared-not-executed','owned_modules':modules,'owned_module_count':121,'application_plan':str(application),'application_plan_sha256':sha(application),'source_manifest':str(im),'source_manifest_sha256':sha(im),'target_root':str(R),'project_artifact_root':str(R/'.lake/build/lib/lean'),'main_build_receipt':str(I/'main-application/main-proof-build-no-ilean/result.json'),'direct_build_plan':str(fallback),'direct_build_plan_sha256':sha(fallback),'direct_build_runner':str(fallback_runner),'direct_build_runner_sha256':sha(fallback_runner),'build_mode':'direct-lean-olean-only','full_lake_build_success':False,'native_c_requested':False,'editor_info_requested':False,'installation_receipt':str(I/'main-application/result.json'),'fresh_candidate_gate':str(I/'fresh-build-summary.json'),'compiler':'/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','compiler_sha256':sha(Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean')),'raw_project_modules':sorted((set(manifest['raw_import_closure']) & set(manifest['modules'])) | {'NativeJointRaw'}),'raw_umbrella':'NativeJointRaw','full_umbrella':'NativeJoint','allowed_axioms':['Classical.choice','Quot.sound','propext'],'collector_timeout_seconds':1200,'probe_timeout_seconds':120,'scope':['All declarations owned by exactly the121 planned installed modules, including generated helpers; two import-only umbrellas may own zero declarations.','Exactly actual imported primary artifacts plus all four sidecar locations bound before collection, checked again afterward. Main project modules must resolve to the fresh direct Lean proof artifacts or the explicitly bound 109-module baseline in the main artifact tree; verification/candidate artifacts never enter LEAN_PATH.','Full union of type/body/inductive-constructor references, missing-node rejection, builtin/memo axiom equality for every owner, independent Python closure verification.','Compare frozen graph rows, available owner inventories, expression fingerprints, builtin axioms and historical supplier contexts. Report gaps instead of claiming unavailable provenance.','Raw source closure has99 project modules with only Init external imports; quotient laws may retain measured Lean axioms.','Semantic and membership routes retain explicit complex interpretation, source admission and historical Drk suppliers.','Existing Concise166 checker and its files remain unchanged; this is a separate audit and does not extend that contract.'],'direct_build_contract':'All 121 unchanged installed sources have strict direct -o-only compiler successes; fresh primary and four sidecar locations match publication, with absent sidecars still absent. The 109-module baseline, preserved unsuccessful full Lake receipt, adoption/no-children receipt, preserved unsuccessful -o/-i receipt, prior-output archive and every stage input are revalidated. No successful full Lake/native-C build is claimed.','main_written':False,'original_written':False}
(A/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
print(json.dumps({'plan_sha256':sha(A/'plan.json'),'modules':len(modules),'selected_frozen_baselines':len(provenance),'prepared_only':True}))
