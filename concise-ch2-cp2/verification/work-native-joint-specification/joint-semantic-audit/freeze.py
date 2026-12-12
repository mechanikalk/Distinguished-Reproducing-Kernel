"""Freeze exact semantic proof audit, failures and independent review without editing inputs."""
from pathlib import Path
import hashlib,json,shutil,sys
D=Path(__file__).resolve().parent;A=D/'audit-3';Q=D/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
peer=D/'reviews'/sys.argv[1];assert peer.parent==D/'reviews'
p=read(peer);assert p['status'] in {'passed','independent-audit-review-passed'} and not p.get('unresolved',[])
pins=p.get('reviewed_sha256',p.get('reviewed_files',{}));assert pins
for name,h in pins.items():assert sha(Path(name))==h,name
summary=read(A/'summary.json');r=read(A/'result.json');prep=read(D/'preparation.json')
assert summary['status']==r['status']=='passed' and summary['owned_count']==summary['owned_theorems']==5
assert summary['arbitrary_certificate_independent_owners']==3 and summary['fixed_corollaries']==2
assert summary['actual_compositional_node_checks_per_fixed_corollary']==569
assert r['all_import_sidecars_presence_and_hashes_unchanged']
assert r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound'] and r['probe_and_actual_import_sets_equal']
assert r['inputs_sha256']==sha(A/'inputs.json');assert summary['audit_result_sha256']==sha(A/'result.json')
for name,h in read(A/'inputs.json')['files'].items():assert sha(Path(name))==h,name
for name,h in summary['prior_exact_context_policy_sources'].items():assert sha(Path(name))==h,name
for name,entry in prep['origins'].items():assert sha(Path(name))==entry['sha256']==sha(Path(entry['origin'])),name
build=D/'source-builds/specification-meaning-1';br=read(build/'result.json');assert br['exit_code']==0 and br['bound_inputs_unchanged']
assert sha(build/'inputs.json')==br['inputs_sha256'];assert sha(build/'source.lean')==br['source_sha256']==prep['source_sha256']
assert sha(D/'imports/NativeJointSpecificationMeaning.olean')==br['artifact_sha256']==prep['artifact_sha256']
assert not Q.exists();files=[p for p in D.rglob('*') if p.is_file()];Q.mkdir();origins={}
for src in sorted(files):
 rel=src.relative_to(D);dest=Q/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dest)
 assert sha(src)==sha(dest);origins[str(rel)]={'path':str(src),'sha256':sha(src)}
frozen={**summary,'independent_review_sha256':sha(peer),'private_import_modules':prep['private_modules'],'external_import_artifacts':'All actual primary artifacts, present .olean.private/.server/.ilean/.ir sidecars and available sources are hashed; absent sidecars recorded and rechecked. Toolchain and package library trees are referenced by hashes rather than duplicated.','strict_semantic_source_sha256':prep['source_sha256'],'strict_semantic_artifact_sha256':prep['artifact_sha256'],'failed_attempts_retained':['failed-preparation-1: input schema error before probe','root audit: terminal stack overflow','audit-2/failed-route-policy-1: overbroad module ban corrected only for exact RuleCode alias']}
(Q/'summary.json').write_text(json.dumps(frozen,indent=2)+'\n')
files={str(p.relative_to(Q)):sha(p) for p in sorted(Q.rglob('*')) if p.is_file()}
manifest={'status':'frozen-private-complete-joint-semantic-audit','files':files,'source_origins':origins,'owned_count':5,'owned_theorems':5,'arbitrary_certificate_boundaries':3,'fixed_corollaries':2,'scope':summary['scope'],'main_written':False,'original_written':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');assert all(sha(Q/p)==h for p,h in files.items())
print(json.dumps({'manifest':str(Q/'manifest.json'),'manifest_sha256':sha(Q/'manifest.json'),'files':len(files),'bytes':sum((Q/p).stat().st_size for p in files)}),flush=True)
