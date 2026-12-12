"""Freeze the incidence-generated operator extension after independent evidence review."""
from pathlib import Path
import hashlib,json,shutil,sys
D=Path(__file__).resolve().parent;J=D.parent;A=D/'audit';Q=D/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert sys.argv[1:]
reviews=[];reviewed=set();has_audit_review=False
for name in sys.argv[1:]:
 p=(D/name).resolve();assert p.is_relative_to(D/'reviews');r=read(p)
 assert r['status'] in {'passed','source-review-passed','independent-audit-review-passed','independent-review-passed'}
 assert not r.get('unresolved',[])
 pins=r.get('reviewed_files',r.get('reviewed_sha256',{}));assert pins
 for n,h in pins.items():assert sha(Path(n))==h,n;reviewed.add(Path(n).resolve())
 if (A/'summary.json').resolve() in {Path(n).resolve() for n in pins}:has_audit_review=True
 reviews.append(p)
assert has_audit_review
cohort=read(D/'source-cohort.json')
for mod,row in cohort['modules'].items():
 for ext,key in [('.lean','source_sha256'),('.olean','artifact_sha256')]:
  p=D/(mod+ext);assert sha(p)==row[key] and p.resolve() in reviewed
 for f,key in [('result.json','build_result_sha256'),('inputs.json','build_inputs_sha256')]:assert sha(D/row['build']/f)==row[key]
for n in ['result.json','inputs.json','summary.json','routes.json','full-graph.json','owned-axioms.json','import-sidecars.json','check_routes.py']:
 assert (A/n).resolve() in reviewed,n
s=read(A/'summary.json');r=read(A/'result.json')
assert s['status']==r['status']=='passed';assert s['owned_count']==s['selected_routes']==164 and s['owned_theorems']==94
assert s['source_admission_retained'] and s['literal_incidence_halving_generator'] and s['faithful_old_ring_embedding']
assert s['proper_enlargement_in_actual_model'] and s['inverse_two_constructed']
assert not s['native_halving_certificate'] and not s['scalar_field_reconstructed'] and not s['native_rules_changed']
assert s['halving_or_fixed_joint_acceptance_provider_absent']
assert s['source_cohort_sha256']==sha(D/'source-cohort.json')
assert s['audit_result_sha256']==sha(A/'result.json');assert r['inputs_sha256']==sha(A/'inputs.json')
assert r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal']
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
for row in read(A/'import-sidecars.json'):
 p=Path(row['path']);assert p.is_file()==row['exists'],p
 if row['exists']:assert sha(p)==row['sha256'],p
for n,row in s['upstream_checkpoints'].items():
 p=Path(n);assert sha(p)==row['sha256']
 for rel,h in read(p)['files'].items():assert sha(p.parent/rel)==h,str(p.parent/rel)
assert not Q.exists();Q.mkdir();origins={}
def copy(p,rel):
 d=Q/rel;d.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,d);assert sha(p)==sha(d)
 origins[str(rel)]={'path':str(p),'sha256':sha(p)}
for mod in cohort['modules']:
 for ext in ['.lean','.olean','.olean.private','.olean.server','.ilean','.ir']:
  p=D/(mod+ext)
  if p.is_file():copy(p,Path(p.name))
for name in ['build.py','prepare.py','source-cohort.json','freeze.py']:copy(D/name,Path(name))
for folder in [*[D/row['build'] for row in cohort['modules'].values()],A,D/'reviews']:
 for p in sorted(folder.rglob('*')):
  if p.is_file() and '__pycache__' not in p.parts:copy(p,p.relative_to(D))
for row in read(A/'resolved-imports.json'):
 p=Path(row['artifact'])
 if p.parent in {J/'scalar-reconstruction',J/'operator-field-analysis',J/'incidence-halving',J/'quarter-turn-certificate'}:
  for ext in ['.lean','.olean','.olean.private','.olean.server','.ilean','.ir']:
   f=p.with_suffix(ext)
   if f.is_file():copy(f,Path('imported-boundaries')/p.parent.name/f.name)
for n in s['upstream_checkpoints']:
 p=Path(n);copy(p,Path('upstream-manifests')/(p.parent.parent.name+'.json'))
qt=J/'quarter-turn-certificate/checkpoint/manifest.json';copy(qt,Path('upstream-manifests/quarter-turn-certificate.json'))
final={**s,'independent_reviews':{p.name:sha(p) for p in reviews},'scope_limit':'Explicit Halving laws generate a larger action ring; the actual model supplies Halving using literal carried incidence. The inclusion is faithful and proper, and two is invertible. Source admission, calibrated complex point-group foundations, inherited quarter-turn acceptance and standard semantic axioms remain. This is not an unconditional native halving member or complete field.'}
(Q/'summary.json').write_text(json.dumps(final,indent=2)+'\n')
files={str(p.relative_to(Q)):sha(p) for p in sorted(Q.rglob('*')) if p.is_file()}
manifest={'status':'frozen-private-incidence-generated-operator-extension','files':files,'source_origins':origins,'modules':3,'owned_count':164,'owned_theorems':94,'selected_routes':164,'scope':s['scope'],'main_written':False,'original_written':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');assert all(sha(Q/n)==h for n,h in files.items())
print(json.dumps({'manifest':str(Q/'manifest.json'),'manifest_sha256':sha(Q/'manifest.json'),'summary_sha256':sha(Q/'summary.json'),'files':len(files)}))
