from pathlib import Path
import hashlib,json,shutil,sys
D=Path(__file__).resolve().parent;J=D.parent;C=J/'certificates';P=D/'checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());peer=Path(sys.argv[1]);review=read(peer)
assert review['status'].startswith('passed') and review.get('unresolved',[])==[]
for n in ['result.json','core-import-result.json','summary.json']:assert read(D/n)['status']=='passed'
assert read(D/'result.json')['exit_code']==0 and read(D/'result.json')['all_actual_import_artifacts_bound']
for k,h in read(D/'inputs.json')['files'].items():assert sha(Path(k))==h,(k,'current audit input changed')
cohort=read(C/'companion-source-cohort.json');assert sha(C/'companion-source-cohort.json')=='c5bf06ce038ed2a0b28132d314ffc49794187996023f626cc4663445d6ac8c22'
paths=set()
for row in cohort['modules']:
 for key in ['source','artifact','build_result','lean_path']:
  p=Path(row[key]);assert sha(p)==row[key+'_sha256'];paths.add(p)
for p in C.iterdir():
 if p.is_dir() and (p.name.startswith('companion-build-') or p.name in ['probe-build-1','checks-build-1','meaning-build-1','concrete-build-1']):paths.update(q for q in p.rglob('*') if q.is_file())
for name in ['companion-source-cohort.json','NativeJointCompanionProbe.lean','NativeJointCompanionProbe.olean','build.py','build_meaning.py','build_concrete.py']:
 p=C/name;assert p.is_file();paths.add(p)
assert not P.exists();P.mkdir();origins={}
def copy(p,q):
 q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(p)==sha(q);origins[str(q.relative_to(P))]={'path':str(p),'sha256':sha(p)}
for p in sorted(paths):copy(p,P/'prototype'/p.relative_to(C))
for p in sorted(D.rglob('*')):
 if p.is_file() and not p.is_relative_to(P):copy(p,P/'audit'/p.relative_to(D))
source=J/'elaboration/reviews/companion-certificate-source-review.json';assert sha(source)=='d329af0846d259cf7c444292f7aba6b2b935be49c30587634dd222e0e6640298'
copy(source,P/'reviews/source-mathematical-scope-review.json');copy(peer,P/'reviews/auditor-policy-independent-review.json')
s=read(D/'summary.json');s.update({'package_status':'frozen-private-checked-companion-certificate','all_four_sources_and_artifacts_included':True,'prior_failures_retained':True,'history_scope':'Companion builds 1–3 retained alongside successful structural-reifier-dependent build4; original runtime-only probe and all final module strict builds retained. Adjoint and finite certificates are separate, excluded cohorts.','main_or_original_files_written':False});(P/'summary.json').write_text(json.dumps(s,indent=2)+'\n')
files={str(p.relative_to(P)):sha(p) for p in sorted(P.rglob('*')) if p.is_file() and p!=P/'manifest.json'}
m={'status':'frozen-private-native-joint-companion-certificate-checkpoint','files':files,'source_origins':origins,'modules':4,'owned_declarations':48,'core_and_test_empty_axiom_owners':39,'selected_routes':18,'full_graph_nodes':15242,'main_written':False,'original_written':False,'scope':s['scope']};(P/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
for p in P.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'path':str(P/'manifest.json'),'sha256':sha(P/'manifest.json'),'files':len(files),'summary_sha256':sha(P/'summary.json')},indent=2))
