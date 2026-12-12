from pathlib import Path
import hashlib,json,shutil,sys
D=Path(__file__).resolve().parent;J=D.parent;C=J/'certificates';P=D/'checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());peer=Path(sys.argv[1]);review=read(peer)
assert review['status'].startswith('passed') and review.get('unresolved',[])==[]
for n in ['result.json','core-import-result.json','summary.json']:assert read(D/n)['status']=='passed'
assert read(D/'result.json')['exit_code']==0 and read(D/'result.json')['all_actual_import_artifacts_bound']
for k,h in read(D/'inputs.json')['files'].items():assert sha(Path(k))==h,(k,'current audit input changed')
cohort=read(C/'adjoint-finite-source-cohort.json');assert sha(C/'adjoint-finite-source-cohort.json')=='8bdc4a71e28664e3348ed622e34a77004edf24f6c9f4f8a1bfd027b906db2152';assert len(cohort['modules'])==9
paths={C/'adjoint-finite-source-cohort.json',C/'adjoint-source-cohort.json'}
for row in cohort['modules']:
 for key in ['source','artifact','build_result','lean_path']:
  p=Path(row[key]);assert sha(p)==row[key+'_sha256'];paths.add(p)
 b=Path(row['build_result']).parent;paths.update(p for p in b.rglob('*') if p.is_file());data=read(b/'inputs.json');data=data.get('files',data)
 for name,h in data.items():
  p=Path(name)
  if p.parent==C and p.suffix=='.py':assert sha(p)==h;paths.add(p)
assert not P.exists();P.mkdir();origins={}
def copy(p,q):
 q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(p)==sha(q);origins[str(q.relative_to(P))]={'path':str(p),'sha256':sha(p)}
for p in sorted(paths):copy(p,P/'prototype'/p.relative_to(C))
for p in sorted(D.rglob('*')):
 if p.is_file() and not p.is_relative_to(P):copy(p,P/'audit'/p.relative_to(D))
source=J/'elaboration/reviews/adjoint-finite-certificate-source-review.json';assert sha(source)=='6e6635a57c8b7d23c9d8718feadce5ada6098fa0543fecc296eadccd858b8907';copy(source,P/'reviews/source-mathematical-scope-review.json');copy(peer,P/'reviews/auditor-policy-independent-review.json')
reflection=J/'algebra/checkpoint/manifest.json';assert sha(reflection)=='d46282f54aeaf178fcfd44070621f75d1d427eac0cb12147867d6d93df447ad4';copy(reflection,P/'dependencies/scalar-reflection-checkpoint-manifest.json')
s=read(D/'summary.json');s.update({'package_status':'frozen-private-checked-adjoint-and-finite-certificates','all_nine_sources_and_artifacts_included':True,'scope_separation':'Nine exact modules only. Companion certificate cohort excluded. Historical scalar reifier failures remain in the separately linked frozen dependency package; all nine final strict builds are included here.','main_or_original_files_written':False});(P/'summary.json').write_text(json.dumps(s,indent=2)+'\n')
files={str(p.relative_to(P)):sha(p) for p in sorted(P.rglob('*')) if p.is_file() and p!=P/'manifest.json'};m={'status':'frozen-private-native-joint-adjoint-finite-certificate-checkpoint','files':files,'source_origins':origins,'modules':9,'owned_declarations':84,'core_and_test_empty_axiom_owners':61,'selected_routes':29,'full_graph_nodes':15400,'main_written':False,'original_written':False,'scope':s['scope']};(P/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
for p in P.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'path':str(P/'manifest.json'),'sha256':sha(P/'manifest.json'),'files':len(files),'summary_sha256':sha(P/'summary.json')},indent=2))
