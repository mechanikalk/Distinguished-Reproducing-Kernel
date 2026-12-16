from pathlib import Path
import hashlib,json,shutil,subprocess,sys
D=Path(__file__).resolve().parent;P=D/'checkpoint';peer=Path(sys.argv[1]);assert not P.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(peer);assert r['status'].startswith('passed') and r.get('unresolved',[])==[]
subprocess.run([sys.executable,str(D/'review_evidence.py')],cwd=D,check=True)
review=read(D/'evidence-review.json');assert review['status']=='passed-mechanical-source-and-closure-review' and review['unresolved']==[]
paths=sorted(p for p in D.rglob('*') if p.is_file() and not p.is_relative_to(P));P.mkdir();origins={}
def copy(p,q):
 q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(p)==sha(q);origins[str(q.relative_to(P))]={'path':str(p),'sha256':sha(p)}
for p in paths:copy(p,P/'evidence'/p.relative_to(D))
copy(peer,P/'reviews/independent-source-review.json')
summary={**review,'package_status':'frozen-private-structural-scalar-exact-optimization-and-matched-finite-benchmarks','all_six_sources_and_artifacts_included':True,'source_review_sha256':sha(peer),'mechanical_review_sha256':sha(D/'evidence-review.json')}
(P/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(P)):sha(p) for p in sorted(P.rglob('*')) if p.is_file()}
m={'status':'frozen-private-native-joint-structural-scalar-checkpoint','files':files,'source_origins':origins,'modules':6,'owned_declarations':145,'owned_theorems':101,'graph_nodes':1652,'selected_routes':51,'actual_imports':2086,'core_empty_axiom_declarations':17,'combined_empty_axiom_definitions':4,'direct_kernel_tests':22,'direct_finite_acceptance_empty_axiom_theorems':2,'original_written':False,'main_written':False,'scope':'General scalar inference exact optimization and same-data finite-adjoint benchmarks; full datum certificate and primitive foundations are separate.'}
(P/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
for p,h in files.items():assert sha(P/p)==h
for p in P.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'path':str(P/'manifest.json'),'sha256':sha(P/'manifest.json'),'files':len(files),'summary_sha256':sha(P/'summary.json')},indent=2))
