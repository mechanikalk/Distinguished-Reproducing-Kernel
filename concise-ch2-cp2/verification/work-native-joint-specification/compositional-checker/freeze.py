from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;P=D/'checkpoint';A=D/'audit';assert not P.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
peer=D/'reviews/root-source-review.json';assert read(peer)['status']=='source-review-passed'
assert read(peer)['source_cohort_sha256']==sha(D/'source-cohort.json')
for n,row in read(D/'source-cohort.json')['modules'].items():
 assert sha(D/(n+'.lean'))==row['source_sha256'] and sha(D/(n+'.olean'))==row['artifact_sha256'];assert sha(D/row['build']/'result.json')==row['build_result_sha256']
 for p,h in read(D/row['build']/'inputs.json')['files'].items():assert sha(Path(p))==h
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound']
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h
g=read(A/'full-graph.json');nodes={r['name']:r for r in g};assert len(nodes)==len(g)
assert all(set(r['type_references'])|set(r['body_references'])<=set(r['dependencies']) for r in g)
assert all(r['kind'] not in {'axiom','missing'} and all(n in nodes for n in r['dependencies']) for r in g)
rows=read(A/'owned-axioms.json')['rows'];assert len(rows)==45 and all(r['builtin_axioms']==r['memoized_axioms']==[] for r in rows)
assert all(not r['module'].startswith(('Mathlib','Drk')) for r in g)
paths=sorted(p for p in D.rglob('*') if p.is_file() and not p.is_relative_to(P));P.mkdir();origins={}
for p in paths:
 q=P/'evidence'/p.relative_to(D);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(p)==sha(q);origins[str(q.relative_to(P))]={'path':str(p),'sha256':sha(p)}
summary={**read(D/'prototype-summary.json'),'package_status':'frozen-private-generic-compositional-checker-lemmas','source_review_sha256':sha(peer),'all_owned_declaration_closures_empty_axioms':True,'original_prototype_evidence_preserved_at':str(D.parent/'structural-composition')}
(P/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(P)):sha(p) for p in sorted(P.rglob('*')) if p.is_file()}
m={'status':'frozen-private-native-joint-compositional-checker-checkpoint','files':files,'source_origins':origins,'modules':3,'owned_declarations':45,'owned_theorems':33,'graph_nodes':658,'actual_imports':2062,'all_owned_axiom_sets_empty':True,'constructor_lemmas':22,'closing_lemmas':1,'demo_theorems':6,'original_written':False,'main_written':False,'scope':'Generic one-step composition for the unchanged checker; actual whole-datum trace acceptance remains separate.'}
(P/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
for p,h in files.items():assert sha(P/p)==h
for p in P.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'path':str(P/'manifest.json'),'sha256':sha(P/'manifest.json'),'files':len(files),'summary_sha256':sha(P/'summary.json')},indent=2))
