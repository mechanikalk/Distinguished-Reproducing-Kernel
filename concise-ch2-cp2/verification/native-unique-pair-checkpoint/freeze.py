from pathlib import Path
from collections import Counter
import hashlib,json,shutil
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not (D/'manifest.json').exists()
expected={'NativeUniquePairCore.lean':'048a5ec0b398ac3931585bc156bf1322ccd848af92b089689998735b837e0a89','NativeUniquePairCore.olean':'df2960c627bca0346b0d9e11a98719584fff36c75a6bbf7170b74d5816a36e14','NativeUniquePairSemantics.lean':'47e4f49fff1573cf20e789dc5f9e7894e982c1ecd2e96580ed73c7f0c80f6aad','NativeUniquePairSemantics.olean':'31231536341409dae2a61989abc84c86d76fe959b22f618382e272c1056a4142'}
for p,h in expected.items():assert sha(D/p)==h
review=N/'ideal/reviews/unique-pair-source-review.json';assert sha(review)=='a344203a204667820de4b26b909d1dc429e538bdaa84c21c5bafa27b4e64176d'
r=read(review);assert r['status']=='passed' and not r['unresolved']
for p,h in r['reviewed_files'].items():assert sha(Path(p))==h,p
(D/'reviews').mkdir(exist_ok=True);shutil.copy2(review,D/'reviews'/review.name)
core=N/'ideal/combined-core-audit';run=read(core/'Audit-1-result.json');assert run['returncode']==0 and run['bound_inputs_unchanged'] and run['inputs_sha256']==sha(core/'inputs.json')
for p,h in read(core/'inputs.json').items():assert sha(Path(p))==h,p
rows=read(core/'owned-axioms.json')['rows'];mine=[r for r in rows if r['module']=='NativeUniquePairCore'];assert len(mine)==52 and all(r['equal'] and r['builtin_axioms']==r['memoized_axioms']==[] for r in mine)
shutil.copytree(core,D/'core-audit',dirs_exist_ok=False)
sem=read(D/'audit/owned-axioms.json');assert sem['owned_count']==54 and sem['status']=='passed'
assert read(D/'audit/routes.json')['status']=='passed' and len(read(D/'audit/routes.json')['routes'])==8
assert read(D/'scope-checks-result.json')['exit_code']==0
for p in ['core-compile-1-result.json','attempt-1/result.json']:
 x=read(D/p);assert x['exit_code']==0 and '-DwarningAsError=true' in x['command']
run=read(D/'audit/Audit-result.json');assert run['exit_code']==0 and run['inputs_sha256']==sha(D/'audit/inputs.json') and run['main130_sources_unchanged']
for p,h in read(D/'audit/inputs.json')['files'].items():assert sha(R/p)==h,p
summary={'status':'passed-private-generic-unique-pair-package','core_owned_declarations':52,'core_builtin_memo_axiom_union':[],'semantic_owned_declarations':54,'semantic_owned_theorems':41,'semantic_axiom_distribution':{','.join(k):v for k,v in Counter(tuple(sorted(r['builtin_axioms'])) for r in sem['rows']).items()},'generic_routes_checked':8,'scope_tests':8,'source_sha256':{p:h for p,h in expected.items() if p.endswith('.lean')},'artifact_sha256':{p:h for p,h in expected.items() if p.endswith('.olean')},'scope':'Generic encoded guarded unique-pair problems: all listed scalar parameters, actual term-valued nonzero/equality premises, explicit witnesses and full existential uniqueness. Both coordinate uniqueness proofs use the same full premise/equation context. Exact coefficient lists and scope/capture checks are executable.','limits':['This is the bounded unique-pair grammar, not the whole defining datum Specification.','Guard and equality hypotheses are interpreted as actual propositions; they are not inferred unconditionally.','Unlisted free variables are universally closed by HoldsProblem; the explicit parameter list need not exhaust them.','Core52 AX[] is an exact module-ownership claim. Semantic-generated checkExistence.eq_3/eq_def share a core namespace but retain propext.','Semantic complex field, Mathlib and standard Lean foundations remain. No completeness, primitive coverage, global fixed-point uniqueness or axiom-free mathematics is claimed.'],'independent_source_review_sha256':sha(review),'combined_core_audit_sha256':sha(core/'owned-axioms.json'),'semantic_audit_sha256':sha(D/'audit/owned-axioms.json'),'semantic_routes_sha256':sha(D/'audit/routes.json'),'main_files_written':False,'original_files_written':False}
(D/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
manifest={'status':summary['status'],'source_sha256':summary['source_sha256'],'artifact_sha256':summary['artifact_sha256'],'summary_sha256':sha(D/'summary.json'),'files':{str(p.relative_to(D)):sha(p) for p in D.rglob('*') if p.is_file() and p.name!='manifest.json' and '__pycache__' not in p.parts},'scope':summary['scope'],'main_files_written':False,'original_files_written':False}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'manifest_sha256':sha(D/'manifest.json'),'summary_sha256':sha(D/'summary.json'),'files':len(manifest['files'])}))
