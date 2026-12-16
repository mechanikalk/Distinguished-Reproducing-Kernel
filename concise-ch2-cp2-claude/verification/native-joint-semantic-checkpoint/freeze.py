"""Freeze complete ordinary semantic source/artifact/audit evidence, never main."""
from pathlib import Path
import hashlib,json,shutil,sys
J=Path(__file__).resolve().parent.parent;R=J.parents[1];D=J/'semantic-checkpoint';A=J/'semantic-audit-v2';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
peer=Path(sys.argv[1]);review=read(peer);assert review['status'].startswith('passed') and review.get('unresolved',[])==[]
assert read(A/'result.json')['status']=='passed' and read(A/'result.json')['exit_code']==0
assert read(A/'routes.json')['status']=='passed';owned=read(A/'owned-axioms.json');assert owned['owned_count']==95
for row in owned['rows']:assert row['equal'] and row['builtin_axioms']==row['memoized_axioms']
source_review=read(J/'semantic-review/source-fidelity-review.json')
for rel,h in source_review['source_build_pins'].items():assert sha(J/rel)==h,rel
assert read(J/'semantic-audit/result.json')['exit_code']!=0
before=(J/'semantic-audit/Audit.lean').read_text();after=(A/'Audit.lean').read_text()
assert before.replace(str(J/'semantic-audit'),str(A)).replace('fun (n, info) => do','fun (n, _) => do')==after
D.mkdir();origins={}
def copy(p,rel):
 q=D/rel;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(q)==sha(p);origins[str(rel)]={'path':str(p),'sha256':sha(p)}
for stem in ['rows/NativeSectionRows','model/NativeJointSourceModel','model/NativeJointRelationModel','proof/NativeJointExternalAssembly']:
 for ext in ['.lean','.olean']:copy(J/(stem+ext),Path('sources')/(stem+ext))
for branch in ['rows/rows-build-3','model/model-build-2','model/relation-build-4','proof/assembly-build-1']:
 for p in (J/branch).iterdir():
  if p.is_file():copy(p,Path('builds')/branch/p.name)
for directory,label in [(A,'audit'),(J/'semantic-audit','historical-unused-binder-helper-failure')]:
 for p in directory.iterdir():
  if p.is_file():copy(p,Path('evidence')/label/p.name)
copy(J/'semantic-review/source-fidelity-review.json',Path('reviews/source-fidelity-review.json'));copy(peer,Path('reviews/auditor-policy-independent-review.json'));copy(Path(__file__),Path('freeze.py'))
H=R/'verification/work-native-finite-expansions/checkpoint/evidence/audit'
for name in ['Helpers.lean','Helpers.log','Helpers-result.json']:
 copy(H/name,Path('evidence/context-helper-prints')/name)
S=R/'Drk/Papers/NoFreeParameters/ReproductiveSpecificationSymmetry.lean';copy(S,Path('reference/ReproductiveSpecificationSymmetry.lean'))
from collections import Counter
routes=read(A/'routes.json');summary={'status':'passed-private-ordinary-joint-semantic-checkpoint','modules':4,'owned_declarations':95,'owned_theorems':sum(r['kind']=='theorem' for r in owned['rows']),'axiom_distribution':dict(Counter(','.join(r['builtin_axioms']) or '[]' for r in owned['rows'])),'full_graph_nodes':17616,'selected_routes':22,'ordinary_routes':16,'contextual_routes':6,'all_fixed_providers_absent':True,'old_target_laws_absent':routes['old_target_laws_absent'],'source_fidelity':True,'scope':'Exact ordinary raw-state/source Specification fidelity and arbitrary accepted-clause external assembly; not yet a checked native joint proof/member or empty-axiom semantics. Complex, section, function and Lean foundations remain explicit. External assembly retains substantive expansion_nonempty plus three definition-context helpers; other five contextual roots retain only Specification numeric index helper.','historical_failure':'First audit helper was kernel/AX complete but strict-rejected for unused info binder; exact failed run and graph preserved. No proof-source failure or semantic axiom change.'}
(D/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(D)):sha(p) for p in sorted(D.rglob('*')) if p.is_file() and p!=D/'manifest.json'}
manifest={'status':'frozen-private-ordinary-joint-semantic-checkpoint','files':files,'source_origins':origins,'scope':summary['scope'],'main_written':False,'original_written':False}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p in D.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'path':str(D/'manifest.json'),'sha256':sha(D/'manifest.json'),'files':len(files),'summary_sha256':sha(D/'summary.json')},indent=2))
