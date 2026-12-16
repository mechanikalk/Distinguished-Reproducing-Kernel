"""Freeze the complete reviewed15-module private prototype, never main."""
from pathlib import Path
from collections import Counter
import hashlib,json,shutil
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];O=Y/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());dump=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
assert not O.exists(),'Never replace a frozen checkpoint'
cohort_path=Y/'prototype-source-cohort-v2.json';assert sha(cohort_path)=='af2f453b943e7480c15a729ff08ecf5dff79f99a309c1b2b29c502614524c64b'
c=read(cohort_path);run=read(D/'Audit-result.json');ax=read(D/'owned-axioms.json');routes=read(D/'routes.json')
assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['inputs_sha256']==sha(D/'inputs.json')
for rel,h in read(D/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
assert ax['status']==routes['status']=='passed' and ax['owned_count']==routes['owned_count']==409
assert (routes['core_owned_count'],routes['core_theorems'],routes['all_owned_exclusion_count'],routes['diagnostic_owned_count'],routes['route_count'],routes['ordinary_route_count'],routes['diagnostic_route_count'],routes['source_header_count'])==(192,41,409,40,67,35,32,187)
reviews={'full-auditor-independent-review.json':'b070c79724c250df2bfa1b137010e30195f1a02e45d5f55eb2e8dbe18047968e','combined-direction-independent-review.json':'be0e2f09e20a5eee0af3e904eb8258768ff849b6677d160d3bce4de45d49bc6e'}
for rel,h in reviews.items():
 p=Y/'mapping-policy'/rel
 expected={'full-auditor-independent-review.json':'passed-independent-full-auditor-review','combined-direction-independent-review.json':'passed-final-direction-policy-review'}[rel]
 assert sha(p)==h and read(p)['status']==expected and read(p)['unresolved']==[]
old=read(D/'attempt-2-generated-injectivity-axiom/full-graph.json');new=read(D/'full-graph.json');oldby={r['name']:r for r in old};newby={r['name']:r for r in new}
retired=['Concise.NativeEqualityProblemCore.Problem.mk.inj','Concise.NativeEqualityProblemCore.Problem.mk.injEq']
assert sorted(oldby.keys()-newby.keys())==retired and not newby.keys()-oldby.keys()
assert all(oldby[n]==r for n,r in newby.items())
incoming={n:[r['name'] for r in old if n in r['dependencies']] for n in retired}
outside_incoming={n:[r for r in rs if r not in retired] for n,rs in incoming.items()};assert not any(outside_incoming.values())
oldcohort=read(Y/'prototype-source-cohort.json');oldsrc={r['module']:r['source_sha256'] for r in oldcohort['modules']}
assert {r['module'] for r in c['modules'] if r['source_sha256']!=oldsrc[r['module']]}=={'NativeEqualityProblemCore'}
old_source=(D/'attempt-2-generated-injectivity-axiom/prototype/NativeEqualityProblemCore.lean').read_text();current_source=(R/next(r['source'] for r in c['modules'] if r['module']=='NativeEqualityProblemCore')).read_text()
assert current_source.replace('set_option genInjectivity false\n','',1).replace('set_option backward.match.sparseCases false\n','',1)==old_source
origins={};O.mkdir()
for row in c['modules']:
 for field,hfield,suffix in [('source','source_sha256','.lean'),('artifact','artifact_sha256','.olean')]:
  p=R/row[field];assert sha(p)==row[hfield]
  dest=O/'candidate'/(row['module']+suffix);dest.parent.mkdir(exist_ok=True);shutil.copyfile(p,dest);assert sha(dest)==row[hfield]
  origins[str(dest.relative_to(O))]=row[field]
# Preserve all experimental builds, diagnostics and review evidence. The earlier
# working frame manifest is superseded by its byte-exact historical frame package.
for p in sorted(Y.rglob('*')):
 if not p.is_file() or p.is_relative_to(O) or '__pycache__' in p.parts:continue
 rel=p.relative_to(Y)
 if str(rel)=='frame/manifest.json':dest=O/'evidence/superseded-working-manifests/frame-manifest.json'
 else:dest=O/'evidence'/rel
 dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dest);assert sha(dest)==sha(p)
 origins[str(dest.relative_to(O))]=str(p.relative_to(R))
retirement={'status':'passed','retired_generated_declarations':retired,'old_incoming_references':incoming,'outside_retired_set_incoming_references':outside_incoming,'source_change':'Exactly two generator options added before the Problem structure; mathematical fields and all proof sources unchanged.','full_graph_survivor_rows_exact':len(new),'new_graph_rows':0,'scope':'Direct compiled type/body/constructor reference rows are exact for survivors. This is not a full Expr-body comparison. The problematic generated injEq proof depended on propext; both unused injectivity theorems were suppressed, not relabeled AX[].'}
dump(O/'retirement.json',retirement)
module_counts={m:{'owned_declarations':sum(r['module']==m for r in ax['rows']),'owned_theorems':sum(r['module']==m and r['kind']=='theorem' for r in ax['rows']),'axiom_union':sorted({a for r in ax['rows'] if r['module']==m for a in r['builtin_axioms']})} for m in sorted({r['module'] for r in ax['rows']})}
summary={'status':'passed-private-native-kernel-return-checkpoint','main_integrated':False,'source_modules':15,'core_modules':c['core_modules'],'owned_declarations':409,'owned_theorems':226,'core_owned_declarations':192,'core_owned_theorems':41,'core_axiom_union':[],
 'axiom_distribution':{'empty':292,'propext_only':4,'standard_three':113},'full_imported_graph_nodes':21548,'all_owned_direction_gates':409,'context_bearing_owned_declarations':40,'selected_routes':67,'ordinary_selected_routes':35,'diagnostic_selected_routes':32,'source_headers_checked':187,'configured_historical_supplier_modules':10,'actually_imported_historical_supplier_modules':8,'historical_theorem_suppliers_monitored':233,'old_frame_theorems_monitored':16,
 'cohort_sha256':sha(cohort_path),'strict_audit_result_sha256':sha(D/'Audit-result.json'),'owned_axioms_sha256':sha(D/'owned-axioms.json'),'route_report_sha256':sha(D/'routes.json'),'independent_reviews':reviews,'module_counts':module_counts,
 'retired_generated_declarations':retired,'retirement_evidence_sha256':sha(O/'retirement.json'),
 'preserved_failures':['Inherited List.get?Internal sparse-case propext in initial codec audit','Interrupted full audit with mismatched frozen/work import-path bindings','Generated Problem.mk.injEq propext in full-core audit','Stronger historical-supplier absence proposal contradicted by scalar/basis context paths','Two direct premise references carried through compiler-generated simp auxiliaries','Bounded selected-route cross-target fixed-exclusion helper gap, corrected without changing passing graph'],
 'meaning':'Both whole kernel statements are complete quantified native equality Problems. The actual-frame statement uses only unit phase and unit direction and the existing tangentGenerator with its calculated companion; no separate matrix-unitarity premise is supplied. Arbitrary accepted-code semantics reaches the generic checker. Exact codes and full statements are carried through actual scalar-section packets and reproductive history.',
 'boundary':'Generic accepted_sound has no old monitored theorem suppliers or fixed target certificate. Pure frame full_of_accepted retains only the numeric companion index helper. Some member/source type endpoints retain exact scalar-section and reproductive-basis support; admission, existence and history retain old frame/unitarity/kernel-return context laws. These are explicit measured diagnostics, not claims of global elimination. Total complex inversion includes singular points but asserts no analytic extension at poles. Complex scalar, field, norm, section and Lean/logical foundations and remaining full Specification clauses are still open.',
 'main_files_written':False,'original_files_written':False,'goal_status':'active'}
dump(O/'summary.json',summary)
files={str(p.relative_to(O)):sha(p) for p in sorted(O.rglob('*')) if p.is_file()}
manifest={'status':summary['status'],'summary_sha256':sha(O/'summary.json'),'complete15_sources_and_artifacts_included':True,'source_modules':15,'new_owned_declarations':409,'core_owned_declarations_empty_axioms':192,'selected_routes':67,'ordinary_routes':35,'diagnostic_routes':32,'all_owned_gates':409,'context_bearing_owners':40,'source_cohort_sha256':sha(cohort_path),'files':files,'file_count':len(files),'source_origins':origins,'main_files_written':False,'original_files_written':False,'goal_status':'active'}
dump(O/'manifest.json',manifest)
print(json.dumps({'manifest':str(O/'manifest.json'),'manifest_sha256':sha(O/'manifest.json'),'summary_sha256':sha(O/'summary.json'),'files':len(files),'source_modules':15,'owned':409,'core_owned':192,'routes':67,'ordinary':35,'diagnostic':32,'context_owners':40},indent=2))
