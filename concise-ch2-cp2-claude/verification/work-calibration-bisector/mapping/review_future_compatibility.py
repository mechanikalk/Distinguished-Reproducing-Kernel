"""Read-only evidence review of the separately frozen future compatibility proof."""
from pathlib import Path
from collections import Counter
import ast,hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
D=Path(__file__).resolve().parent
P=R/'verification/work-calibration-bisector/future-concise-compatibility'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
expected='693ecf703244abad2c134819c113fc0ad726283ac51227613fe10012202db6c7'
assert sha(P/'manifest.json')==expected
manifest=read(P/'manifest.json')
assert manifest['status']=='passed-future-only'
assert all(sha(P/n)==h for n,h in manifest['files'].items())
inputs=read(P/'inputs.json')
assert sha(P/'baseline.lean')==sha(R/'Concise/ConstructiveCompleteness.lean')==manifest['baseline_source_sha256']==inputs['baseline_source_sha256']
assert sha(P/'Concise/ConstructiveCompleteness.lean')==manifest['candidate_source_sha256']
assert sha(P/'Concise/SolutionMembership.lean')==sha(R/'Concise/SolutionMembership.lean')
oldsource=(P/'baseline.lean').read_text();newsource=(P/'Concise/ConstructiveCompleteness.lean').read_text()
start='theorem traceSupported_derivation'
stop='/-- Exact old recognized language and hypotheses'
assert oldsource[:oldsource.index(start)]==newsource[:newsource.index(start)]
assert oldsource[oldsource.index(stop):]==newsource[newsource.index(stop):]
assert oldsource[oldsource.index(start):].split(':=',1)[0].rstrip()==newsource[newsource.index(start):].split(':=',1)[0].rstrip()
assert len(re.findall(r'^theorem ',newsource,re.M))==4
assert not re.search(r'\b(sorry|axiom|admit|unsafe)\b',re.sub(r'/\-.*?\-/', '', newsource, flags=re.S))
assert 'ScopeCompletenessLegacy.complete_with_legacy_inputs φ hclosed\n    (ConstructiveScope.traceSupported_legacy φ ▸\n      (ConstructiveScope.recognized_legacy φ).2 hs) ρ htrue' in newsource
canonical=R/'verification/constructive-scope-completeness-checkpoint'
assert sha(canonical/'manifest.json')==manifest['canonical_manifest_sha256']==inputs['canonical_manifest_sha256']
cm=read(canonical/'manifest.json')
assert sha(P/'Concise/ConstructiveScopeCompleteness.olean')==cm['files']['Concise/ConstructiveScopeCompleteness.olean']
replaced=R/'verification/constructive-completeness-scope-route-checkpoint'
assert sha(replaced/'manifest.json')==manifest['replacement_manifest_sha256']==inputs['replacement_manifest_sha256']
unchanged={p:h for p,h in inputs['copied_concise_artifacts'].items() if p not in {'Concise/ConstructiveCompleteness.olean','Concise/SolutionMembership.olean'}}
assert len(unchanged)==105 and all(sha(P/p)==h for p,h in unchanged.items())
assert all(read(p)['returncode']==0 for p in P.rglob('*-result.json'))
assert all('-DwarningAsError=true' in read(p)['command'] for p in P.rglob('*-result.json'))
preflight=read(P/'main-preflight.json');by={r['name']:r for r in preflight}
assert len(by)==len(preflight)==10898 and len({r['module'] for r in preflight})==322
assert sha(P/'main-preflight.json')==inputs['preflight_sha256']
assert not ({n for row in preflight for k in ['type_references','body_references'] for n in row[k]}-by.keys())
module='Concise.ConstructiveCompleteness';changed=module+'.traceSupported_derivation'
kept={module+'.'+n for n in ['infer_closed_of_values','children_from_derivations','traceSupported_derivation','traceSupported_complete']}
oldowners={n for n,r in by.items() if r['module']==module}
retired=oldowners-kept
assert len(oldowners)==10 and len(retired)==6 and sorted(retired)==manifest['retired_generated_names']
incoming={n:[] for n in sorted(retired)}
for row in preflight:
 for kind in ['type_references','body_references']:
  for target in retired.intersection(row[kind]):
   incoming[target].append({'name':row['name'],'module':row['module'],'edge_kind':kind})
assert all(edges==[{'name':changed,'module':module,'edge_kind':'body_references'}] for edges in incoming.values())
retired_report=read(P/'retired-use.json')
assert retired_report['all_incoming_edges']==incoming and retired_report['outside_replaced_derivation_or_retired_auxiliaries']==[]
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert len(current)==111 and current==retired_report['main_source_cohort_sha256']==read(R/'verification/work-calibration-bisector/application-result.json')['source_sha256']
preservation=read(P/'preservation.json');rows={r['name']:r for r in preservation['rows']}
consumers={n for n,r in by.items() if r['module']=='Concise.SolutionMembership'}
assert len(consumers)==18 and len(rows)==len(preservation['rows'])==22 and set(rows)==kept|consumers
assert preservation['status']=='passed' and sorted(preservation['retired_owners'])==sorted(retired)
for n,row in rows.items():
 assert all(row[k] for k in ['raw_type_equal','universes_equal','kind_equal','metadata_equal'])
 assert row['intentional_body_change']==(n==changed) and row['normalized_body_equal']==(n!=changed)
owned=read(P/'owned-audit.json');reverse=read(P/'reverse-import/owned-audit.json')
assert owned==reverse and owned['status']=='passed' and owned['all_builtin_memo_equal'] and owned['all_original_axiom_sets_preserved']
assert len(owned['rows'])==owned['owned_count']==22
actual={row['name']:row for row in owned['rows']}
assert set(actual)==set(rows)
baseline=read(R/'verification/calibration-bisector-baseline/verification/concise-dependencies-raw.json')
oldraw={r['name']:r for r in baseline}
for n,row in actual.items():
 assert sorted(row['axioms'])==sorted(oldraw[n]['axioms']) and row['kind']==oldraw[n]['kind'] and row['module']==oldraw[n]['module']
assert actual[module+'.infer_closed_of_values']['axioms']==actual[module+'.children_from_derivations']['axioms']==[]
assert all(sorted(actual[n]['axioms'])==['Classical.choice','Quot.sound','propext'] for n in [changed,module+'.traceSupported_complete'])
routes=read(P/'routes.json');priorroutes=read(replaced/'routes.json')
assert routes['status']=='passed' and len(routes['routes'])==8 and all(r['passed'] for r in routes['routes'])
assert routes['routes'][:7]==priorroutes['routes']
for row in routes['routes']:
 assert all(x['path'][0]==row['root'] and x['path'][-1]==x['target'] for x in row['required'])
delta=read(P/'future-checker-gate-delta.json')
assert delta['status']=='prepared-future-only-not-applied' and delta['baseline_checker_sha256']==sha(R/'scripts/check_concise.py')
assert delta['existing_gate']==changed
parsed=ast.parse((R/'scripts/check_concise.py').read_text())
literals=[]
for node in ast.walk(parsed):
 if isinstance(node,ast.Dict):
  try: literals.append(ast.literal_eval(node))
  except (ValueError,TypeError,SyntaxError): pass
assert delta['old'] in literals
oldgate,newgate=delta['old'],delta['proposed']
assert len(oldgate['forbidden'])==30 and newgate['forbidden']==oldgate['forbidden']+[module+'.children_from_derivations',module+'.infer_closed_of_values']
assert newgate['direct_body']==['Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs']
assert newgate['required'][:2]==['Concise.ConstructiveScope.children_from_derivations','Concise.ConstructiveScope.infer_closed_of_values']
assert newgate['required'][2:8]==oldgate['required'][2:]
assert newgate['forbidden_prefixes']==oldgate['forbidden_prefixes']==[] and newgate['group']==oldgate['group']
assert delta['census_change']=={'module':module,'old':10,'proposed':4,'retire_exact_names':sorted(retired)}
wrapper=read(P/'wrapper-routes.json');assert wrapper['status']=='passed' and len(wrapper['routes'])==1
w=wrapper['routes'][0]
assert w['passed'] and w['root']==changed and w['forbidden_absent']==newgate['forbidden']
assert [r['target'] for r in w['required']]==newgate['required']
assert sha(P/'manifest.json')==expected
review={'status':'passed-independent-future-compatibility-evidence-review','manifest':{'path':str((P/'manifest.json').relative_to(R)),'sha256':expected},
 'review_script_sha256':sha(Path(__file__)),'preserved_artifacts_rehashed':len(manifest['files']),
 'public_statements_preserved':4,'consumer_statements_preserved':18,'other_bodies_preserved':21,
 'retired_generated_names':sorted(retired),'outside_references':[],
 'fresh_reverse_graph':{'declarations':10898,'modules':322,'unresolved':0},
 'new_wrapper_routes':8,'unchanged_prior_routes':7,'old_forbidden_dependencies_retained':30,'new_forbidden_dependencies':2,
 'public_helper_axioms':[],'full_endpoint_axioms':['Classical.choice','Quot.sound','propext'],
 'canonical_scope_artifact_unchanged':True,'unmodified_other_private_artifacts':105,
 'checks':['Exact source prefix/suffix and public derivation header preserved; only derivation body consolidated through existing canonical compatibility theorem.',
 'Imported-environment comparison code checks raw types, universes, kinds and metadata for exact4+18survivors,21other bodies modulo binder names and Expr metadata, and precisely6retirements.',
 'Two import-order builtin/memoized owned audits preserve every surviving kind/axiom set; both public helper proofs remain empty-axiom.',
 'Independently recomputed reverse graph finds each retired name referenced only from replaced derivation; all10898project-local references resolve.',
 'Seven prior canonical/consumer route records remain identical; eighth wrapper route and stricter gate retain30forbiddens, substitute canonical helper requirements, add2duplicate-helper exclusions and require direct canonical call.',
 'All254frozen artifact hashes and strict successful execution records checked; main111source cohort still matches initial application; no main or original edits.'],
 'limitations':['This review executes independent Python artifact/data/graph checks and statically reviews Lean verification sources; it does not rerun Lean compilation.',
 'Future-only package remains unpromoted; adoption requires updated owned census, explicit reviewed gate change and fresh whole-project audit.',
 'Full completeness remains dependent on standard3axioms and inherited statement scope; no global axiomatic-free closure claimed.'],
 'unresolved':[],'main_files_written':False,'original_files_written':False}
out=D/'future-compatibility-independent-review.json';assert not out.exists();out.write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':review['status'],'path':str(out),'sha256':sha(out)},indent=2))
