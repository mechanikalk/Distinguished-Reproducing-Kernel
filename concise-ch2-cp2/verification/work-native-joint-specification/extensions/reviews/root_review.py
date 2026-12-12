"""Independent source-review record and replay of fresh six-module audit data."""
from pathlib import Path
from collections import Counter
import json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
E=R/'verification/work-native-joint-specification/extensions';D=E/'audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
cohort=read(E/'source-cohort.json')
assert sha(E/'source-cohort.json')=='e59705a9fb2c1eed08785ce1089ff3e589d1537094c4a5cb600a9f0dd86c4106'
for row in cohort['modules'].values():
 for p,k in [('source','source_sha256'),('artifact','artifact_sha256'),('strict_result','strict_result_sha256')]:
  assert sha(Path(row[p]))==row[k]
 b=read(Path(row['strict_result']))
 assert b['exit_code']==0 and b['inputs_sha256']==row['inputs_sha256']
run=read(D/'result.json')
assert run['exit_code']==0 and run['status']=='passed' and run['bound_files_unchanged']
assert run['original_sources_artifacts_unchanged'] and run['all_imported_primary_artifacts_bound']
assert run['mathlib_or_drk_modules']==[] and '-DwarningAsError=true' in run['command']
assert sha(D/'inputs.json')==run['inputs_sha256']
inputs=read(D/'inputs.json')
assert all(sha(Path(p))==h for p,h in inputs['files'].items())
rows=read(D/'full-graph.json');graph={x['name']:x for x in rows}
assert len(graph)==len(rows)==1050
axrows=read(D/'owned-axioms.json')['rows'];owners={x['name']:x for x in axrows}
assert len(owners)==381 and set(owners)==set(read(D/'compiled-inventory.json'))
assert {x['module'] for x in axrows}==set(cohort['modules'])
edges={n:set(x['dependencies']+x['type_references']+x['body_references']) for n,x in graph.items()}
assert all(v<=graph.keys() for v in edges.values())
assert not any(x['kind']=='missing' or x['module'].startswith(('Mathlib','Drk')) for x in rows)
axioms={n for n,x in graph.items() if x['kind']=='axiom'}
assert axioms=={'propext','Quot.sound'}
forbidden={'NativeJointSentence','NativeJointBooleanCountermodel','NativeJointScalarReflectionCore',
 'NativeJointScalarReflectionSemantics','NativeJointProofChecker','NativeJointProofCodecs'}
gates=read(D/'all-owned-route-gates.json');assert set(gates)==set(owners)
closures={}
for n,r in owners.items():
 seen=set();pending=[n]
 while pending:
  k=pending.pop()
  if k in seen:continue
  seen.add(k);pending.extend(edges[k])
 closures[n]=seen
 assert not any(graph[k]['module'] in forbidden for k in seen)
 assert not {'Classical.choice','sorryAx'}&seen
 # Lean Name.lt and Python lexical ordering differ; the audited sets must match.
 assert sorted(axioms&seen)==sorted(r['builtin_axioms'])==sorted(r['memoized_axioms'])==sorted(gates[n]['axioms'])
 assert len(seen)==gates[n]['full_dependency_count'] and r['equal']
specs=read(D/'route-specs.json');actual=read(D/'routes.json')
assert len(specs)==40 and specs.keys()==actual.keys()
for n,s in specs.items():
 assert set(s['required'])<=closures[n] and set(s['direct_body'])<=set(graph[n]['body_references'])
 assert actual[n]['required_present']==s['required'] and actual[n]['direct_body_present']==s['direct_body']
 assert not s['empty_axioms_required'] or not axioms&closures[n]
dist=dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in axrows))
assert dist=={'[]':370,'Quot.sound,propext':11}
review={'status':'passed','unresolved':[],
 'source_cohort_sha256':sha(E/'source-cohort.json'),'fresh_run_sha256':sha(D/'result.json'),
 'owned_gates_independently_replayed':381,'selected_routes_independently_replayed':40,
 'axiom_distribution':dist,'input_files_rehashed':len(inputs['files']),
 'reviewed_files':{str(p.relative_to(R)):sha(p) for p in [
  *[Path(x['source']) for x in cohort['modules'].values()],D/'Audit.lean',D/'check_routes.py',
  D/'full-graph.json',D/'owned-axioms.json',D/'route-specs.json',D/'routes.json',E/'source-cohort.json']},
 'source_findings':[
  'All22 logical rules preserve exact binder/context/freshness handling; rule leaves check the actual inferred typed conclusion.',
  'Soundness of the supplied inference procedure is an explicit quantified RuleSound premise; the unsound fixture is not used as a sound supplier.',
  'Every eight-form computation payload is elaborated in the appropriate binder context and mapped to its precise formula.',
  'List induction uses tail at binder0,head at binder1 and shifts every original variable twice; generic substitution semantics justify the case premises.',
  'All eight concrete computation rules have model-uniform validity proofs, including empty Index; no scalar law or geometric target is supplied.',
  'Collector uses exact source-module ownership and fresh builtin/memo AX for every381 declarations. Independent graph traversal includes actual TYPE/BODY edges including quotient primitives.',
  'All40 selected route obligations and all381 full AX closures replay independently; no target/fixed scalar supplier,Mathlib,Drk,Choice or sorryAx found.'],
 'scope':'Independent root source and auditor-policy review plus replay of preserved fresh graph/axiom data. No duplicate Lean sweep; no main integration or full joint proof claimed.',
 'review_helper_sha256':sha(Path(__file__)),
 'prior_review_harness_failure':'Initial read-only stdin replay compared Python sorted axiom names with Lean Name.lt order and stopped at its first nonempty set. Actual lists contain exactly propext and Quot.sound; this helper compares all three sorted lists. No source, audit data or policy changed.'}
out=E/'reviews/root-independent-review.json';assert not out.exists()
out.write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':'passed','sha256':sha(out),'gates':381,'routes':40}))
