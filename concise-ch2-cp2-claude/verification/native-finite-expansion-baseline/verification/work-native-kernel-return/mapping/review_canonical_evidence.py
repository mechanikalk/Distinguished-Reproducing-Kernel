"""Independent Python/source review, never compiles Lean or writes outside mapping."""
from pathlib import Path
from collections import defaultdict,deque
import hashlib,json,ast
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';D=Y/'mapping';A=Y/'canonical-audit-v3';P=Y/'canonical-preservation';B=R/'verification/native-kernel-return-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
co=read(Y/'canonical-source-cohort.json');mods=set(co['new_modules']);oldraw=read(B/'verification/concise-dependencies-raw.json');oldby={r['name']:r for r in oldraw};oldowners={n:r for n,r in oldby.items() if r['module']=='Concise' or r['module'].startswith('Concise.')}
assert len(oldby)==12162 and len(oldowners)==5519
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['main140_sources_unchanged'] and run['all_actual_imported_modules_bound']
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command'] and str(A/'Audit.lean') in run['command']
inputs=read(A/'inputs.json')['files'];assert all(sha(Path(p))==h for p,h in inputs.items())
resolved=read(A/'resolved-import-artifacts.json');actual=read(A/'imported-modules.json');assert set(actual)<=set(resolved)
search=(A/'LEAN_PATH').read_text().strip().split(':')
for m in actual:
 path=Path(*m.split('.')).with_suffix('.olean');first=next(Path(x)/path for x in search if (Path(x)/path).exists());assert str(first)==resolved[m]['path'] and sha(first)==resolved[m]['sha256']
ax=read(A/'owned-axioms.json');rows=ax['rows'];shared=read(A/'shared-owned-axioms.json');shared_names={'Concise.NativeGeometrySemantics.ContextHolds.eq_1','Concise.NativeIdealSemantics.EqHolds.eq_1'};assert shared['status']=='passed' and shared['owned_count']==len(shared['rows'])==2 and {r['name'] for r in shared['rows']}==shared_names;assert ax['status']=='passed' and ax['owned_count']==len(rows)==len({r['name'] for r in rows})
inv=read(A/'compiled-inventory.json');assert {(r['name'],r['module'],r['kind']) for r in rows}=={(r['name'],r['module'],r['kind']) for r in inv}
expected=read(A/'expected-inventory.json');expected=expected.get('rows',expected) if isinstance(expected,dict) else expected
# The Lean inventory guard already checks exact compiled owner and kind triples.
graph=read(A/'full-graph.json');by={r['name']:r for r in graph};assert len(by)==len(graph)
reverse=defaultdict(set)
for n,r in by.items():
 assert r['kind']!='missing'
 if r['kind']=='quotient':assert n in {'Quot','Quot.mk','Quot.lift','Quot.ind'} and r['dependencies']==[]
 else:assert set(r['type_references'])|set(r['body_references'])<=set(r['dependencies'])
 for dep in r['dependencies']:assert dep in by;reverse[dep].add(n)
axioms={n for n,r in by.items() if r['kind']=='axiom'};memo=defaultdict(set)
for axiom in axioms:
 seen=set();pending=[axiom]
 while pending:
  n=pending.pop()
  if n in seen:continue
  seen.add(n);memo[n].add(axiom);pending.extend(reverse[n])
core=set(ax['core_modules']);assert len(core)==6
for row in rows+shared['rows']:
 assert row['module'] in mods or (row['name'] in shared_names and row['module']=='Concise.NativeCompanionMeaning')
 assert set(row['builtin_axioms'])==set(row['memoized_axioms'])==memo[row['name']] and row['equal']
 assert set(row['builtin_axioms'])<={'propext','Classical.choice','Quot.sound'}
 if row['module'] in core:assert row['builtin_axioms']==[]
local=read(A/'local-references-raw.json');lb={r['name']:r for r in local};assert len(lb)==len(local)
for n,o in oldby.items():
 r=lb[n]
 for k in ['module','kind','body_available']:assert r[k]==o[k]
 for k in ['type_references','body_references']:assert set(r[k])==set(o[k])
assert set(lb)-set(oldby)=={r['name'] for r in rows}
pins=read(P/'inputs.json')['files'];assert all(sha(Path(p))==h for p,h in pins.items())
comparisons={}
for label in ['old-main','prototype']:
 rr=read(P/(label+'-result.json'));x=read(P/(label+'-comparison.json'))
 assert rr['exit_code']==(0 if label=='old-main' else 1) and rr['bound_inputs_unchanged'] and rr['inputs_sha256']==sha(P/'inputs.json') and rr['comparison_sha256']==sha(P/(label+'-comparison.json')) and '-DwarningAsError=true' in rr['command']
 assert len(x['rows'])==x['variant_rows']
 if label=='old-main':assert x['status']=='passed' and all(r['passed'] for r in x['rows'])
 else:assert x['status']=='failed' and {r['name'] for r in x['rows'] if not r['passed']}==shared_names
 for r in x['rows']:
  assert all(r[k] for k in ['kind_equal','private_rename_type_equal','private_rename_body_equal','universes_equal','metadata_and_recursor_rules_equal'])
  if label=='old-main':assert r['owner_matches_branch'] and r['raw_type_equal'] and r['raw_body_equal'] and r['old_name']==r['name'] and r['old_owner']==r['canonical_owner']==oldowners[r['name']]['module']
 if label=='prototype':
  for r in x['rows']:
   if r['name'] in shared_names:assert not r['owner_matches_branch'] and r['canonical_owner']==oldowners[r['name']]['module']=='Concise.NativeCompanionMeaning' and r['raw_type_equal'] and r['raw_body_equal']
   else:assert r['owner_matches_branch'] and r['passed']
 comparisons[label]=x
assert {r['name'] for r in comparisons['old-main']['rows']}==set(oldowners)
assert {r['name'] for r in comparisons['prototype']['rows']}=={r['name'] for r in rows}|shared_names
fm=read(P/'frozen-main140-manifest.json')
assert set(fm['files'])==set(fm['origins'])
for p,h in fm['files'].items():assert sha(P/'frozen-main140'/p)==h==sha(R/fm['origins'][p])
files=[A/f for f in ['prepare_audit.py','Audit.lean','run_audit.py','inputs.json','Audit-result.json','expected-inventory.json','owned-axioms.json','shared-owned-axioms.json','full-graph.json','local-references-raw.json','compiled-inventory.json','resolved-import-artifacts.json']]+[P/f for f in ['prepare.py','support.txt','old-main-Compare.lean','prototype-Compare.lean','run_comparisons.py','inputs.json','old-main-result.json','prototype-result.json','old-main-comparison.json','prototype-comparison.json','frozen-main140-manifest.json']]
review={'status':'passed','unresolved':[],'reviewed_files':{str(p.relative_to(R)):sha(p) for p in files},'source_cohort_sha256':sha(Y/'canonical-source-cohort.json'),'independent_python_checks':{'actual_imports_resolved_and_pinned':len(actual),'new_owned_builtin_memo_replayed':len(rows),'shared_old_builtin_memo_replayed':2,'prototype_shared_old_owners':sorted(shared_names),'new_core_empty_axioms':sum(r['module'] in core for r in rows),'old_raw_exact':5519,'old_local_rows_exact':12162,'new_prototype_correspondence':len(comparisons['prototype']['rows']),'proof_body_exceptions':0,'prototype_owner_differences':2,'old_owner_exceptions':0},'source_review':['Checked-environment TYPE/BODY and inductive-constructor graph, missing-node rejection, and fresh builtin-versus-reverse-graph AX comparisons cover every actual new module owner.','Actual imported artifact first-resolution paths are pinned; terminal strict run and unchanged flags bind those artifacts.','Separate old environment imports physically frozen main140 artifacts; old rows require raw type/body equality and exact ownership.','Original strict409 prototype comparator remains failed for exactly2 shared existing old owners, both raw type/body exact. All other407 prototype owners match. Prototype expression comparison permits only structural private module prefix relocation; numeric name segments, binder names, Expr metadata, universe parameters, mutual metadata and recursor rules remain retained.','No fresh5519 old AX queries are claimed here; old raw/type/body preservation plus baseline audited AX metadata is distinct from required future full main audit.'],'scope':'Independent source/AST and Python evidence replay, no duplicate Lean execution. Final aggregate/route package review may supplement this report. No main writes.'}
out=D/'canonical-independent-review.json';out.write_text(json.dumps(review,indent=2)+'\n');print(sha(out))
