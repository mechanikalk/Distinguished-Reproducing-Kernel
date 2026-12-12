from pathlib import Path
import hashlib, json, re
D=Path(__file__).resolve().parent;Q=D.parents[1];R=Q.parents[1];P=Q/'canonical-preservation';A=Q/'canonical-audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
allowed={'Concise.NativeGeometrySemantics.evalTerm.eq_def','Concise.NativeGeometrySemantics.evalFormula.eq_def'}
files=[];comparisons={};exceptions=[]
for stem,count in [('old-main',4339),('core',379),('codecs',113),('semantics',240),('membership',136)]:
 p=P/(stem+'-comparison.json');x=read(p);rows=x['rows'];assert len(rows)==count
 for r in rows:
  for k in ['raw_type_equal','private_rename_type_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal']:assert r[k] is True,(stem,r['name'],k)
  if stem=='old-main':assert r['raw_body_equal'] and r['owner_matches_branch'] and r['passed']
  elif not r['private_rename_body_equal']:
   assert stem in ['semantics','membership'] and r['name'] in allowed and not r['raw_body_equal'] and not r['passed']
   exceptions.append({'branch':stem,**r})
  else:assert r['passed'],(stem,r)
 result=read(P/(stem+'-result.json'));assert result['exit_code']==(1 if stem in ['semantics','membership'] else 0)
 assert '-DwarningAsError=true' in result['command']
 comparisons[stem]={'rows':count,'private_rename_body_equal':sum(r['private_rename_body_equal'] for r in rows),'raw_body_equal':sum(r['raw_body_equal'] for r in rows),'exit_code':result['exit_code']}
 files += [p,P/(stem+'-result.json'),P/(stem+'-Compare.lean')]
assert len(exceptions)==4 and {r['name'] for r in exceptions}==allowed
# Bind the current canonical proof sources and show that only import module prefixes changed.
cohort=read(Q/'canonical-source-cohort.json');stems=[n.removeprefix('Concise.') for n in cohort['new_modules']]
for r in cohort['new_source_records']:
 prototype=R/r['prototype'];canonical=R/r['source'];assert sha(prototype)==r['prototype_sha256'] and sha(canonical)==r['sha256']
 transformed=re.sub(r'^import ('+'|'.join(stems)+r')$',r'import Concise.\1',prototype.read_text(),flags=re.M)
 assert transformed==canonical.read_text(),r['module']
build=read(Q/'canonical-build/result.json');assert build['all130sources_and_main119sources_unchanged'] and build['source_cohort_sha256']==sha(Q/'canonical-source-cohort.json')
for r in build['rows']:
 assert r['exit_code']==0 and '-DwarningAsError=true' in r['command']
 assert sha(Q/'canonical-candidate'/r['source'])==r['source_sha256']
 assert sha((Q/'canonical-candidate'/r['source']).with_suffix('.olean'))==r['artifact_sha256']
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_source_artifact_files_unchanged'] and run['main119_sources_unchanged']
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
for name,digest in read(A/'inputs.json')['files'].items():assert sha(R/name)==digest,name
current={r['name']:r for r in read(A/'owned-axioms.json')['rows']}
old_axes=[]
for p in [Q/'semantics/audit/owned-axioms.json',Q/'membership-audit/owned-axioms.json']:
 rows={r['name']:r for r in read(p)['rows']}
 for name in allowed:
  a,b=rows[name],current[name]
  assert a['equal'] and b['equal'] and sorted(a['builtin_axioms'])==sorted(a['memoized_axioms'])==sorted(b['builtin_axioms'])==sorted(b['memoized_axioms'])==['Classical.choice','Quot.sound','propext']
  old_axes.append({'prototype':str(p.relative_to(Q)),'name':name,'old_owner':a['module'],'canonical_owner':b['module'],'axioms':sorted(b['builtin_axioms'])})
 files.append(p)
diagnostic=read(P/'generated-body-diagnostic.json');assert {r['name'] for r in diagnostic}==allowed
refchanges=[]
for r in diagnostic:
 removed=set(r['old_refs'])-set(r['new_refs']);added=set(r['new_refs'])-set(r['old_refs'])
 assert len(removed)==len(added)==1
 assert next(iter(removed)).endswith('.match_1.splitter') and next(iter(added)).startswith('_private.Concise.NativeGeometryInterpretation.0.')
 assert r['old_raw']!=r['new_raw']
 refchanges.append({'name':r['name'],'removed':sorted(removed),'added':sorted(added),'old_raw_sha256':hashlib.sha256(r['old_raw'].encode()).hexdigest(),'new_raw_sha256':hashlib.sha256(r['new_raw'].encode()).hexdigest()})
routes=read(A/'routes.json');assert routes['status']=='passed' and routes['fresh_owned_queries']==853 and routes['enforced_route_count']==51 and routes['diagnostic_route_count']==2
failed=read(P/'semantics-generated-result.json');assert failed['exit_code']==1
files += [Q/'canonical-source-cohort.json',Q/'canonical-build/result.json',A/'Audit-result.json',A/'inputs.json',A/'owned-axioms.json',A/'routes.json',A/'full-route-specs.json',A/'module-exclusions.json',P/'generated-body-diagnostic.json',P/'generated-body-diagnostic-result.json',P/'semantics-Generated.lean',P/'semantics-generated-result.json',P/'generated-inputs.json',Path(__file__)]
result={'status':'passed','unresolved':[],'approved_scope':'Exactly two NEW compiler-generated eq_def proof bodies may be canonical re-elaborations. This is not raw body equality, alpha-only equality, pure private renaming, or a body-equivalence proof. No old declaration body exception is allowed.',
 'names':sorted(allowed),'comparison_summary':comparisons,'exception_branch_rows':exceptions,'unique_new_body_exceptions':2,'other_new_variant_rows_preserved':864,'old_raw_body_preserved':4339,'axiom_comparisons':old_axes,'exact_direct_reference_changes':refchanges,
 'reasoning':['All eleven canonical sources equal the corresponding reviewed prototype source after only import-prefix relocation; no mathematical proposition or handwritten proof changed.','Every exception preserves its exact statement, universe parameters, theorem kind and declaration metadata. The canonical proof was checked in the strict build and freshly audited with the same builtin/memo standard-three axiom set.','The raw body diagnostic shows hygienic binder module paths and a different generated private splitter selection. The direct reference set changes by exactly one corresponding splitter per theorem. All other direct references are unchanged.','The actual canonical full imported audit enforces all owned supplier exclusions and all51 ordinary routes, retaining exactly two original-history context diagnostics.','The stronger generated structural comparison failed and is preserved as failed. No equality of the replacement splitter bodies or transformed eq_def bodies is inferred from that failed attempt.','These are two new generated helper implementations, not changes to any old4339 declaration, and are accepted as independently checked proofs of the unchanged statements.'],
 'reviewed_files':{str(p.relative_to(Q)):sha(p) for p in files},'original_or_main_files_written':False}
out=D/'generated-helper-reelaboration-review.json';out.write_text(json.dumps(result,indent=2)+'\n');print(str(out));print(sha(out))
