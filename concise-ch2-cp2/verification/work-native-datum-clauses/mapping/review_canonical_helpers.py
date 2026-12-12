from pathlib import Path
import json,hashlib,collections
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];A=N/'canonical-audit';P=N/'canonical-preservation';B=R/'verification/native-datum-clauses-baseline';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
for area,result in [(A,'Audit-result.json'),(P,'comparison-result.json')]:
 ip=area/'inputs.json';r=read(area/result);assert r['exit_code']==0 and r['inputs_sha256']==sha(ip)
 for p,h in read(ip)['files'].items():assert sha(R/p)==h,p
 if area==A:assert r['bound_source_artifact_files_unchanged'] and r['main130_sources_unchanged'] and '-DwarningAsError=true' in r['command']
 else:
  assert r['bound_sources_artifacts_unchanged'] and len(r['results'])==6
  for x in r['results']:assert x['exit_code']==0 and x['inputs_sha256']==sha(ip) and x['bound_sources_artifacts_unchanged'] and '-DwarningAsError=true' in x['command']
base={r['name']:r for r in read(B/'verification/concise-dependencies-raw.json')};newrows=read(A/'local-references-raw.json');new={r['name']:r for r in newrows};assert len(base)==11835 and len(new)==len(newrows)==12162
for name,row in base.items():
 for k in ['module','kind','body_available']:assert new[name][k]==row[k],(name,k)
 for k in ['type_references','body_references']:assert sorted(new[name][k])==sorted(row[k]),(name,k)
oldowned={n:r for n,r in base.items() if r['module']=='Concise' or r['module'].startswith('Concise.')};assert len(oldowned)==5192
old=read(P/'old-main-comparison.json');assert old['status']=='passed' and old['variant_rows']==len(old['rows'])==5192 and {r['name'] for r in old['rows']}==set(oldowned)
for r in old['rows']:
 assert r['name']==r['old_name'] and r['old_owner']==r['canonical_owner']==oldowned[r['name']]['module']
 assert all(r[k] for k in ['raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed'])
ax=read(A/'owned-axioms.json');assert ax['status']=='passed' and ax['owned_count']==len(ax['rows'])==327
an={r['name']:r for r in ax['rows']};assert len(an)==327 and set(an)==set(new)-set(base)
core={'Concise.NativeIdealCore','Concise.NativeUniquePairCore','Concise.NativeUniquePairCodecs','Concise.NativeCompanionCore'}
for n,r in an.items():
 assert r['equal'] and r['builtin_axioms']==r['memoized_axioms'] and set(r['builtin_axioms'])<={'propext','Quot.sound','Classical.choice'}
 assert new[n]['kind']==r['kind'] and new[n]['module']==r['module']
 if r['module'] in core:assert r['builtin_axioms']==[]
pres=read(P/'preservation.json');assert pres['status']=='passed-exact-prototype-to-canonical-preservation' and pres['new_generated_body_exception_names']==[] and pres['duplicate_public_generated_names']==0
assert len(pres['rows'])==len({r['name'] for r in pres['rows']})==327 and {r['name'] for r in pres['rows']}==set(an)
for r in pres['rows']:
 assert all(r[k] for k in ['raw_type_equal','private_rename_type_equal','private_rename_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed','axioms_equal'])
 assert r['canonical_owner']=='Concise.'+r['old_owner'] and r['canonical_owner']==an[r['name']]['module']
 assert r['canonical_axioms']==r['prototype_axioms']==sorted(an[r['name']]['builtin_axioms'])
oldout=read(P/'old-owned-preservation.json');assert oldout['status']=='passed' and oldout['old_owned_count']==len(oldout['rows'])==5192 and oldout['fresh_old_axiom_queries']==0
for r in oldout['rows']:assert r['axiom_metadata_equal'] and r['axioms']==sorted(oldowned[r['name']]['axioms'])
graph=read(A/'full-imported-graph.json');g={r['name']:r for r in graph};assert len(g)==len(graph)==ax['full_graph_nodes'] and all(r['kind']!='missing' and set(r['dependencies'])<=g.keys() for r in graph)
c=read(A/'census.json');assert (c['concise_modules'],c['owned_declarations'],c['owned_theorems'],c['namespace_theorems'],c['local_graph_rows'])==(140,5519,3790,3480,12162)
paths=[A/'prepare_audit.py',A/'Audit.lean',A/'run_audit.py',A/'prepare_preservation.py',P/'support.txt',P/'run_comparisons.py',P/'finalize_preservation.py',*sorted(P.glob('*-Compare.lean')),Path(__file__)]
evidence=[A/'inputs.json',A/'Audit-result.json',A/'owned-axioms.json',A/'census.json',A/'local-references-raw.json',A/'full-imported-graph.json',P/'inputs.json',P/'comparison-result.json',P/'preservation.json',P/'old-owned-preservation.json',*sorted(P.glob('*-comparison.json')),*sorted(P.glob('*-result.json'))]
o={'status':'passed','unresolved':[],'scope':'Independent static canonical auditor/comparator/finalizer review plus read-only exact evidence/hash replay. No duplicate Lean import/build/axiom sweep.','reviewed_helpers':{str(p.relative_to(R)):sha(p) for p in paths},'reviewed_evidence':{str(p.relative_to(R)):sha(p) for p in evidence},'census':c,'old_owned_raw_exact':5192,'old_local_rows_exact':11835,'new_unique_owners':327,'new_raw_bodies_exact':sum(r['raw_body_equal'] for r in pres['rows']),'new_bodies_exact_mod_only_structural_private_prefix':327,'new_generated_body_exceptions':[],'new_core_empty_axiom_owners':sum(r['module'] in core for r in an.values()),'review_findings':['Canonical inventory uses exact ten module owners and explicitly checks all327 unique expected names, modules and kinds; global140/5519/12162 and namespace/owned theorem counts are measured separately.','Fresh builtin collectAxioms agrees with reverse-reachability memo collection for each327 new owner over checked TYPE/BODY/constructor references; four core modules require empty AX and others remain within standard3.','Raw preservation of all5192 old owners requires exact type and body expressions, universes, kinds, ownership and metadata/recursor rules. No old exception, rename or retirement is accepted.','New prototype comparisons only relocate structural private module prefixes. Numeric Name segments, binder names and binder information, let nondependency flags, Expr metadata and universe arguments are preserved; public constants are not rewritten.','Branch comparators record owner equality; the final aggregate additionally requires it for all327 rows, and independently matches exact prototype module relocation and axiom sets. All327 names are unique, with321 raw bodies and6 requiring only structural private-prefix relocation.','The complete old11835 local reference rows remain exact. Old builtin AX metadata is honestly retained through exact compiled preservation; the private audit does not claim to have freshly queried all5192 old owners.','Every input source/artifact hash is pinned before/after strict terminal runs. All files and final result lineage were independently rehashed currently.'], 'limits':['Fresh full main/foundation audit and exact main checker contract/preflight remain separate required integration checks.','This review concerns audit/preservation mechanics and evidence; the mathematical source/supplier policy has separate recorded reviews.'],'main_files_written':False,'original_files_written':False}
p=D/'canonical-helper-independent-review.json';assert not p.exists();p.write_text(json.dumps(o,indent=2)+'\n');print(sha(p))
