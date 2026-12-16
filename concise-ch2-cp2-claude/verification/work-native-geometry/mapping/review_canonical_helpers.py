"""Independent static/helper and concrete-evidence review; private result only."""
from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
A=Q/'canonical-audit';P=Q/'canonical-preservation'
helpers=[A/'prepare_audit.py',A/'Audit.lean',A/'run_audit.py',A/'prepare_preservation.py',P/'support.txt',P/'run_comparisons.py',P/'run_remaining.py',*sorted(P.glob('*-Compare.lean'))]
pins={str(p.relative_to(R)):sha(p) for p in helpers}
for p in helpers:
 if p.suffix=='.py':compile(p.read_text(),str(p),'exec')
# Auditor graph policy must equal the previously reviewed canonical checker policy.
old=(R/'verification/work-kernel-pairing/canonical-audit-header-corrected/Audit.lean').read_text();new=(A/'Audit.lean').read_text()
get=lambda s:s[s.index('structure Node where'):s.index('def modules :')].strip()
assert get(old)==get(new)
run=read(A/'Audit-result.json');inputs=read(A/'inputs.json')
assert run['exit_code']==0 and run['inputs_sha256']==sha(A/'inputs.json')
assert '-DwarningAsError=true' in run['command'] and run['command'][-1]==str(A/'Audit.lean')
assert run['bound_source_artifact_files_unchanged'] and run['main119_sources_unchanged']
for p,h in inputs['files'].items():assert sha(R/p)==h,p
ax=read(A/'owned-axioms.json');rows=ax['rows'];by={r['name']:r for r in rows}
assert ax['status']=='passed' and ax['owned_count']==len(rows)==len(by)==853
assert all(r['equal'] and sorted(r['builtin_axioms'])==sorted(r['memoized_axioms']) and set(r['builtin_axioms'])<={'propext','Classical.choice','Quot.sound'} for r in rows)
co=read(Q/'canonical-source-cohort.json');mods=set(co['new_modules']);assert {r['module'] for r in rows}==mods
variants=read(A/'expected-prototype-variants.json');assert len(variants)==868 and {r['name'] for r in variants}==set(by)
assert all(any((r['name'],r['module'],r['kind'])==(v['name'],v['module'],v['kind']) for v in variants) for r in rows)
core={'Concise.NativeGeometryCore','Concise.NativeQuadranceCore','Concise.NativeGeometryCodecs'}
core_rows=[r for r in rows if r['module'] in core];assert len(core_rows)==492 and all(r['builtin_axioms']==[] for r in core_rows)
assert sum(r['kind']=='theorem' for r in core_rows)==201
census=read(A/'census.json');assert {k:census[k] for k in ['concise_modules','owned_declarations','owned_theorems','namespace_theorems','local_graph_rows']}==dict(concise_modules=130,owned_declarations=5192,owned_theorems=3629,namespace_theorems=3335,local_graph_rows=11835)
oldcmp=read(P/'old-main-comparison.json');assert oldcmp['status']=='passed' and oldcmp['variant_rows']==len(oldcmp['rows'])==4339
flags=['raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed']
assert all(all(r[k] for k in flags) and r['old_name']==r['name'] and r['old_owner']==r['canonical_owner'] for r in oldcmp['rows'])
oldrun=read(P/'old-main-result.json');assert oldrun['exit_code']==0 and oldrun['inputs_sha256']==sha(P/'inputs.json') and oldrun['bound_sources_artifacts_unchanged'] and '-DwarningAsError=true' in oldrun['command']
for p,h in read(P/'inputs.json')['files'].items():assert sha(R/p)==h,p
# Preserve the stronger failed variant comparisons; no blanket prototype identity.
sem=read(P/'semantics-comparison.json');failed=[r['name'] for r in sem['rows'] if not r['passed']]
assert sem['status']=='failed' and sorted(failed)==['Concise.NativeGeometrySemantics.evalFormula.eq_def','Concise.NativeGeometrySemantics.evalTerm.eq_def']
assert all(sha(R/p)==h for p,h in pins.items())
result={'status':'passed-bounded-canonical-helper-review','unresolved':[], 'reviewed_helpers':pins,'reviewed_evidence':{str(p.relative_to(R)):sha(p) for p in [A/'Audit-result.json',A/'inputs.json',A/'owned-axioms.json',A/'census.json',A/'expected-prototype-variants.json',P/'old-main-result.json',P/'old-main-comparison.json',P/'inputs.json',P/'semantics-comparison.json']},'canonical_unique_new_owners':853,'prototype_variant_rows':868,'native_core_owners_empty_axioms':492,'native_core_owned_theorems':201,'old_raw_exact_owners':4339,'old_raw_fields_checked':flags,'generated_variant_body_failures_preserved':failed,'scope':'Independent static review of actual auditor/comparator policy plus rehash and validation of concrete strict audit and old4339 raw-expression results. No duplicate Lean invocation and no full-main fresh AX claim. Final grouped prototype preservation and generated-body diagnosis remain separate evidence; this review does not assert all868 prototype bodies equal.','main_files_written':False}
p=D/'canonical-helper-independent-review.json';p.write_text(json.dumps(result,indent=2)+'\n');print(p,sha(p))
