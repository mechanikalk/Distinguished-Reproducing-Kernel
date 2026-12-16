from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parent; A=D/'inventory-1'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_inputs_unchanged']
assert sha(A/'inputs.json')==r['inputs_sha256'] and sha(A/'output.log')==r['output_log_sha256'] and sha(A/'owned-axioms.json')==r['owned_axioms_sha256']
i=read(A/'inputs.json')
for p,h in i['files'].items():assert sha(p)==h,p
for row in i['sidecar_locations']:assert Path(row['path']).exists()==row['exists'],row['path']
x=read(A/'owned-axioms.json');assert x['status']=='passed'
rows={v['name']:v for v in x['rows']};assert len(rows)==x['owned_count']
selected=[v['module'] for v in read(D/'source-cohort.json')['modules']]
assert sorted(selected)==sorted(x['selected_modules'])
assert set(v['module'] for v in rows.values())==set(selected)
assert sum(v['is_theorem'] for v in rows.values())==x['theorem_count']
allowed={'Classical.choice','Quot.sound','propext'}
for v in rows.values(): assert set(v['axioms']) <= allowed
public=read(D/'public-theorem-axioms.json')['theorems']
for name,axes in public.items():assert rows[name]['is_theorem'] and sorted(rows[name]['axioms'])==sorted(axes),name
counts={m:{'owners':sum(v['module']==m for v in rows.values()),'theorems':sum(v['module']==m and v['is_theorem'] for v in rows.values()),'axiom_distribution':dict(Counter(','.join(v['axioms']) or '[]' for v in rows.values() if v['module']==m))} for m in selected}
evidence=[Path(__file__),D/'NontrivialityAxioms.lean',D/'run_inventory.py',D/'source-cohort.json',D/'summary.json',D/'public-theorem-axioms.json',D/'scope.json',A/'inputs.json',A/'result.json',A/'output.log',A/'owned-axioms.json',Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/src/lean/Lean/Util/CollectAxioms.lean')]
summary={'status':'complete-owned-builtin-axiom-inventory-passed','owned_count':x['owned_count'],'theorem_count':x['theorem_count'],'actual_import_count':len(x['actual_imports']),'module_counts':counts,'axiom_distribution':dict(Counter(','.join(v['axioms']) or '[]' for v in rows.values())),'original_30_explicit_theorems_agree':True,'proof_source_or_artifacts_modified':False,'prior_public_summary_unchanged':True,'all_recorded_input_pins_rechecked':True,'custom_or_sorry_axioms':[],'scope':'Complete exact compiled-module ownership and Lean builtin collectAxioms results, including generated declarations. Semantic imports intentionally retain Mathlib/Drk and ComplexInterpretation. This supplement neither removes antecedents nor establishes field-inverse laws. No full transitive TYPE/BODY dependency graph or complete actual-import artifact forest is claimed. Prior public-only report is preserved.', 'reviewed_files':{str(p):sha(p) for p in evidence}}
out=D/'owned-inventory-supplement.json';assert not out.exists();out.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k!='reviewed_files'},indent=2));print('supplement_sha256',sha(out))
