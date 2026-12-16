from pathlib import Path
import json,hashlib,collections
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1]
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
raw=read(D/'local-references-raw.json');local={r['name']:r for r in raw};full=read(D/'full-route-specs.json');allg=read(D/'all-owned-route-gates.json');owners=read(D/'owned-contract.json')
base=read(R/'verification/native-datum-clauses-baseline/verification/concise-dependencies-raw.json');keys=['name','module','kind','body_available','type_references','body_references'];b={r['name']:r for r in base}
assert len(b)==11835 and len(local)==12162
for n,r in b.items():assert {k:r[k] for k in keys}==local[n],n
assert set(local)-set(b)==set(owners)
core={'Concise.NativeIdealCore','Concise.NativeUniquePairCore','Concise.NativeUniquePairCodecs','Concise.NativeCompanionCore'}
newcore={n:r for n,r in owners.items() if r['module'] in core};assert len(newcore)==174 and all(not r['axioms'] for r in newcore.values())
def localize(s):
 r=dict(s)
 for k in ['required','direct_body','forbidden']:
  if k in r:r[k]=[n for n in r[k] if n in local]
 r['forbidden_prefixes_without_local_vertices']=[p for p in r.get('forbidden_prefixes',[]) if not any(n.startswith(p) for n in local)]
 r['forbidden_prefixes']=[p for p in r.get('forbidden_prefixes',[]) if any(n.startswith(p) for n in local)]
 assert all(n in local for n in r.get('diagnostic_expected_present',[]))
 return r
local_specs={n:localize(s) for n,s in full.items()};local_gates={n:localize(s) for n,s in allg.items()}
by=collections.defaultdict(list)
for n,s in local_gates.items():by[owners[n]['module']].append(s)
module_exclusions={}
for mod,rows in by.items():
 safe=[set(s['forbidden'])-set(s.get('diagnostic_expected_present',[])) for s in rows]
 prefixes=[set(s['forbidden_prefixes']) for s in rows]
 module_exclusions[mod]={'forbidden':sorted(set.intersection(*safe)),'forbidden_prefixes':sorted(set.intersection(*prefixes))}
combined={n:{'module':r['module'],'kind':r['kind'],'axioms':sorted(r['axioms']),'axiom_source':'frozen-main130-builtin; exact old raw proof and local graph preservation, no repeated builtin query'} for n,r in b.items() if r['module']=='Concise' or r['module'].startswith('Concise.')}
assert len(combined)==5192 and all(b[n]['axioms_audited'] for n in combined)
combined.update({n:dict(r,axiom_source='fresh-canonical140-builtin-and-memo') for n,r in owners.items()})
assert len(combined)==5519
out={'status':'passed','old_local_graph_rows_exact':11835,'old_rows_removed':[],'old_rows_changed':[],'new_rows':len(owners),'new_names_exact_actual_owned_inventory':True,'baseline_raw_sha256':sha(R/'verification/native-datum-clauses-baseline/verification/concise-dependencies-raw.json'),'canonical_raw_sha256':sha(D/'local-references-raw.json'),'raw_compiled_old_proof_comparison_separate':True}
for name,data in [('route-specs.json',local_specs),('local-all-owned-route-gates.json',local_gates),('module-exclusions.json',module_exclusions),('new-core-owner-contract.json',newcore),('combined-owned-axiom-metadata.json',combined),('global-reference-comparison.json',out)]:
 (D/name).write_text(json.dumps(data,indent=2)+'\n')
print('Local contracts passed:',len(local_specs),'routes;',len(local_gates),'owner gates;',len(combined),'combined metadata rows')
