from pathlib import Path
import json,hashlib,datetime
D=Path(__file__).resolve().parent;S=Path('/private/tmp/CH2NextLogDomain');B=Path('/private/tmp/CH2DomainFrameBaseline')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
ren=lambda s:s.replace('Concise.LogDomainDraft','Concise.LogarithmDomain').replace('Concise.GuardedModulusDraft','Concise.KernelModulus')
for f in ['Concise/LogarithmDomain-result.json','Concise/KernelModulus-result.json','Audit-result.json','DraftExport-result.json','CanonicalExport-result.json']:
 assert read(D/f)['returncode']==0,f
old={r['normalized_name']:r for r in read(D/'draft-raw.json')};new={r['normalized_name']:r for r in read(D/'canonical-raw.json')}
assert len(old)==len(new)==30 and old.keys()==new.keys()
fields=['type','value','universes','kind'];comparison=[]
for n in sorted(old):
 eq={k:old[n][k]==new[n][k] for k in fields}
 assert all(eq.values()),(n,eq)
 comparison.append({'name':n,**eq})
oldaxs={ren(r['name']):r for f in ['owned-axioms.json','guarded-owned-axioms.json'] for r in read(S/f)}
axs=read(D/'owned-axioms.json');assert len(axs)==len(oldaxs)==30
contract={}
for r in axs:
 assert r['name'] in oldaxs and r['kind']==oldaxs[r['name']]['kind']
 assert sorted(r['axioms'])==sorted(oldaxs[r['name']]['axioms'])
 assert new[r['name']]['owner']==r['module']
 contract.setdefault(r['module'],{})[r['name']]={'kind':r['kind'],'axioms':sorted(r['axioms'])}
assert {m:len(rs) for m,rs in contract.items()}=={'Concise.LogarithmDomain':24,'Concise.KernelModulus':6}
union=sorted({a for r in axs for a in r['axioms']});assert set(union)<={'propext','Classical.choice','Quot.sound'}
routes=read(D/'routes.json');assert len(routes)==10 and all(r['passed'] for r in routes)
inv=read(D/'source-inventory.json');assert len(inv)==26
log=(D/'Audit.log').read_text();assert 'All 30 owned declarations' in log and '10 routes passed' in log
assert 'error:' not in log and 'warning:' not in log
for r in inv:assert r['name'] in log
pm=read(D/'preservation-map.json')
for item in pm['sources']:
 src=Path(item['scratch_path']);dst=Path(item['canonical_path']);assert sha(src)==item['scratch_sha256'] and sha(dst)==item['canonical_sha256']
 s=src.read_text()
 for a,b in item['replacements']:s=s.replace(a,b)
 assert s==dst.read_text()
preservation={'status':'passed','scratch_owned':30,'canonical_owned':30,'all_types_bodies_universes_kinds_preserved':30,'all_axiom_sets_preserved':True,'generated_deduplication':None,'normalization':'Exact two namespace substitutions; expression metadata wrappers omitted. Bound-variable names retained after the same namespace substitution; all expression constructors, binder info, dependent-let flags, universes, constant names and bodies retained.','declarations':comparison}
(D/'preservation.json').write_text(json.dumps(preservation,indent=2)+'\n');(D/'owned-contract.json').write_text(json.dumps(contract,indent=2,sort_keys=True)+'\n')
print('Preservation and exact owner contract PASSED',sha(D/'owned-contract.json'))
