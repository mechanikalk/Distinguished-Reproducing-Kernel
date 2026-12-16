from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parent;R=D.parents[2]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def path(p):
 p=Path(p);return p if p.is_absolute() else R/p
pins={};cohort=[]
selected=[('NativeHyperbolicSeries','0002'),('NativeHyperbolicRemainderBounds','0003'),('NativeRationalBinomialBound','0002'),('NativeHyperbolicConvergence','0004'),('HyperbolicSeriesAxioms','0001')]
for m,a in selected:
 p=D/'builds'/m/a;r=json.loads((p/'result.json').read_text());i=json.loads((p/'inputs.json').read_text());s=D/(m+'.lean');o=s.with_suffix('.olean')
 assert r['status']=='passed' and r['exit_code']==0 and r['inputs_unchanged']
 assert sha(s)==r['source_sha256']==i['source_sha256']==sha(i['source_snapshot'])
 assert sha(o)==r['artifact_sha256']==sha(r['artifact'])
 assert sha(p/'inputs.json')==r['inputs_sha256'] and sha(p/'output.log')==r['output_log_sha256']
 assert sha(i['command'][0])==i['compiler_sha256'] and '-DwarningAsError=true' in i['command'] and '-i' not in i['command'] and '-c' not in i['command']
 for q,h in r['dependencies'].items():assert sha(path(q))==h; pins[str(path(q))]=h
 for q in [s,o,p/'result.json',p/'inputs.json',p/'output.log',path(i['source_snapshot']),path(r['artifact']),path(i['command'][0])]:pins[str(q)]=sha(q)
 cohort.append({'module':m,'role':'inventory' if m=='HyperbolicSeriesAxioms' else 'mathematical','source':str(s),'source_sha256':sha(s),'artifact':str(o),'artifact_sha256':sha(o),'strict_build':str(p/'result.json'),'strict_build_sha256':sha(p/'result.json')})
a=json.loads((D/'owned-axioms.json').read_text());assert a['status']=='passed';rows=a['rows'];assert len(rows)==len({r['name'] for r in rows})==a['owned_count']
assert sum(r['is_theorem'] for r in rows)==a['theorem_count'] and set(r['module'] for r in rows)=={m for m,_ in selected[:-1]}
assert all(set(r['axioms'])<={'Classical.choice','Quot.sound','propext'} for r in rows)
assert not any(m.startswith(('Mathlib','Drk')) for m in a['actual_imports'])
for p in [D/'owned-axioms.json',D/'record_summary.py',D/'README.md',D.parent/'run_lean.py']:pins[str(p)]=sha(p)
report={'status':'strict-builds-and-complete-owned-builtin-axiom-inventory-passed','cohort':cohort,'mathematical_modules':4,'owned_count':a['owned_count'],'theorem_count':a['theorem_count'],'owner_counts_by_module':dict(Counter(r['module'] for r in rows)),'axiom_distribution':dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in rows)),'actual_import_count_including_Lean_inventory':len(a['actual_imports']),'Mathlib_Drk_imports_absent':True,'reviewed_files':dict(sorted(pins.items())),'proved':['Positive rational triangular coefficients equal native Pascal choose(n+2,2).','Exact finite cubic identity, exact inverse remainder and unchanged native Ball-kernel specialization.','Squared-norm remainder bound q^n*9*(n+2)^4/norm((1-t)^3), with q=norm(t).','Native Pascal degree-six domination and explicit polynomial geometric bound q^n*(n+2)^4 <=737280/(gap(q)^6*n^2) for0<q<1,n>=10.','Rational ceil yields a common cutoff for all later indices. The exact native Ball kernel is the squared-norm limit of its finite partial sums.'],'scope':['No Mathlib, completed space, PSD assumption, supplied limit, or replacement kernel is used.','Convergence is expressed by rational epsilon and squared-modulus distance, not by an imported topology or Hilbert-space instance.','Ball hypotheses and the constructed Gaussian-rational carrier remain explicit. No arbitrary full-datum carrier classification or unconditional primitive admission is asserted.','Owned counts include generated declarations/theorem helpers. Builtin collectAxioms inspected every compiled-owned declaration; no fresh full TYPE/BODY graph or transitive import-sidecar audit is claimed.'],'preserved_failures':{'NativeHyperbolicSeries':['0001'],'NativeHyperbolicRemainderBounds':['0001','0002'],'NativeRationalBinomialBound':['0001'],'NativeHyperbolicConvergence':['0001','0002','0003']}}
p=D/'summary.json';p.write_text(json.dumps(report,indent=2)+'\n');print(p);print(sha(p));print(report['owned_count'],report['theorem_count'],report['axiom_distribution'])
