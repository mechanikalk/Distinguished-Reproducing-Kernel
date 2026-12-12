from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parents[1];A=D/'audit'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest(); read=lambda p:json.loads(Path(p).read_text())
s=read(A/'summary.json');r=read(A/'result.json');i=read(A/'inputs.json')
mods=['NativeGaussianFieldUniversality','NativeGaussianEndomorphisms'];assert s['modules']==mods
assert s['status']==r['status']=='passed' and r['exit_code']==0 and r['all_inputs_and_sidecar_locations_unchanged']
assert s['result_sha256']==sha(A/'result.json') and s['inputs_sha256']==r['inputs_sha256']==sha(A/'inputs.json')
assert r['output_log_sha256']==sha(A/'output.log')
for p,h in i['files'].items():assert Path(p).is_file() and sha(p)==h,p
cohort=read(A/'source-cohort.json');assert [v['module'] for v in cohort]==mods
for v in cohort:
 for k,hk in [('source','source_sha256'),('artifact','artifact_sha256'),('strict_build','strict_build_sha256')]:assert sha(v[k])==v[hk]
 B=Path(v['strict_build']).parent;br=read(v['strict_build']);bi=read(B/'inputs.json')
 assert br['status']=='passed' and br['exit_code']==0 and br['all_inputs_unchanged']
 assert sha(B/'inputs.json')==br['inputs_sha256'] and sha(B/'output.log')==br['output_log_sha256']
 assert sha(B/Path(v['source']).name)==br['source_sha256']==v['source_sha256']
 assert sha(B/Path(v['artifact']).name)==br['artifact_sha256']==v['artifact_sha256']
 for p,h in bi['files'].items():assert sha(p)==h
imports=read(A/'imported-modules.json');res=read(A/'resolved-imports.json');sides=read(A/'import-sidecars.json')
assert imports==read(A/'probe-imports.json') and len(imports)==len(set(imports))==2059
assert set(imports)=={v['module'] for v in res}
assert len(sides)==4*len(imports)
for v in res:
 assert Path(v['artifact']).resolve()==Path(v['artifact'])
 for k,hk in [('source','source_sha256'),('artifact','artifact_sha256')]:
  if k in v:assert sha(v[k])==v[hk]==i['files'][v[k]]
for v in sides:
 p=Path(v['path']);assert p.is_file()==v['exists']
 if v['exists']:assert sha(p)==v['sha256']==i['files'][str(p)]
 else:assert not p.exists() and not p.is_symlink()
assert sum(v['exists'] for v in sides)==s['sidecars_present']==8192
assert sum(not v['exists'] for v in sides)==s['sidecars_absent']==44
assert not any(n.startswith(('Mathlib','Drk')) for n in imports)
graph=read(A/'full-graph.json');g={v['name']:v for v in graph};assert len(g)==len(graph)==3858
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
for n,v in g.items():
 assert edges[n]<=g.keys() and v['kind']!='missing'
 assert not v['module'].startswith(('Mathlib','Drk'))
 assert not any(t in n for t in ['ComplexInterpretation','sorryAx','Lean.ofReduceBool','NativeGeometrySemantics','NativeEqualitySemantics','NativeIdealSemantics','NativeJointSpecificationCertificate','NativeJointSpecificationLiteral','NativeJointConditionalHalving','NativeJointCompositional'])
assert sum(map(len,edges.values()))==s['union_edges']==57653
owned=read(A/'owned-axioms.json');rows={v['name']:v for v in owned['rows']}
assert set(rows)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in mods}
assert len(rows)==s['owned_declarations']==57 and sum(v['kind']=='theorem' for v in rows.values())==37
reached=set();dist=Counter()
for name,v in rows.items():
 seen=set();pending=[name]
 while pending:
  n=pending.pop()
  if n in seen:continue
  seen.add(n);pending.extend(edges[n]-seen)
 reached.update(seen);axes={n for n in seen if g[n]['kind']=='axiom'}
 assert axes==set(v['builtin_axioms'])==set(v['memoized_axioms'])
 assert axes<={'Classical.choice','Quot.sound','propext'}
 dist[','.join(sorted(axes)) or '[]']+=1
assert reached==g.keys() and dict(dist)==s['axiom_distribution']
paths=[D/'README.md',D/'freeze.py',D/'audit.py',D/'prepare_audit.py',Path(__file__)]
paths += [D/(m+e) for m in mods for e in ['.lean','.olean']]
paths += [A/n for n in ['Audit.lean','Probe.lean','adaptation.json','source-cohort.json','summary.json','result.json','inputs.json','owned-axioms.json','full-graph.json','compiled-inventory.json','module-ownership.json','owned-expression-fingerprints.json','resolved-imports.json','import-sidecars.json','imported-modules.json','output.log']]
report={'status':'independent-source-and-audit-review-passed','unresolved':[],'reviewed_files':{str(p):sha(p) for p in paths},'compiler_or_collector_executed':False,'source_or_artifacts_modified':False,'verified':{'bound_files_rehashed':len(i['files']),'owners':57,'theorems':37,'graph_nodes':3858,'union_edges':57653,'axiom_distribution':dict(dist),'actual_imports':2059,'present_sidecars':8192,'absent_sidecars':44,'all_owned_builtin_memo_and_independent_union_closures_agree':True,'all_graph_nodes_reachable_from_owned':True},'substantive_findings':['maps_ext is an honest uniqueness theorem from the existing generated_induction: it assumes preservation of the explicit target operations and agreement on the old integer quotient, then proves equality on every fraction-generated element. It neither assumes target field laws nor asserts a map into every target exists.','map_evaluate and map_quote supply the explicit recursive value formula, using the already proved quote/evaluate identity rather than a new carrier-generation premise.','Endomorphism requires preservation of one/add/mul only. Zero, negation and integer casts follow. Inverse preservation is derived from the source inverse law and target inverse uniqueness; injectivity is not assumed in this step.','The image of i squares to minus one; factorization and actual no-zero-divisors force i or minus i. Integer decomposition and fraction generation then identify the entire endomorphism with the explicitly proved identity or conjugation. Involutivity, injectivity and surjectivity follow from that classification.','Collector exact module ownership includes generated declarations, with complete type/body/quotient-type edges. Independent DFS reproduced all 57 builtin axiom sets and the complete 3858-node closure; no Mathlib/Drk/ComplexInterpretation or fixed-certificate supplier is present.','Current source snapshots, strict publications/results, all actual import bindings and four sidecar locations were rechecked. README and freeze helper accurately preserve the concrete-field scope and historical failures.'],'scope_qualifications':['This classifies maps of the constructed Gaussian rational field; it does not identify an arbitrary full-datum carrier with that field, recover a real/complex completion, or prove existence of a universal extension into arbitrary target structures.','Explicit map-preservation hypotheses remain in generic comparison statements. Concrete identity and conjugation discharge them; these are not new foundational axioms.','Measured Lean standard axioms remain: no axiom-free claim is made.']}
p=D/'reviews/structural-independent-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps({'status':report['status'],'sha256':sha(p),'verified':report['verified']},indent=2))
