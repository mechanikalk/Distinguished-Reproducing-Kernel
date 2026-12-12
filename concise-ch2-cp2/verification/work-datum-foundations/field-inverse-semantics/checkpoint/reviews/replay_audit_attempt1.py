from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parents[1];A=D/'audit'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
s=read(A/'summary.json');r=read(A/'result.json');i=read(A/'inputs.json')
assert s['status']==r['status']=='passed' and r['exit_code']==0 and r['all_inputs_and_sidecar_locations_unchanged']
assert s['result_sha256']==sha(A/'result.json') and s['inputs_sha256']==r['inputs_sha256']==sha(A/'inputs.json')
assert r['output_log_sha256']==sha(A/'output.log')
for p,h in i['files'].items():assert Path(p).is_file() and sha(p)==h,p
imports=read(A/'imported-modules.json');resolved=read(A/'resolved-imports.json');sides=read(A/'import-sidecars.json')
assert imports==read(A/'probe-imports.json') and len(imports)==len(set(imports))==2077
assert set(imports)=={r['module'] for r in resolved}
assert len(sides)==len(imports)*4
for row in resolved:
 for key,hk in [('artifact','artifact_sha256'),('source','source_sha256')]:
  if key in row:assert sha(row[key])==row[hk] and i['files'][row[key]]==row[hk]
 assert str(Path(row['artifact']).resolve())==row['artifact']
for row in sides:
 p=Path(row['path']);assert p.is_file()==row['exists']
 if row['exists']:assert sha(p)==row['sha256']==i['files'][str(p)]
 else:assert not p.exists() and not p.is_symlink()
assert sum(r['exists'] for r in sides)==s['sidecars_present']==113195
assert sum(not r['exists'] for r in sides)==s['sidecars_absent']==113
assert not any(n.startswith(('Mathlib','Drk')) for n in imports)
graph=read(A/'full-graph.json');g={v['name']:v for v in graph};assert len(g)==len(graph)==4581
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
for n,v in g.items():
 assert edges[n]<=g.keys() and v['kind']!='missing'
 assert not v['module'].startswith(('Mathlib','Drk'))
 assert not any(bad in n for bad in ['ComplexInterpretation','sorryAx','Lean.ofReduceBool','NativeGeometrySemantics','NativeEqualitySemantics','NativeIdealSemantics','NativeJointSpecificationCertificate','NativeJointSpecificationLiteral','NativeJointConditionalHalving','NativeJointCompositional'])
assert sum(map(len,edges.values()))==s['union_edges']==64929
owners=read(A/'owned-axioms.json');rows={v['name']:v for v in owners['rows']}
assert set(rows)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in s['modules']}
assert len(rows)==owners['owned_count']==s['owned_declarations']==48
assert sum(v['kind']=='theorem' for v in rows.values())==s['owned_theorems']==34
all_reached=set();counts=Counter()
for name,v in rows.items():
 seen=set();pending=[name]
 while pending:
  n=pending.pop()
  if n in seen:continue
  seen.add(n);pending.extend(edges[n]-seen)
 all_reached.update(seen)
 ax={n for n in seen if g[n]['kind']=='axiom'}
 assert ax==set(v['builtin_axioms'])==set(v['memoized_axioms'])
 assert ax<={'propext','Quot.sound','Classical.choice'}
 counts[','.join(sorted(ax)) or '[]']+=1
assert all_reached==g.keys() and dict(counts)==s['axiom_distribution']
reviewed=[D/(m+e) for m in s['modules'] for e in ['.lean','.olean']] + [D/'README.md',D/'freeze.py',D/'audit.py',D/'prepare_audit.py',D/'reviews/structural-source-review.json',Path(__file__)]
reviewed += [A/n for n in ['Audit.lean','Probe.lean','adaptation.json','source-cohort.json','summary.json','result.json','inputs.json','owned-axioms.json','full-graph.json','compiled-inventory.json','module-ownership.json','owned-expression-fingerprints.json','resolved-imports.json','import-sidecars.json','imported-modules.json','output.log']]
report={'status':'independent-audit-review-passed','unresolved':[],'reviewed_files':{str(p):sha(p) for p in reviewed},'compiler_or_collector_reexecuted':False,'verified':{'bound_files_rehashed':len(i['files']),'owned_declarations':len(rows),'owned_theorems':34,'graph_nodes':len(g),'union_edges':64929,'axiom_distribution':dict(counts),'actual_imports':2077,'present_sidecars':8195,'absent_sidecars':113,'all_owned_builtin_memo_union_closures_agree':True,'all_graph_nodes_reachable_from_owned_roots':True,'Mathlib_Drk_ComplexInterpretation_custom_sorry_native_decide_absent':True},'findings':['Collector selects exact compiled module ownership, including generated declarations; direct dependencies include TYPE/BODY and quotient TYPE edges. Independent union-edge DFS reproduced every owned builtin axiom set.','Source/artifact cohort and all actual import primary/source/sidecar pins match current files. Probe and actual collector import sequences agree; selected project and toolchain roots are bound.','Readme correctly states full unchanged guarded scalar-rule soundness over the concrete field. Existing true guards/equations and successful checking remain required; no empty-guard, PolynomialSafe or abstract field-law condition is added. No fixed target supplier is reachable.','Freeze helper requires the reviewed current source/artifact/audit cohort and all bound sidecar presences, retains development attempts, and verifies copied manifest contents. No new proof or audit execution was needed for this review.']}
out=D/'reviews/structural-audit-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'report_sha256':sha(out),'verified':report['verified']},indent=2))
