from pathlib import Path
from collections import Counter,defaultdict,deque
import hashlib,json,os,subprocess,time
D=Path(__file__).resolve().parent;R=D.parents[2];A=D/'audit';L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
def save(p,x):
 assert not p.exists(),p;p.write_text(json.dumps(x,indent=2)+'\n')
def rehash(files):
 for p,h in files.items():assert Path(p).is_file() and sha(p)==h,p
mods=read(A/'adaptation.json')['owned_modules'];builds=['universality-1','endomorphisms-2']
pins={str(p):sha(p) for p in [D/'audit.py',D/'build.py',D/'prepare_audit.py',A/'Audit.lean',A/'Probe.lean',A/'adaptation.json',L/'bin/lean']}
pins.update({read(A/'adaptation.json')['template']:read(A/'adaptation.json')['template_sha256']})
cohort=[]
for m,b in zip(mods,builds):
 S=D/(m+'.lean');O=D/(m+'.olean');B=D/'builds'/b;result=read(B/'result.json');assert result['status']=='passed' and result['exit_code']==0 and result['all_inputs_unchanged']
 assert sha(S)==result['source_sha256']==sha(B/S.name) and sha(O)==result['artifact_sha256']==sha(B/O.name)
 assert sha(B/'inputs.json')==result['inputs_sha256'] and sha(B/'output.log')==result['output_log_sha256']
 rehash(read(B/'inputs.json')['files']);pins.update(read(B/'inputs.json')['files'])
 for p in [S,O,*B.iterdir()]:
  if p.is_file():pins[str(p)]=sha(p)
 cohort.append({'module':m,'source':str(S),'source_sha256':sha(S),'artifact':str(O),'artifact_sha256':sha(O),'strict_build':str(B/'result.json'),'strict_build_sha256':sha(B/'result.json')})
save(A/'source-cohort.json',cohort);pins[str(A/'source-cohort.json')]=sha(A/'source-cohort.json')
roots=[D,R/'verification/work-datum-foundations/field-semantics',R/'verification/work-datum-foundations/scalar-field',R/'verification/work-datum-foundations/integer-presentation',R/'.lake/build/lib/lean',L/'lib/lean'];env={k:v for k,v in os.environ.items() if k not in {'LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'}};env.update(LEAN_PATH=':'.join(map(str,roots)),NATIVEJOINT_AUDIT_DIR=str(A))
probe=[str(L/'bin/lean'),'-DwarningAsError=true','-s','262144',str(A/'Probe.lean')]
with (A/'probe.log').open('x') as f:p=subprocess.run(probe,cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=120)
assert p.returncode==0
imports=read(A/'probe-imports.json');assert not any(n.startswith(('Mathlib','Drk')) for n in imports)
sides=[];resolved=[]
for n in imports:
 rel=Path(*n.split('.')).with_suffix('.olean');art=next((r/rel for r in roots if (r/rel).is_file()),None);assert art,n
 assert art.resolve()==art
 if n in mods:assert art.parent==D
 else:assert any(art.is_relative_to(p) for p in roots[1:])
 pins[str(art)]=sha(art);row={'module':n,'artifact':str(art),'artifact_sha256':sha(art)}
 sources=[D/(n+'.lean'),R/'verification/work-datum-foundations/field-semantics'/(n+'.lean'),R/'verification/work-datum-foundations/scalar-field'/(n+'.lean'),R/'verification/work-datum-foundations/integer-presentation'/(n+'.lean'),R/'Joint'/(n+'.lean'),R/rel.with_suffix('.lean'),L/'src/lean'/rel.with_suffix('.lean')]
 src=next((p for p in sources if p.is_file()),None)
 if src:row.update(source=str(src),source_sha256=sha(src));pins[str(src)]=sha(src)
 resolved.append(row)
 for ext in ['.olean.private','.olean.server','.ilean','.ir']:
  q=art.with_suffix(ext);item={'module':n,'path':str(q),'exists':q.is_file()}
  if item['exists']:item['sha256']=sha(q);pins[str(q)]=sha(q)
  else:assert not q.exists() and not q.is_symlink()
  sides.append(item)
save(A/'resolved-imports.json',resolved);save(A/'import-sidecars.json',sides)
for p in [A/'probe-imports.json',A/'probe.log',A/'resolved-imports.json',A/'import-sidecars.json']:pins[str(p)]=sha(p)
rehash(pins)
cmd=[str(L/'bin/lean'),'-DwarningAsError=true','-s','262144',str(A/'Audit.lean')]
save(A/'inputs.json',{'files':pins,'command':cmd,'cwd':str(D),'LEAN_PATH':env['LEAN_PATH'],'owned_modules':mods})
start=time.monotonic()
with (A/'output.log').open('x') as f:r=subprocess.run(cmd,cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=300)
rehash(pins)
for row in sides:
 p=Path(row['path']);assert p.is_file()==row['exists']
 if row['exists']:assert sha(p)==row['sha256']
 else:assert not p.exists() and not p.is_symlink()
result={'status':'passed' if r.returncode==0 else 'failed','exit_code':r.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(A/'inputs.json'),'output_log_sha256':sha(A/'output.log'),'all_inputs_and_sidecar_locations_unchanged':True}
save(A/'result.json',result);assert r.returncode==0,(A/'output.log').read_text()
assert read(A/'imported-modules.json')==imports
owned={r['name']:r for r in read(A/'owned-axioms.json')['rows']};g={r['name']:r for r in read(A/'full-graph.json')};assert len(owned)==len(read(A/'compiled-inventory.json'))
assert set(owned)=={n for n,r in g.items() if r['module'] in mods}
edges={n:set(r['dependencies'])|set(r['type_references'])|set(r['body_references']) for n,r in g.items()}
for n,r in g.items():assert r['kind']!='missing' and edges[n]<=g.keys();assert not r['module'].startswith(('Mathlib','Drk'))
axes={n for n,r in g.items() if r['kind']=='axiom'};assert axes<={'propext','Quot.sound','Classical.choice'}
reverse=defaultdict(set)
for n,es in edges.items():
 for e in es:reverse[e].add(n)
computed={n:set() for n in g}
for ax in axes:
 pending=[ax];seen=set()
 while pending:
  n=pending.pop()
  if n in seen:continue
  seen.add(n);computed[n].add(ax);pending.extend(reverse[n]-seen)
for n,r in owned.items():assert set(r['builtin_axioms'])==set(r['memoized_axioms'])==computed[n]
for forbidden in ['ComplexInterpretation','NativeEqualitySemantics','NativeGeometrySemantics','NativeIdealSemantics','sorryAx','Lean.ofReduceBool','NativeJointSpecificationCertificate','NativeJointSpecificationLiteral','NativeJointConditionalHalving']:
 assert not any(forbidden in n for n in g),forbidden
summary={'status':'passed','modules':mods,'owned_declarations':len(owned),'owned_theorems':sum(r['kind']=='theorem' for r in owned.values()),'graph_nodes':len(g),'union_edges':sum(map(len,edges.values())),'axiom_distribution':dict(Counter(','.join(sorted(computed[n])) or '[]' for n in owned)),'actual_imports':len(imports),'sidecars_present':sum(r['exists'] for r in sides),'sidecars_absent':sum(not r['exists'] for r in sides),'Mathlib_Drk_imports_and_closures_absent':True,'ComplexInterpretation_absent':True,'maps_determined_by_embedded_integer_quotient_and_operation_preservation':True,'unital_ring_endomorphisms_classified_identity_or_conjugation':True,'inverse_preservation_derived_not_assumed_for_endomorphisms':True,'concrete_identity_and_conjugation_preservation_proved':True,'arbitrary_datum_carrier_identification_or_completion_not_claimed':True,'result_sha256':sha(A/'result.json'),'inputs_sha256':sha(A/'inputs.json')}
save(A/'summary.json',summary);print(json.dumps(summary))
