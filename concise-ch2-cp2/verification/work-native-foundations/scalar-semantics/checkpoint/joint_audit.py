from pathlib import Path
from collections import Counter,defaultdict,deque
import hashlib,json,os,subprocess,time
D=Path(__file__).resolve().parent;R=D.parents[2];A=D/'joint-audit';L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
def save(p,x):
 assert not p.exists(),p;p.write_text(json.dumps(x,indent=2)+'\n')
def rehash(files):
 for p,h in files.items():assert Path(p).is_file() and sha(p)==h,p
mods=read(A/'adaptation.json')['owned_modules'];builds=['ring-3','poly-5','eq-2','reflection-4','empty-2','restriction-1','joint-guard-1','joint-meaning-2']
pins={str(p):sha(p) for p in [D/'joint_audit.py',D/'build.py',D/'prepare_joint_audit.py',A/'Audit.lean',A/'Probe.lean',A/'adaptation.json',L/'bin/lean']}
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
roots=[D,R/'.lake/build/lib/lean',L/'lib/lean'];env={k:v for k,v in os.environ.items() if k not in {'LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'}};env.update(LEAN_PATH=':'.join(map(str,roots)),NATIVEJOINT_AUDIT_DIR=str(A))
probe=[str(L/'bin/lean'),'-DwarningAsError=true','-s','262144',str(A/'Probe.lean')]
with (A/'probe.log').open('x') as f:p=subprocess.run(probe,cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=120)
assert p.returncode==0
imports=read(A/'probe-imports.json');assert not any(n.startswith(('Mathlib','Drk')) for n in imports)
sides=[];resolved=[]
for n in imports:
 rel=Path(*n.split('.')).with_suffix('.olean');art=next((r/rel for r in roots if (r/rel).is_file()),None);assert art,n
 assert art.resolve()==art
 if n in mods:assert art.parent==D
 elif n.startswith(('NativeJoint','Concise.')):assert art.is_relative_to(R/'.lake/build/lib/lean')
 pins[str(art)]=sha(art);row={'module':n,'artifact':str(art),'artifact_sha256':sha(art)}
 sources=[D/(n+'.lean'),R/'Joint'/(n+'.lean'),R/rel.with_suffix('.lean'),L/'src/lean'/rel.with_suffix('.lean')]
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
for forbidden in ['ComplexInterpretation','NativeEqualitySemantics','NativeGeometrySemantics','NativeIdealSemantics','sorryAx','Lean.ofReduceBool']:
 assert not any(forbidden in n for n in g),forbidden
summary={'status':'passed','modules':mods,'owned_declarations':len(owned),'owned_theorems':sum(r['kind']=='theorem' for r in owned.values()),'graph_nodes':len(g),'union_edges':sum(map(len,edges.values())),'axiom_distribution':dict(Counter(','.join(sorted(computed[n])) or '[]' for n in owned)),'actual_imports':len(imports),'sidecars_present':sum(r['exists'] for r in sides),'sidecars_absent':sum(not r['exists'] for r in sides),'Mathlib_Drk_imports_and_closures_absent':True,'ComplexInterpretation_absent':True,'ring_laws_derived_from_point_action':True,'point_group_quarter_turn_reflection_inputs_retained':True,'inverse_free_ideal_leaf_restriction_retained':True,'arbitrary_total_inverse_has_no_field_laws':True,'full_joint_conditional_sentence_derived':True,'actual_certificate_empty_guard_property_kernel_checked':True,'arbitrary_proof_boundary_excludes_fixed_acceptance':True,'result_sha256':sha(A/'result.json'),'inputs_sha256':sha(A/'inputs.json')}

# Preserve the earlier four-module audit rather than replacing its narrower claims.
old=A.parent/'audit'
old_owned={r['name']:r for r in read(old/'owned-axioms.json')['rows']}
old_fps={r['name']:r for r in read(old/'owned-expression-fingerprints.json')}
fps={r['name']:r for r in read(A/'owned-expression-fingerprints.json')}
assert all(owned[n]==r and fps[n]==old_fps[n] for n,r in old_owned.items())
def closure(name):
 pending=[name];seen=set()
 while pending:
  n=pending.pop()
  if n in seen:continue
  seen.add(n);pending.extend(edges[n]-seen)
 return seen
prefix='Concise.NativeScalarJointMeaning.'
fixed='Concise.NativeJointSpecificationCertificate.accepted'
literal='Concise.NativeJointSpecificationLiteral.certificate'
routes={}
for name in ['raw_of_guard_free_accepted','generic_of_guard_free_accepted','rules_sound','joint_sentence']:
 n=prefix+name;c=closure(n)
 if name=='joint_sentence':
  assert fixed in c and literal in c and 'Concise.NativeScalarJointGuardFree.certificate_guard_free' in c
 else:assert fixed not in c and literal not in c
 routes[n]={'axioms':sorted(computed[n]),'closure_size':len(c),'fixed_acceptance_present':fixed in c,'literal_certificate_present':literal in c}
summary['earlier_four_module_inventory_axioms_and_fingerprints_identical']=True
save(A/'routes.json',routes)
save(A/'summary.json',summary);print(json.dumps(summary))

