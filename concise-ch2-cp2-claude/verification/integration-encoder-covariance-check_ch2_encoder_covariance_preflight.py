from pathlib import Path
import ast,json,hashlib,importlib.util
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');p=R/'scripts/check_concise.py';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();spec=importlib.util.spec_from_file_location('check_concise_current',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
rows=json.loads(Path('/private/tmp/CH2EncoderCovariancePreflight.json').read_text());by={x['name']:x for x in rows};report={'status':'passed','scope':'Fresh complete compiled local-reference preflight only. No axiom metadata is synthesized and no axiom audit is claimed; full main audit remains required.','certificate_routes':m.certificate_route_audit(rows),'construction_routes':m.geometric_construction_audit(rows)}
def specs(func,names):
 tree=ast.parse(p.read_text());f=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name==func);body=[]
 for n in f.body:
  if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='result':break
  body.append(n)
 body.append(ast.Return(value=ast.Tuple(elts=[ast.Name(id=n,ctx=ast.Load()) for n in names],ctx=ast.Load())))
 f.body=body;env={};exec(compile(ast.fix_missing_locations(ast.Module(body=[f],type_ignores=[])),'preflight_specs','exec'),env);return env[func](rows)
def verify(routes,forbidden):
 result={}
 for root,required in routes.items():
  assert ({root}|required|forbidden)<=by.keys(),(root,({root}|required|forbidden)-by.keys());seen=set();pending=[root]
  while pending:
   name=pending.pop()
   if name in seen:continue
   seen.add(name);pending+=by[name]['type_references']+by[name]['body_references']
  assert required<=seen,(root,'missing',required-seen);assert not forbidden&seen,(root,'forbidden',forbidden&seen)
  result[root]={'local_dependency_count':len(seen),'required_present':sorted(required),'forbidden_absent':sorted(forbidden)}
 return result
x,y,fx,fy=specs('checker_replacement_audit',['executable_routes','equivalence_routes','executable_forbidden','equivalence_forbidden']);report['checker_executables']=verify(x,fx);report['checker_equivalences']=verify(y,fy)
x,y,f=specs('membership_implementation_audit',['definitions','equivalences','old_implementation']);report['membership_definitions']=verify(x,f);report['membership_equivalences']=verify(y,set())
x,y,z,f,b=specs('witness_implementation_audit',['codes','bridges','consumers','forbidden_code','direct_body'])
report['witness_codes']=verify(x,f);report['witness_equivalences']=verify(y,set());report['witness_consumers']=verify(z,set())
for n,required in b.items(): assert required <= set(by[n]['body_references']),(n,'missing direct body')
report['witness_direct_body']= {n:sorted(v) for n,v in b.items()}
report['source_sha256']={str(q.relative_to(R)):sha(q) for q in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]};report['audit_script_sha256']=sha(p);report['export_sha256']=sha(Path('/private/tmp/CH2EncoderCovariancePreflight.json'));out=R/'verification/integration-encoder-covariance-preflight.json';out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':'passed','certificate':len(report['certificate_routes']),'construction':len(report['construction_routes']['routes']),'checker_executables':len(report['checker_executables']),'checker_equivalences':len(report['checker_equivalences']),'membership_definitions':len(report['membership_definitions']),'membership_equivalences':len(report['membership_equivalences'])}))
