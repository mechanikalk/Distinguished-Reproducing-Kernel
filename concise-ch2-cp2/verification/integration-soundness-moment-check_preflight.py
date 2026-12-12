from pathlib import Path
import ast,hashlib,importlib.util,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');D=Path('/private/tmp/CH2SoundnessConsumers');p=R/'scripts/check_concise.py'
s=importlib.util.spec_from_file_location('main_audit',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
rows=json.loads((D/'main-preflight.json').read_text());by={x['name']:x for x in rows}
certificate=m.certificate_route_audit(rows);construction=m.geometric_construction_audit(rows)
fn=next(x for x in ast.parse(p.read_text()).body if isinstance(x,ast.FunctionDef) and x.name=='numeric_soundness_audit')
specs=ast.literal_eval(next(x.value for x in fn.body if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='specs' for t in x.targets)))
modules=ast.literal_eval(next(x.value for x in fn.body if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='module_specs' for t in x.targets)))
def closure(root):
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  assert n in by,n;seen.add(n);todo.extend(by[n]['type_references']);todo.extend(by[n]['body_references'])
 return seen
for root,config in specs.items():
 req,forbidden,body=map(set,(config['required'],config['forbidden'],config['direct_body']))
 assert not (({root}|req|forbidden|body)-by.keys()),root
 reached=closure(root);assert req<=reached and not forbidden&reached and body<=set(by[root]['body_references']),(root,req-reached,forbidden&reached,body-set(by[root]['body_references']))
for mod,config in modules.items():
 owned=[x for x in rows if x['module']==mod];assert len(owned)==config['count']
 for row in owned:assert not set(config['forbidden'])&closure(row['name']),row['name']
report={'status':'passed-reference-preflight-only','certificate_routes':len(certificate),'construction_routes':len(construction['routes']),'numeric_routes':len(specs),'checker_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'axiom_audit':False,'scope':'Fresh compiled local type/body references only; no axiom results fabricated or claimed. Full audit remains required.'}
(D/'main-preflight-report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
