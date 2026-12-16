from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;P=D.parent/'checkpoint';A=P/'evidence/audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
m=read(P/'manifest.json')
for p,h in m['files'].items():assert sha(P/p)==h,p
raw=read(A/'full-graph.json');completed=[];omitted=[]
for row in raw:
 deps=set(row['dependencies'])|set(row['type_references'])|set(row['body_references'])
 omitted.extend({'source':row['name'],'dependency':n} for n in sorted(deps-set(row['dependencies'])))
 completed.append({**row,'dependencies':sorted(deps)})
old={r['name']:r for r in raw};new={r['name']:r for r in completed}
assert all(n in new for r in completed for n in r['dependencies'])
def closure(nodes,n):
 seen=set();todo=[n]
 while todo:
  name=todo.pop()
  if name in seen:continue
  seen.add(name);todo.extend(nodes[name]['dependencies'])
 return seen
changed=[]
for r in read(A/'owned-axioms.json')['rows']:
 c=closure(new,r['name']);b=closure(old,r['name'])
 assert sorted(n for n in c if new[n]['kind']=='axiom')==sorted(r['builtin_axioms'])==sorted(r['memoized_axioms'])
 if c!=b:changed.append({'name':r['name'],'added_nodes':sorted(c-b),'removed_nodes':sorted(b-c)})
routes=read(A/'selected-routes.json')
for r in routes:
 c=closure(new,r['name']);assert len(c)==r['closure_count'] and sorted({new[n]['module'] for n in c})==r['modules']
(D/'completed-graph.json').write_text(json.dumps(completed,indent=2)+'\n')
report={'status':'passed-completed-type-body-closure-supplement','frozen_manifest_sha256':sha(P/'manifest.json'),'raw_graph_sha256':sha(A/'full-graph.json'),'completed_graph_sha256':sha(D/'completed-graph.json'),'method':'Union dependencies with exported type_references and body_references for every node.','omitted_raw_dependencies':omitted,'owned_closure_changes':changed,'owned_axiom_sets_unchanged':True,'selected_routes_unchanged':True,'owned_declarations':len(read(A/'compiled-inventory.json')),'selected_routes':len(routes),'graph_nodes':len(new),'completed_unique_edges':sum(len(r['dependencies']) for r in completed),'frozen_package_unchanged':True,'limit':'This supplements the preserved raw collector, whose quotient primitive branch omitted three exported type edges.'}
(D/'review.json').write_text(json.dumps(report,indent=2)+'\n')
files={p.name:sha(p) for p in sorted(D.iterdir()) if p.is_file() and p.name!='manifest.json'}
(D/'manifest.json').write_text(json.dumps({'status':report['status'],'files':files,'parent_manifest_sha256':sha(P/'manifest.json'),'original_written':False,'main_written':False},indent=2)+'\n')
print(json.dumps({'report':report,'manifest_sha256':sha(D/'manifest.json')},indent=2))
