from pathlib import Path
import json,hashlib,collections
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
graph={r['name']:r for r in json.loads((D/'full-imported-graph.json').read_text())}
owned=json.loads((D/'owned-axioms.json').read_text());contracts=json.loads((D/'owned-contract.json').read_text());gates=json.loads((D/'all-owned-route-gates.json').read_text());specs=json.loads((D/'full-route-specs.json').read_text())
assert len(graph)>21000 and all(r['kind']!='missing' for r in graph.values())
assert len(owned['rows'])==len(contracts)==len(gates)==327
assert all(r['equal'] and r['builtin_axioms']==r['memoized_axioms'] for r in owned['rows'])
assert set(contracts)==set(gates)=={r['name'] for r in owned['rows']}
for r in owned['rows']:assert contracts[r['name']]=={'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms'])}
def walk(root):
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo.extend(graph[n]['dependencies'])
 return seen
def path(root,target):
 q=collections.deque([root]);previous={root:None}
 while q:
  n=q.popleft()
  if n==target:break
  for kind,key in [('type','type_references'),('body','body_references'),('constructor','dependencies')]:
   for z in graph[n][key]:
    if z not in previous:previous[z]=(n,kind);q.append(z)
 assert target in previous
 out=[];n=target
 while previous[n]:
  p,k=previous[n];out.append({'from':p,'edge':k,'to':n});n=p
 return out[::-1]
closures={n:walk(n) for n in contracts};owner_results=[]
for n,g in gates.items():
 reached=closures[n];hits=set(g['forbidden'])&reached;expected=set(g['diagnostic_expected_present'])
 assert hits==expected,(n,hits,expected)
 assert not [x for x in reached if any(x.startswith(p) for p in g['forbidden_prefixes'])],n
 if contracts[n]['module'] in ['Concise.NativeIdealCore','Concise.NativeUniquePairCore','Concise.NativeUniquePairCodecs','Concise.NativeCompanionCore']:
  assert contracts[n]['axioms']==[]
  assert not [x for x in reached if graph[x]['module'].startswith(('Mathlib.','Drk.'))]
 owner_results.append({'name':n,'passed':True,'diagnostic_expected_present':sorted(expected),'closure_size':len(reached)})
results=[]
for n,g in specs.items():
 reached=closures[n]
 assert set(g['required'])|set(g['external_required'])<=reached,(n,(set(g['required'])|set(g['external_required']))-reached)
 assert set(g['direct_body'])<=set(graph[n]['body_references']),(n,set(g['direct_body'])-set(graph[n]['body_references']))
 expected=set(g['diagnostic_expected_present']);assert set(g['forbidden'])&reached==expected
 assert not [x for x in reached if any(x.startswith(p) for p in g['forbidden_prefixes'])]
 results.append({'root':n,'passed':True,'diagnostic_only':g['diagnostic_only'],'diagnostic_kind':g.get('diagnostic_kind'),'diagnostic_present':sorted(expected),'diagnostic_paths':{x:path(n,x) for x in expected},'required_present':g['required'],'external_required_present':g['external_required'],'direct_body_present':g['direct_body'],'forbidden_absent':sorted(set(g['forbidden'])-expected),'forbidden_prefixes_absent':g['forbidden_prefixes']})
result={'status':'passed','owned_count':327,'all_owned_exclusion_count':len(owner_results),'route_count':len(results),'ordinary_route_count':sum(not r['diagnostic_only'] for r in results),'diagnostic_route_count':sum(r['diagnostic_only'] for r in results),'numeric_helper_diagnostic_count':sum(r['diagnostic_kind']=='inherited-numeric-index-helper' for r in results),'datum_context_diagnostic_count':sum(r['diagnostic_kind']=='inherited-datum-existence-history' for r in results),'graph_sha256':sha(D/'full-imported-graph.json'),'axioms_sha256':sha(D/'owned-axioms.json'),'route_specs_sha256':sha(D/'full-route-specs.json'),'all_owned_gate_sha256':sha(D/'all-owned-route-gates.json'),'all_owned_results':owner_results,'routes':results,'scope':'Full checked type/body/constructor closure; all16 historical frame theorem suppliers monitored. Generic entailments have no fixed companion proof supplier. Exact numeric index and existing datum context dependencies remain explicit.'}
(D/'routes.json').write_text(json.dumps(result,indent=2)+'\n');print({k:v for k,v in result.items() if k not in ('all_owned_results','routes')})
