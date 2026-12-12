from pathlib import Path
from collections import deque
import json,hashlib
D=Path(__file__).resolve().parent;read=lambda n:json.loads((D/n).read_text())
raw=read('full-graph.json');by={r['name']:r for r in raw};owned=read('compiled-inventory.json')
checks=read('audit-name-checks.json');forbidden=set(checks['exclusions'])
extra={'Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis'}
prefixes=['Concise.ProjectionCoefficientSemantics.','Concise.ProjectionCoefficientCore.','Concise.ConstructiveCodecs.','Concise.SolutionMembership.']
rows=[];cache={}
def closure(root):
 if root not in cache:
  seen=set();todo=[root]
  while todo:
   n=todo.pop()
   if n in seen:continue
   seen.add(n);todo+=by[n]['dependencies']
  cache[root]=seen
 return cache[root]
def path(root,target):
 pred={root:None};todo=deque([root])
 while todo:
  n=todo.popleft()
  if n==target:break
  for edge in ['type_references','body_references','dependencies']:
   for c in by[n][edge]:
    if c not in pred:pred[c]=(n,edge);todo.append(c)
 assert target in pred
 out=[];n=target
 while pred[n]:
  parent,edge=pred[n];out.append({'from':parent,'edge':edge,'to':n});n=parent
 return list(reversed(out))
for n in owned:
 seen=closure(n);hits=seen&forbidden;ext=seen&extra;pre={x for x in seen if any(x.startswith(p) for p in prefixes)}
 rows.append({'root':n,'closure_count':len(seen),'forbidden_hits':sorted(hits),'prefix_hits':sorted(pre),'context_diagnostic':sorted(ext)})
out={'status':'provisional-full-graph-diagnostic-not-a-gate-pass','owned_count':len(owned),'full_graph_rows':len(raw),'rows':rows,'root_paths':{}}
selected=['Concise.NativeGeometryMembership.member_iff','Concise.NativeGeometryMembership.accepted_sound','Concise.NativeQuadranceMembership.full_statement_of_member','Concise.NativeQuadranceMembership.solution_member_history','Concise.NativeGeometryCarried.quadrance_spread_of_member','Concise.NativeGeometryCarried.packet_history']
for n in selected:
 r=next(x for x in rows if x['root']==n)
 out['root_paths'][n]={t:path(n,t) for t in r['forbidden_hits']+r['context_diagnostic']}
(D/'provisional-route-diagnostic.json').write_text(json.dumps(out,indent=2)+'\n')
for n in selected:
 r=next(x for x in rows if x['root']==n);print(n, r['forbidden_hits'],len(r['prefix_hits']),r['context_diagnostic'])
print('allhits',sorted(set().union(*(set(r['forbidden_hits']) for r in rows))))
