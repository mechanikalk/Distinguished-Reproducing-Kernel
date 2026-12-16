from pathlib import Path
from collections import deque,Counter
import hashlib,json
D=Path(__file__).resolve().parent;Z=D.parent;R=Z.parents[1];F=R/'verification/native-kernel-return-canonical-checkpoint';Y=R/'verification/work-native-kernel-return'
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
G={r['name']:r for r in read(D/'full-graph.json')};owners={r['name']:r for r in read(D/'owned-axioms.json')['rows']};actual=read(D/'historical-supplier-inventory.json');parent=read(F/'historical-supplier-inventory.json');oldrows={r['name']:r for r in parent+actual};old=set(oldrows)
fixed=set(read(F/'fixed-supplier-inventory.json'))|{'Concise.NativeAdjointKernelCore.'+n for n in ['overlapProof','certificate','overlap_accepted','kernel_accepted']}|{'Concise.NativeExpansionCore.certificate','Concise.NativeExpansionCore.accepted','Concise.NativeExpansionMembership.code','Concise.NativeExpansionMembership.code_accepted','Concise.NativeAdjointKernelMeaning.kernel_adjoint','Concise.NativeFiniteSumCore.variable_sum_accepted'}
def walk(root):
 reached=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in reached:continue
  reached.add(n);todo+=G[n]['dependencies']
 return reached
def path(root,target):
 q=deque([root]);prev={root:None}
 while q:
  n=q.popleft()
  if n==target:break
  for z in G[n]['dependencies']:
   if z in prev:continue
   k='TYPE' if z in G[n]['type_references'] else 'BODY' if z in G[n]['body_references'] else 'CONSTRUCTOR';prev[z]=(n,k);q.append(z)
 assert target in prev;out=[];n=target
 while prev[n]:
  p,k=prev[n];out.append({'from':p,'edge':k,'to':n});n=p
 return out[::-1]
rows=[]
for n,r in owners.items():
 reach=walk(n);hits=reach&old;fix=reach&fixed
 rows.append({'name':n,'module':r['module'],'kind':r['kind'],'historical_hits':sorted(hits),'fixed_hits':sorted(fix),'historical_paths':{s:path(n,s) for s in sorted(hits)},'fixed_paths':{s:path(n,s) for s in sorted(fix)},'full_dependency_count':len(reach)})
report={'status':'observed-awaiting-explicit-policy-review','graph_sha256':sha(D/'full-graph.json'),'axioms_sha256':sha(D/'owned-axioms.json'),'owners':193,'z_owned':sum(r['module']!='NativeSpecificationAssembly' for r in rows),'w_auxiliary_owned':sum(r['module']=='NativeSpecificationAssembly' for r in rows),'configured_historical_modules':12,'actually_imported_monitored_modules':len({r['module'] for r in actual}),'actual_historical_theorems':len(actual),'known_monitored_theorems':len(old),'historical_hit_owner_count':sum(bool(r['historical_hits']) for r in rows),'fixed_hit_owner_count':sum(bool(r['fixed_hits']) for r in rows),'rows':rows}
for name,data in [('route-diagnostics.json',report),('monitored-historical-supplier-inventory.json',[oldrows[n] for n in sorted(oldrows)]),('fixed-supplier-inventory.json',sorted(fixed))]:(D/name).write_text(json.dumps(data,indent=2)+'\n')
print({k:v for k,v in report.items() if k!='rows'})
print('fixed hit names',[(r['name'],len(r['fixed_hits'])) for r in rows if r['fixed_hits']])
print('historical groups',dict(Counter(tuple(r['historical_hits']) for r in rows if r['historical_hits'])))
