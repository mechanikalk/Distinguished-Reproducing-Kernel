from pathlib import Path
import json,hashlib,collections
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
raw=json.loads((D/'full-graph.json').read_text()); graph={r['name']:r for r in raw}
provisional=not (D/'owned-axioms.json').exists()
owned=([graph[n] for n in json.loads((D/'compiled-inventory.json').read_text())] if provisional else json.loads((D/'owned-axioms.json').read_text())['rows'])
old=set(json.loads((D/'old-frame-theorems.json').read_text()))
helper='Drk.FPL.CarriedAnchorFrame.companion._proof_1'
fixed={'Concise.NativeCompanionCore.certificate','Concise.NativeCompanionCore.accepted','Concise.NativeCompanionMembership.code','Concise.NativeCompanionMembership.code_accepted'}
def walk(root):
 seen=set(); todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo.extend(graph[n]['dependencies'])
 return seen
def path(root,target):
 q=collections.deque([root]);prev={root:None}
 while q:
  n=q.popleft()
  if n==target:break
  row=graph[n]
  for kind,key in [('type','type_references'),('body','body_references'),('constructor','dependencies')]:
   for z in row[key]:
    if z not in prev:prev[z]=(n,kind);q.append(z)
 if target not in prev:return None
 out=[];n=target
 while prev[n]:
  p,k=prev[n];out.append({'from':p,'edge':k,'to':n});n=p
 return list(reversed(out))
rows=[]
for r in owned:
 reached=walk(r['name']); hits=sorted(reached&old); f=sorted(reached&fixed)
 rows.append({'name':r['name'],'module':r['module'],'kind':r['kind'],'old_frame_hits':hits,'fixed_companion_hits':f,'old_frame_paths':{n:path(r['name'],n) for n in hits}})
(D/('owned-closure-diagnostics-provisional.json' if provisional else 'owned-closure-diagnostics.json')).write_text(json.dumps({'status':'measured-not-yet-gated','graph_sha256':sha(D/'full-graph.json'),'old_frame_theorems':sorted(old),'rows':rows},indent=2)+'\n')
for mod,rs in __import__('itertools').groupby(sorted(rows,key=lambda r:r['module']),key=lambda r:r['module']):
 rs=list(rs);print(mod,len(rs),collections.Counter(tuple(r['old_frame_hits']) for r in rs))
for r in rows:
 if r['kind']=='theorem' and not r['name'].startswith('_private.'):
  print(r['name'],len(r['old_frame_hits']),'FIXED',len(r['fixed_companion_hits']))
