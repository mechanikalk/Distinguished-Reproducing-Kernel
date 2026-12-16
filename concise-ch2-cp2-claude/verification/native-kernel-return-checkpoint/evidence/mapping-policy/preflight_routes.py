"""Read-only source policy validation on the single fresh complete audit graph."""
from pathlib import Path
import json,hashlib,collections
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';D=Path(__file__).resolve().parent
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();proposal=read(D/'membership-route-proposal.json');raw=read(Y/'audit/full-graph.json');rows={r['name']:r for r in raw};hist={r['name'] for r in read(Y/'audit/historical-supplier-inventory.json')};cache={};results={}
assert len(rows)==len(raw)
for n,r in rows.items():
 if r['kind']=='quotient':assert not r['dependencies'] and not r['body_references']
 else:assert set(r['type_references'])|set(r['body_references'])<=set(r['dependencies']),n

def closure(root):
 if root in cache:return cache[root]
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  assert n in rows,n;seen.add(n);todo.extend(rows[n]['dependencies'])
 cache[root]=seen;return seen

def paths_to(root,targets):
 remaining=set(targets);todo=collections.deque([root]);parents={root:None};out={}
 while todo and remaining:
  n=todo.popleft()
  if n in remaining:
   chain=[];cursor=n
   while cursor is not None:chain.append(cursor);cursor=parents[cursor]
   out[n]=list(reversed(chain));remaining.remove(n)
  for child in rows[n]['dependencies']:
   if child not in parents:parents[child]=n;todo.append(child)
 assert not remaining
 return out
for root,s in proposal['routes'].items():
 reached=closure(root);hits=sorted(reached&hist);missing=sorted(set(s['required'])-reached);direct=sorted(set(s['direct_body'])-set(rows[root]['body_references']));fixed=sorted(set(s['forbidden'])&reached);prefix=sorted(n for n in reached if any(n.startswith(q) for q in s['forbidden_prefixes']));unexpected=sorted(set(hits)-{'Drk.FPL.CarriedAnchorFrame.companion._proof_1'}) if s['source_context_class']=='strict-entailment-or-stored-syntax' else []
 results[root]={'missing_required':missing,'missing_direct':direct,'forbidden_hits':fixed,'forbidden_prefix_hits':prefix,'historical_hits':hits,'historical_paths':paths_to(root,hits),'unexpected_strict_historical_hits':unexpected,'closure_count':len(reached)}
problems={n:r for n,r in results.items() if any(r[k] for k in ['missing_required','missing_direct','forbidden_hits','forbidden_prefix_hits','unexpected_strict_historical_hits'])}
out={'status':'passed' if not problems else 'failed-source-proposal-before-correction','proposal_sha256':sha(D/'membership-route-proposal.json'),'graph_sha256':sha(Y/'audit/full-graph.json'),'historical_inventory_sha256':sha(Y/'audit/historical-supplier-inventory.json'),'route_count':len(results),'routes':results,'scope':'Read-only route preflight on exported actual15-module graph. Terminal all-owned AX success is separate; no duplicate Lean execution.'}
p=D/'membership-route-proposal-preflight.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print('status',out['status'],'sha',sha(p))
for n,r in problems.items():print(n,{k:v for k,v in r.items() if k not in {'historical_hits','historical_paths','closure_count'} and v})
print('historical_hits',[(n,len(r['historical_hits'])) for n,r in results.items()])
