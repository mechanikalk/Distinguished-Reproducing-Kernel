#!/usr/bin/env python3
"""Generate/validate editorial roles with compiled Lean dependency evidence.

Run the Lean exporter first. --annotate only adds/removes our own comment
lines; it never edits a declaration, proof, or existing comment.
"""
from pathlib import Path
import argparse,collections,csv,hashlib,io,json,re
root=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser()
parser.add_argument('--annotate',action='store_true')
parser.add_argument('--dependencies',default='docs/lean-review-compiled-dependencies.json')
args=parser.parse_args()
spec=json.loads((root/'docs/lean-review-role-spec.json').read_text())
index=[{k: row[k] for k in ('path','module','kind','name','line')} for row in csv.DictReader((root/'output/pdf/lean-review-guide/declaration-index.tsv').open(),delimiter='\t')]
compiled=json.loads((root/args.dependencies).read_text())
by_module=collections.defaultdict(list)
for c in compiled:by_module[c['module'].split('.')[-1]].append(c)
known={};rows=[]
for d in index:
 key=d['module']+'.'+d['name']
 matches=[c for c in by_module[d['module']] if c['name'].endswith('.'+d['name'])]
 if len(matches)!=1:raise ValueError((key,[c['name'] for c in matches]))
 c=matches[0];known[c['name']]=key
 rule=spec['declarations'].get(key)
 module_rule=spec['modules'][d['module']]
 role=rule['role'] if rule else module_rule['default_role']
 why=rule['reason'] if rule else f"Supporting material for {module_rule['purpose']}." if role=='SUPPORT' else module_rule['purpose'].capitalize()+'.'
 rows.append(dict(d,id=key,qualified_name=c['name'],role=role,reason=why,
   formal_status='proved with signature inputs' if d['kind'] in ('theorem','lemma') else 'definition / interface / instance',
   line=int(d['line'])))
assert set(spec['declarations'])<={r['id'] for r in rows},set(spec['declarations'])-{r['id'] for r in rows}
assert set(spec['modules'])=={r['module'] for r in rows}
# Collapse compiler-generated projections/recursors/auxiliaries to their
# longest named declaration owner. Retain unindexed locals explicitly.
def owner(n):
 if n in known:return known[n]
 candidates=[p for p in known if n.startswith(p+'.')]
 return known[max(candidates,key=len)] if candidates else None
body=collections.defaultdict(set);types=collections.defaultdict(set);extra=collections.defaultdict(set)
for c in compiled:
 source=owner(c['name'])
 if source is None:continue
 for field,dest in [('body_references',body),('type_references',types)]:
  for dep in c[field]:
   target=owner(dep)
   if target and target!=source:dest[source].add(target)
   elif target is None:extra[source].add(dep)
body_users=collections.defaultdict(set);type_users=collections.defaultdict(set)
for key,values in body.items():
 for dep in values:body_users[dep].add(key)
for key,values in types.items():
 for dep in values:type_users[dep].add(key)
for r in rows:
 key=r['id']
 r.update(body_dependencies=sorted(body[key]),type_dependencies=sorted(types[key]),
          body_users=sorted(body_users[key]),type_users=sorted(type_users[key]),
          unindexed_local_references=sorted(extra[key]))
 r['use_status']='library body reference' if r['body_users'] else 'signature reference only' if r['type_users'] else 'no named active-library consumer'
# New labels must be comments only, and remain reproducible/idempotent.
annotation=re.compile(r'^-- Review(?: role| setup):[^\n]*\n',re.M)
for path in sorted({r['path'] for r in rows}):
 p=root/path
 old=p.read_text();base=annotation.sub('',old)
 subset=[r for r in rows if r['path']==path]
 # Locate declarations after removing only our own annotation lines.
 clean=[];i=0;depth=0;string=False
 while i<len(base):
  if depth:
   if base[i:i+2]=='/-':depth+=1;clean.extend('  ');i+=2
   elif base[i:i+2]=='-/':depth-=1;clean.extend('  ');i+=2
   else:clean.append('\n' if base[i]=='\n' else ' ');i+=1
  elif not string and base[i:i+2]=='/-':depth=1;clean.extend('  ');i+=2
  elif not string and base[i:i+2]=='--':
   j=base.find('\n',i);j=len(base) if j<0 else j;clean.extend(' '*(j-i));i=j
  else:
   if base[i]=='"' and (i==0 or base[i-1]!='\\'):string=not string
   clean.append(base[i]);i+=1
 clean=''.join(clean)
 inserts={}
 for r in subset:
  pat=re.compile(r'^[ \t]*(?:(?:@\[[^\]]*\]|noncomputable|private|protected|unsafe|partial)\s+)*(?:def|theorem|lemma|structure|inductive|abbrev|instance|axiom)\s+'+re.escape(r['name'])+r'(?=[\s:({\[])',re.M)
  found=list(pat.finditer(clean))
  if len(found)!=1:raise ValueError((r['id'],len(found)))
  at=found[0].start();inserts[at]=f"-- Review role: {r['role']} | {r['id']}\n"
 new='-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md\n'
 pos=0
 for at,label in sorted(inserts.items()):new+=base[pos:at]+label;pos=at
 new+=base[pos:]
 assert annotation.sub('',new)==base
 if args.annotate:p.write_text(new)
 actual=p.read_text()
 for r in subset:
  marker=f"-- Review role: {r['role']} | {r['id']}\n"
  if marker not in actual:raise ValueError(f'Missing source label: {r["id"]}; run --annotate')
  r['line']=actual[:actual.index(marker)+len(marker)].count('\n')+1
  r['label_line']=r['line']-1
# Semantic path witnesses: references, not a claim of logical indispensability.
def path_to(start,target):
 queue=collections.deque([(start,[start])]);seen={start}
 while queue:
  node,path=queue.popleft()
  if node==target:return path
  for nxt in sorted(body[node]):
   if nxt not in seen:seen.add(nxt);queue.append((nxt,path+[nxt]))
 return None
evidence={}
for target in ['RecursiveResponse.AdmittedVariation.iterate','RecursiveResponse.transport','KernelGeometryBridge.actual_hasFDerivAt_of_twoTerm_action','KernelGeometryBridge.admitted_variation_iterate_of_twoTerm_action']:
 evidence[target]={'body_users':sorted(body_users[target]),'type_users':sorted(type_users[target]),
  'from_joint_recursive_consequences':path_to('ConjunctiveReturn.joint_recursive_consequences',target),
  'from_measure_bridge':path_to('KernelGeometryMeasure.recursive_maintained_geometry',target),
  'from_C7_contradiction':path_to('JointResponse.kernel_defect_of_not_c7_twoTerm',target),
  'from_dimension_implication':path_to('C7Euler.boundary_selection_of_return_c7',target)}
cards=json.loads((root/'output/pdf/lean-review-guide/review-index.json').read_text())
assert len(cards)==len(spec['steps'])==37
for c in cards:
 role=spec['steps'][str(c['step'])]
 if 'logic_roles' in role:assert len(role['logic_roles'])==len(c['logic_lines']),(c['step'],len(c['logic_lines']))
counts=collections.Counter(r['role'] for r in rows)
result={'scope':spec['scope'],'legend':spec['legend'],'notes':spec['notes'],
 'method':'Editorial classification from the mathematical interfaces and existing claim audit, with references extracted from compiled Lean declaration types and proof/definition bodies. Generated auxiliaries are attributed to their longest named owner. Module imports alone are not calls. Remaining unnamed local constants are retained separately.',
 'declaration_count':len(rows),'module_count':len(spec['modules']),'counts':dict(counts),
 'steps':spec['steps'],'step05_evidence':evidence,'declarations':rows,
 'source_hashes':{r['path']:hashlib.sha256((root/r['path']).read_bytes()).hexdigest() for r in rows},
 'compiled_export_sha256':hashlib.sha256((root/args.dependencies).read_bytes()).hexdigest()}
direct_audit=root/'docs/lean-direct-route-audit.json'
if direct_audit.exists():
 result['direct_dimension_route']=json.loads(direct_audit.read_text())
(root/'docs/lean-review-roles.json').write_text(json.dumps(result,indent=2)+'\n')
fields=['id','role','formal_status','path','line','qualified_name','use_status','body_users','type_users','reason']
s=io.StringIO();w=csv.DictWriter(s,fieldnames=fields,delimiter='\t');w.writeheader()
for r in rows:w.writerow({k:'; '.join(r[k]) if isinstance(r[k],list) else r[k] for k in fields})
(root/'docs/lean-review-roles.tsv').write_text(s.getvalue())
text=['# Roles in the active Lean argument and review paper\n',spec['scope']+'\n',
'This is a reading and dependency guide. Roles do not change any theorem, hypothesis, definition, or proof status. A support result can be required by its callers. An exported result can have no library callers and still be worth keeping.\n',
'## Labels\n','| Label | Meaning |','| --- | --- |']
text += [f'| **{k}** | {v} |' for k,v in spec['legend'].items()]
text += ['\n## Recommended reading\n','Read Steps 01-04 for the datum and actual recursion, then 12-15 for the return invariant and Euler algebra. Step 34 describes optional target bookkeeping and the separate symmetry/Euler/determinant dimension route; its target interfaces are not mandatory prerequisites. Steps 18-19 and 23 retain the C7-based route. Step 11 is the fixed-measure normalization branch. Steps 07 and 16 explain the current actual-history derivation of balance and scalar conclusions.\n',
'The checked companion `output/pdf/kernel-state-tests/IsotropicSelection.lean` proves `dimension_two_from_existing_euler`: the established nonzero Euler quadratic, horizontal covariance and determinant-one flow for the same representation imply matrix dimension two. Complete horizontal factorization follows afterwards. No separate full-geometric-response or exhaustion premise occurs in this theorem. The companion is outside the active Drk import closure; connecting the supplied symmetry and determinant facts is the next task on that route.\n',
'Step 05 is SUPPORT: admitted curves and derivative transport support the recursive response proof. Ordinary state reproduction already appears in Step 04. The particular local two-term derivative wrapper is an available helper, not an added selection requirement.\n',
'Response retained in Sigma-prime is the actual successor component. It is not an assertion that every produced variation lies in a generated boundary line. A temporal state history and an algebra-generated response orbit are also different constructions. Neither belongs in the direct matrix theorem as an additional hypothesis.\n',
'## Compiler evidence for Step 05\n']
for key,v in evidence.items():
 text.append(f'**{key}**\n')
 text.append('Named body consumers: '+(', '.join(f'`{x}`' for x in v['body_users']) or 'none')+'.\n')
 if v['from_joint_recursive_consequences']:text.append('Actual-history path: '+' → '.join(f'`{x}`' for x in v['from_joint_recursive_consequences'])+'.\n')
 else:text.append('No compiled body-reference path from `joint_recursive_consequences` to this particular declaration.\n')
 text.append('A missing path describes this implementation; it does not prove that every mathematically possible proof can omit the concept.\n')
if 'direct_dimension_route' in result:
 text += ['\n## Direct route: existing suppliers, not new inputs\n',
 'The [compiled route audit](lean-direct-route-audit.json) finds no state-history, derivative-transport, produced-response, or C7 dependency in either the standalone scalar-return theorem or the direct matrix dimension theorem. This does not erase their actual signature inputs.\n',
 '| Item | Existing supplier | Treatment |','| --- | --- | --- |']
 for d in result['direct_dimension_route']['input_sources']:
  text.append(f'| {d["item"]} | {d["supplier"]} | {d["disposition"]} |')
text += ['\n## Review steps\n','| Step | Role | Reason |','| --- | --- | --- |']
for c in cards:
 d=spec['steps'][str(c['step'])];text.append(f'| {c["step"]:02d}. {c["title"]} | **{d["role"]}** | {d["reason"]} |')
text += ['\n## Module coverage\n','| Module | Declarations | Role counts |','| --- | ---: | --- |']
for module in sorted(spec['modules']):
 sub=[r for r in rows if r['module']==module];ct=collections.Counter(r['role'] for r in sub)
 text.append(f'| {module} | {len(sub)} | '+', '.join(f'{k}: {v}' for k,v in sorted(ct.items()))+' |')
text += ['\n## Every indexed declaration\n','The full [TSV index](lean-review-roles.tsv) and [JSON dependency record](lean-review-roles.json) include status, fully qualified names, paths, current source lines, and direct body/signature consumers. Anonymous instances and section setup are labelled SUPPORT at module level; compiler-generated constructors, projections and auxiliaries are grouped under their named owner.\n','| Declaration | Role | Definition or theorem | Source |','| --- | --- | --- | --- |']
for r in rows:text.append(f'| `{r["id"]}` | **{r["role"]}** | {r["formal_status"]} | [line {r["line"]}](../{r["path"]}#L{r["line"]}) |')
(root/'docs/lean-review-roles.md').write_text('\n'.join(text)+'\n')
print(json.dumps({'declarations':len(rows),'roles':dict(counts),'step05_evidence':evidence},indent=2))
