from pathlib import Path
from collections import Counter
import json,hashlib
D=Path(__file__).resolve().parent.parent;A=D/'audit';J=D.parent;L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
reviewed={};bind=lambda p:reviewed.update({str(p):sha(p)})
co=read(D/'source-cohort.json');mods=co['modules'];assert len(mods)==4
counts={}
for m,row in mods.items():
 B=D/row['build'];r=read(B/'result.json');i=read(B/'inputs.json')
 assert r['exit_code']==0 and r['bound_inputs_unchanged'] and r['inputs_sha256']==sha(B/'inputs.json')
 assert row['source_sha256']==r['source_sha256']==sha(D/(m+'.lean'))==sha(B/'source.lean')
 assert row['artifact_sha256']==r['artifact_sha256']==sha(D/(m+'.olean'))
 assert row['build_result_sha256']==sha(B/'result.json') and row['build_inputs_sha256']==sha(B/'inputs.json')
 helper='build_member.py' if m.endswith(('Code','Membership')) else 'build_meaning.py' if m.endswith('Meaning') else 'build.py'
 assert sha(B/'helper.py')==sha(D/helper)
 for p,h in i['files'].items():assert sha(Path(p))==h,p
 counts[row['build']+'_pins']=len(i['files'])
 if (B/'import-sidecars.json').exists():
  assert r['all_bound_sidecars_presence_hashes_unchanged']
  for sc in read(B/'import-sidecars.json'):
   p=Path(sc['path']);assert p.is_file()==sc['exists']
   if sc['exists']:assert sha(p)==sc['sha256']
 for p in [*B.iterdir(),D/(m+'.lean'),D/(m+'.olean'),D/helper]:
  if p.is_file():bind(p)
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0
assert r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal']
assert r['inputs_sha256']==sha(A/'inputs.json');i=read(A/'inputs.json')
for p,h in i['files'].items():assert sha(Path(p))==h,p
counts['audit_pins']=len(i['files'])
actual=read(A/'imported-modules.json');resolved=read(A/'resolved-imports.json');assert len(actual)==len(set(actual))==len(resolved)==5601
assert set(actual)=={v['module'] for v in resolved};roots=[Path(p) for p in i['LEAN_PATH'].split(':')]+[L/'lib/lean'];missing_source=[]
for row in resolved:
 rel=Path(row['module'].replace('.','/')+'.olean');p=next(root/rel for root in roots if (root/rel).is_file());assert str(p)==row['artifact'] and sha(p)==row['sha256']==i['files'][str(p)]
 if 'source' in row:assert sha(Path(row['source']))==row['source_sha256']==i['files'][row['source']]
 else:missing_source.append(row['module'])
side=read(A/'import-sidecars.json');sd={v['path']:v for v in side};assert len(sd)==len(side)==4*len(actual)
for row in resolved:
 for ext in ['.olean.private','.olean.server','.ilean','.ir']:
  p=Path(row['artifact']).with_suffix(ext);sc=sd[str(p)];assert p.is_file()==sc['exists'] and sc['module']==row['module']
  if sc['exists']:assert sha(p)==sc['sha256']==i['files'][str(p)]
assert sum(v['exists'] for v in side)==21930
checkpoint=J/'membership-checkpoint';manifest=read(checkpoint/'manifest.json')
for p,h in manifest['files'].items():assert sha(checkpoint/p)==h,p
ctx=J/'membership-audit/context-sets.json';assert sha(ctx)==sha(checkpoint/'audit/context-sets.json')
contexts={n:set(v) for n,v in read(ctx).items()}
for p in [ctx,checkpoint/'manifest.json',checkpoint/'audit/context-sets.json']:bind(p)
graw=read(A/'full-graph.json');g={v['name']:v for v in graw};assert len(g)==len(graw)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(e<=g.keys() and e==set(g[n]['dependencies']) for n,e in edges.items())
assert all(v['kind']!='missing' for v in g.values())
o={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert set(o)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in mods}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Classical.choice','Quot.sound'}
old={v['name'] for v in read(A/'imported-drk-theorem-inventory.json')};routes=read(A/'routes.json');assert set(routes)==set(o)
T='Concise.NativeJointConditionalHalving.';C='Concise.NativeJointConditionalHalvingCode.';E='Concise.NativeJointConditionalHalvingMeaning.';M='Concise.NativeJointConditionalHalvingMembership.'
member_groups={'Member':['source_state_type'],'member_iff':['admission_reproduction'],'solution_member':['admission_reproduction'],'solution_native':['scalar_readout'],'solution_full_native':['scalar_readout'],'solution_member_at':['orbit_admission'],'solution_history':['full_history'],'solution_source_sections':['source_sections','admission_reproduction'],'solution_four_returns':['four_return'],'solution_exists_of_source':['admission_reproduction']}
closures={}
for n,row in o.items():
 c=set();todo=[n]
 while todo:
  p=todo.pop()
  if p not in c:c.add(p);todo.extend(edges[p])
 closures[n]=c;ax=axes&c;route=routes[n]
 assert row['equal'] and set(row['builtin_axioms'])==set(row['memoized_axioms'])==ax
 assert route['dependency_count']==len(c) and set(route['axioms'])==ax
 assert set(route['direct_body_required'])<=set(g[n]['body_references'])
 groups=member_groups[n[len(M):]] if n.startswith(M) else ['none']
 assert route['historical_context_groups']==groups
 expected=set().union(*(contexts[k] for k in groups));assert old&c==expected==set(route['historical_suppliers_expected_present'])
 assert old-expected==set(route['historical_suppliers_forbidden_absent'])
 if n.startswith((T,C)):
  assert not ax and not any(g[p]['module'].startswith(('Mathlib','Drk')) for p in c)
 if n.startswith(C):assert not {T+'accepted',T+'geometric_accepted',T+'geometric_guard_accepted',E+'conditional_halving',E+'full_of_accepted'}&c
 if n.startswith(E):
  assert not any(p.startswith((C,M)) for p in c)
  assert ax==(axes if n[len(E):] in ['full_of_accepted','conditional_halving'] else set())
 if n==E+'full_of_accepted':assert not {T+'geometricCertificate',T+'geometric_accepted',T+'accepted',E+'conditional_halving'}&c
 if n==E+'conditional_halving':assert {T+'geometricCertificate',T+'geometric_accepted',E+'full_of_accepted'}<=c
 if n.startswith(M):
  assert ax==axes
  assert not {T+'accepted',T+'geometric_accepted',T+'geometric_guard_accepted',E+'conditional_halving',E+'full_of_accepted'}&c
  if n!=M+'Member':assert {C+'accepted',C+'code_accepted',C+'certificate',T+'geometricCertificate','Concise.NativeJointCertificateBuilders.mapRule'}<=c
for n in ['Concise.NativeJointOperatorCertificate.accepted','Concise.NativeJointOperatorCertificate.certificate','Concise.NativeJointQuarterTurnCertificate.accepted','Concise.NativeJointQuarterTurnCertificate.add_accepted','Concise.NativeJointQuarterTurnMeaning.square','Concise.NativeJointQuarterTurnMeaning.additive']:assert n not in g
s=read(A/'summary.json');assert s['status']=='passed' and s['owned_count']==len(o) and s['owned_theorems']==sum(v['kind']=='theorem' for v in o.values())
assert s['full_graph_nodes']==len(g) and s['union_edges']==sum(map(len,edges.values())) and s['selected_routes']==len(routes)
assert s['historical_context_policy_sha256']==sha(ctx) and s['upstream_membership_manifest_sha256']==sha(checkpoint/'manifest.json')
assert s['inputs_sha256']==sha(A/'inputs.json') and s['audit_result_sha256']==sha(A/'result.json')
for field in ['anisotropy_antecedent_retained','diagonal_nonzero_antecedent_retained','source_admission_retained']:assert s[field]
for field in ['unconditional_native_halving_proved','unconditional_native_anisotropy_proved','unconditional_native_diagonal_nonzero_proved','calculus_changed','primitive_existence_proved','scalar_field_reconstructed']:assert not s[field]
for p in [*A.iterdir(),D/'source-cohort.json',Path(__file__)]:
 if p.is_file():bind(p)
report={'status':'passed','unresolved':[],'reviewed_files':reviewed,'checks':{**counts,'actual_imports_reresolved':len(actual),'source_exceptions':missing_source,'actual_present_sidecars':21930,'actual_absent_sidecars':len(side)-21930,'owners':len(o),'theorems':sum(v['kind']=='theorem' for v in o.values()),'complete_graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),'routes':len(routes),'axiom_distribution':dict(Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in o.values()))},'source_findings':['Native raw certificate first proves nonzero-two implies additive halving/doubling/commutation using the existing selected denominator guard.','Anisotropy and diagonal nonzero remain explicit antecedents. Their guard proof assumes two=zero, computes the diagonal norm by an equation-only polynomial leaf, specializes anisotropy, and contradicts diagonal separation. No native rule changes.','Geometric certificate composes these implications using proof data, with kernel decide acceptance.','Full ops is exactly Anisotropic ops -> DiagonalNonzero ops -> Halving ops; generic meaning retains explicit ComplexInterpretation and arbitrary-proof separation.','Code uses exact Sum.inl rule mapping, finiteCombinedCodec and original infer union, then independently Boolean-rechecks the entire mapped conditional. Its closure excludes raw acceptance theorems.','Membership stores this exact conditional in the existing execution datum. source admission remains explicit; solution_full_native retains both geometric antecedents. No unconditional premise is asserted.'],'source_context_qualification':'Historical Drk output/admission/return/history theorems remain reachable only according to the exact preexisting membership context inventories. Their presence is retained execution infrastructure, not proof of the new closed raw conditional or its geometric antecedents. Raw/code and all generic Meaning declarations have zero historical Drk theorem suppliers.','scope_limits':['No unconditional native H, anisotropy, diagonal separation or primitive source existence is established.','No scalar-field reconstruction, foundational discharge, whole-datum uniqueness or changed native inference rule.','The source exception is toolchain Lake.Util.Casing, bound by primary and sidecar artifact hashes rather than an available Lean source.','No Lean rebuild or source mutation during this independent review.']}
p=D/'reviews/foundation-status-independent-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'path':str(p),'sha256':sha(p),'checks':report['checks']}))
