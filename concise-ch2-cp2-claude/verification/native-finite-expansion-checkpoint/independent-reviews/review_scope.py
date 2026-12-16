"""Read-only source/scope and independent graph-policy replay. Writes only this review directory."""
from pathlib import Path
import hashlib,json
D=Path(__file__).parent;R=D.parents[3];Z=R/'verification/work-native-finite-expansions';A=Z/'audit';W=R/'verification/work-native-specification-assembly'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
g={r['name']:r for r in read(A/'full-graph.json')};ax=read(A/'owned-axioms.json');owners={r['name']:r for r in ax['rows']}
hist={r['name'] for r in read(A/'monitored-historical-supplier-inventory.json')};fixed=set(read(A/'fixed-supplier-inventory.json'))
gates=read(A/'all-owned-route-gates.json');proposal=read(D/'source-route-proposal.json')
assert len(g)==21438 and len(owners)==193 and len(hist)==323 and len(gates)==193
assert set(gates)==set(owners) and proposal['status']=='passed' and proposal['route_count']==36
assert proposal['graph_sha256']==sha(A/'full-graph.json')
for p,h in proposal['sources'].items():assert sha(Path(p))==h
def walk(graph,n):
 seen=set();todo=[n]
 while todo:
  a=todo.pop()
  if a in seen:continue
  assert a in graph,a
  seen.add(a);todo.extend(graph[a]['dependencies'])
 return seen
contexts=fixowners=core=0
for n,s in gates.items():
 c=walk(g,n); historical=c&hist; fixedhits=c&fixed
 assert historical==set(s['diagnostic_expected_present'])
 assert fixedhits==set(s['fixed_suppliers_expected_present'])
 assert set(s['forbidden'])==hist|fixed
 assert sorted(owners[n]['builtin_axioms'])==sorted(owners[n]['memoized_axioms'])==s['axioms']
 assert owners[n]['module']==s['module'] and owners[n]['kind']==s['kind']
 assert not any(k.startswith(p) for p in s['forbidden_prefixes'] for k in c)
 if s['fixed_certificate_independence']:assert not fixedhits
 if s['core_empty_axioms']:
  core+=1;assert not s['axioms'];assert not any(g[k]['module'].startswith(('Drk.','Mathlib.')) for k in c)
 contexts+=bool(historical);fixowners+=bool(fixedhits)
assert (contexts,fixowners,core)==(38,13,63)
for n,s in proposal['routes'].items():
 c=walk(g,n);assert set(s['required'])<=c;assert set(s['direct_body'])<=set(g[n]['body_references'])
 assert s['fixed_certificate_independence']==gates[n]['fixed_certificate_independence']
 if s['fixed_certificate_independence']:assert not c&fixed
pred=read(A/'inherited-context-preservation.json');pgpath=R/'verification/native-kernel-return-checkpoint/evidence/audit/full-graph.json'
pg={r['name']:r for r in read(pgpath)}
assert pred['previous_graph_sha256']==sha(pgpath) and len(pred['rows'])==9
for n,s in pred['rows'].items():
 assert s['previous_graph_sha256']==sha(pgpath)
 assert set(s['historical_suppliers'])==walk(pg,s['previous_root'])&hist==walk(g,n)&hist
 assert s['new_historical_suppliers']==s['removed_historical_suppliers']==[]
pull={'Drk.FPL.KernelSectionTransport.pullback._proof_1','Drk.FPL.KernelSectionTransport.pullback._proof_2'}
support=pull|{'Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1','Drk.FPL.GeneratedSectionPresentations.expansion_nonempty'}
assert walk(g,'Concise.NativeExpansionMeaning.full_of_accepted')&hist==pull
assert walk(g,'Concise.NativeSpecificationAssembly.exists_unique_of_accepted')&hist==support
assert not walk(g,'Concise.NativeFiniteSumMembership.accepted_sound')&(hist|fixed)
assert not walk(g,'Concise.NativeSpecificationAssembly.exists_unique_of_accepted')&fixed
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['all_actual_imported_modules_bound']
assert not run['main_files_written'] and not run['original_files_written']
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
for p,h in run['outputs'].items():assert sha(A/p)==h
def loc(p,needle):
 lines=p.read_text().splitlines();hits=[i+1 for i,l in enumerate(lines) if needle in l];assert len(hits)==1,(p,needle,hits)
 return {'path':str(p),'line':hits[0],'sha256':sha(p)}
claims=[
 ('finite_rows',loc(Z/'NativeFiniteSumSemantics.lean','def evalMatrix'), 'Every finite list of arbitrary complex-valued rows, including empty, is quantified. Binder substitutions preserve ambient hypotheses because the checker rejects any occurrence of a binder in guards or premises.'),
 ('actual_section_rows',loc(Z/'NativeFiniteSumInterpretation.lean','def NativeRow'), 'Rows contain actual carried scalar sections. The NativeMatrix conclusion equates entire section sums. The bidirectional bridge reconstructs every scalar row and uses injectivity; arbitrary nonscalar sections are not asserted equal from one origin value.'),
 ('whole_source_equivalence',loc(Z/'NativeExpansionMeaning.lean','theorem problem_iff_full'), 'The native Problem is equivalent to the complete source transport statement for every matrix, section and finite Expansion witness. Singleton coefficient-one rows recover the kernel identity; arbitrary lists and all finite presentations follow by termwise linearity and the witness property. No chosen presentation restriction is introduced.'),
 ('arbitrary_accepted',loc(Z/'NativeExpansionMeaning.lean','theorem full_of_accepted'), 'Any accepted proof of the exact full Problem gives whole-section transport via generic soundness. No fixed target proof or old transport theorem occurs; only two definitional pullback linear-map field proofs remain in the monitored closure.'),
 ('stored_complete_codes',loc(Z/'NativeFiniteSumMembership.lean','theorem stored_packet_iff'), 'Both actual numeric headers are recovered using natural-section injectivity, the complete Problem decoder and native interpretation. The arbitrary-code soundness route contains no monitored historical theorem or fixed supplier.'),
 ('all_content_history',loc(Z/'NativeFiniteSumMembership.lean','theorem member_history'), 'Source orbit, event, reproduction, complete formula/proof sections and every scalar register are retained. member_source_sections retains every original source index. Admission/history continue to depend on the old datum, with exactly the nine frozen predecessor historical intersections.'),
 ('shared_output',loc(W/'NativeSpecificationAssembly.lean','def output'), 'One companion determines one tangent generator, one returned kernel, one direction and the transport of all indexed sections. output_satisfies inserts that same companion/output into every source Specification conjunct.'),
 ('unique_whole_output',loc(W/'NativeSpecificationAssembly.lean','theorem unique_output'), 'Any two source Specification outputs are equal: arbitrary checked companion uniqueness identifies the companions, then all kernel/phase/direction fields agree and one existing finite presentation per index compares entire section values. No old output_unique or companion_unique theorem is used in this route.'),
 ('external_joint_result',loc(W/'NativeSpecificationAssembly.lean','theorem exists_unique_of_accepted'), 'Arbitrary accepted companion and finite-expansion certificates entail existence and uniqueness for the entire original Specification on an admitted source. This is an external Lean assembly theorem; it is not yet one joint encoded reproductive Problem or an elimination of source admission.'),
]
files=[A/'prepare_owner_policy.py',A/'all-owned-route-gates.json',A/'all-owned-policy.json',A/'inherited-context-preservation.json',A/'full-graph.json',A/'owned-axioms.json',A/'Audit-result.json',A/'inputs.json',A/'Helpers.log',A/'Helpers-result.json',A/'monitored-historical-supplier-inventory.json',A/'fixed-supplier-inventory.json',A/'generic-route-proposal.json',D/'prepare_proposal.py',D/'source-route-proposal.json']
out={'status':'passed','unresolved':[],'review_kind':'Independent source mathematics and read-only full imported TYPE/BODY graph-policy replay; no Lean audit rerun.',
 'reviewed_files':{str(p):sha(p) for p in files},'source_claims':[{ 'id':i,'location':l,'finding':f} for i,l,f in claims],
 'source_specification':loc(R/'Drk/Papers/NoFreeParameters/ReproductiveSpecificationSymmetry.lean','def Specification'),
 'checks':{'source_routes':36,'owned_routes':193,'contexts':38,'fixed_provider_owners':13,'fixed_independent_owners':180,'core_empty_axiom_owners':63,'exact_inherited_history_roots':9,'external_assembly_support':sorted(support)},
 'boundary':['Z ten modules and external W one module remain private and outside the fixed155 integration.', 'The whole Specification relation is assembled from two arbitrary checked clauses, but has no joint syntax, joint numeric certificate or joint native membership in this package.', 'Scalar/section-span definitions, complex-field semantics, source admission and prior reproductive history remain explicit dependencies. This is not foundation elimination or primitive realization coverage.', 'Noncompact kernels use the existing total complex inverse convention, including algebraic behavior at zero; no new analytic-domain theorem is claimed.'],
 'proposal_correction':'The preserved attempt-1 had three namespace-resolution mistakes only; exact required mathematical suppliers were corrected without proof or exclusion changes.',
 'main_writes':False,'original_writes':False,'full_selected_policy_review_pending':True}
p=D/'source-scope-independent-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'path':str(p),'sha256':sha(p),'status':out['status'],'checks':out['checks']},indent=2))
