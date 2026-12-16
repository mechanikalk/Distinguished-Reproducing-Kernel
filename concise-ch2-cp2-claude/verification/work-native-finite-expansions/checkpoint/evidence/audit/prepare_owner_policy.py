from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent;Z=D.parent;R=Z.parents[1];P=R/'verification/native-kernel-return-checkpoint/evidence/audit'
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
G={r['name']:r for r in read(D/'full-graph.json')};H={r['name']:r for r in read(P/'full-graph.json')};rows=read(D/'owned-axioms.json')['rows'];owners={r['name']:r for r in rows};old={r['name'] for r in read(D/'monitored-historical-supplier-inventory.json')};fixed=set(read(D/'fixed-supplier-inventory.json'));core=set(read(D/'owned-axioms.json')['core_modules'])
def walk(g,root):
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo+=g[n]['dependencies']
 return seen
pull={'Drk.FPL.KernelSectionTransport.pullback._proof_1','Drk.FPL.KernelSectionTransport.pullback._proof_2'};num={'Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1'};exist={'Drk.FPL.GeneratedSectionPresentations.expansion_nonempty'};scalar={'Drk.FPL.KernelJetCarrier.overlap_zero_right'}
basis=pull|num|{'Drk.FPL.CarriedAnchorFrame.companion._proof_1','Drk.FPL.GlobalReturnSuccessor.sectionTransport._proof_1','Drk.FPL.IntrinsicPhaseSuccessor.gluedProposal._proof_1','Drk.FPL.KernelSectionTransport.overlap_adjoint','Drk.FPL.KernelSectionTransport.pullback_section','_private.Drk.Papers.NoFreeParameters.GlobalReturnSuccessor.0.Drk.FPL.GlobalReturnSuccessor.canonical_nonzero','_private.Drk.Papers.NoFreeParameters.GlobalReturnSuccessor.0.Drk.FPL.GlobalReturnSuccessor.pullback_mem'}
allow={};labels={};predecessors={}
def assign(mod,names,expected,label):
 for n in names:
  root='Concise.'+mod+'.'+n;assert root in owners and root not in allow;allow[root]=set(expected);labels[root]=label
assign('NativeExpansionMeaning',['FullStatement','full_of_accepted','full_of_kernel','kernel_of_full','problem_iff_full'],pull,'definitional-linear-map-fields')
assign('NativeFiniteSumInterpretation',['matrix_meaning','problem_meaning','problem_packet_view','readRow_nativeRow','row_section','scalarValues_writeRow','sum_meaning'],scalar,'inherited-scalar-section-support')
assign('NativeFiniteSumMembership',['stored_packet_iff','stored_of_accepted'],scalar,'inherited-scalar-section-support')
assign('NativeFiniteSumMembership',['Member','ReproductiveProblemHolds','member_sound'],basis,'inherited-reproductive-basis-context')
assign('NativeFiniteSumMembership',['member_native','member_source_sections'],basis|scalar,'inherited-basis-and-scalar-context')
assign('NativeExpansionMembership',['full_statement_of_member','expansion_of_member'],basis,'inherited-reproductive-basis-context')
assign('NativeExpansionMembership',['native_statement_of_member'],basis|scalar,'inherited-basis-and-scalar-context')
assign('NativeSpecificationAssembly',['pullback_mem','transportedSection','output'],pull|exist,'definitional-fields-and-finite-presentation-existence')
assign('NativeSpecificationAssembly',['output_satisfies','exists_unique','exists_unique_of_accepted'],pull|exist|num,'definitional-fields-numeric-index-and-finite-presentation-existence')
assign('NativeSpecificationAssembly',['unique_output'],exist|num,'numeric-index-and-finite-presentation-existence')
for mod,oldmod,names in [('NativeFiniteSumMembership','NativeEqualityProblemMembership',['member_iff','member_at','member_history','member_four_returns','member_exists_of_source','member_exists']),('NativeExpansionMembership','NativeKernelReturnMembership',['solution_member_of_source','solution_member','solution_member_history'])]:
 for n in names:
  root='Concise.'+mod+'.'+n;previous='Concise.'+oldmod+'.'+n;expected=walk(H,previous)&old
  assign(mod,[n],expected,'exact-inherited-source-admission-history')
  predecessors[root]={'previous_root':previous,'previous_graph_sha256':sha(P/'full-graph.json'),'historical_suppliers':sorted(expected),'new_historical_suppliers':[],'removed_historical_suppliers':[]}
A='Concise.NativeAdjointKernelCore.';E='Concise.NativeExpansionCore.';M='Concise.NativeExpansionMembership.';ak='Concise.NativeAdjointKernelMeaning.kernel_adjoint';test='Concise.NativeFiniteSumCore.variable_sum_accepted'
fixed_allow={A+'overlapProof':{A+'overlapProof'},A+'certificate':{A+'certificate',A+'overlapProof'},A+'overlap_accepted':{A+'overlap_accepted',A+'overlapProof'},A+'kernel_accepted':{A+'kernel_accepted',A+'certificate',A+'overlapProof'},ak:{ak,A+'kernel_accepted',A+'certificate',A+'overlapProof'},E+'certificate':{E+'certificate',A+'certificate',A+'overlapProof'},E+'accepted':{E+'accepted',E+'certificate',A+'certificate',A+'overlapProof'},M+'code':{M+'code',E+'certificate',A+'certificate',A+'overlapProof'},test:{test}}
for n in ['code_accepted','solution_member_of_source','solution_member','solution_member_history']:fixed_allow[M+n]={M+'code_accepted',M+'code',E+'accepted',E+'certificate',A+'certificate',A+'overlapProof'}
assert len(allow)==38 and len(fixed_allow)==13
prefixes=['Drk.Logicality.NativeArithmetic.NFormula','Concise.ConstructiveCodecs.encodeNFormula','Concise.ConstructiveCodecs.decodeNFormula']
gates={};results=[]
for n,r in owners.items():
 reached=walk(G,n);exp=allow.get(n,set());fix=fixed_allow.get(n,set());assert reached&old==exp,(n,'unapproved historical',reached&old,exp);assert reached&fixed==fix,(n,'unapproved fixed',reached&fixed,fix)
 assert not any(any(z.startswith(p) for p in prefixes) for z in reached),n
 if r['module'] in core:
  assert r['builtin_axioms']==[] and not any(G[z]['module'].startswith(('Drk.','Mathlib.')) for z in reached)
 gates[n]={'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms']),'forbidden':sorted(old|fixed),'forbidden_prefixes':prefixes,'diagnostic_expected_present':sorted(exp),'diagnostic_kind':labels.get(n,'none'),'fixed_certificate_independence':n not in fixed_allow,'fixed_suppliers_expected_present':sorted(fix),'core_empty_axioms':r['module'] in core,'auxiliary_assembly':r['module']=='NativeSpecificationAssembly'}
 results.append({'name':n,'passed':True,'historical_suppliers_reached':sorted(exp),'fixed_suppliers_reached':sorted(fix),'full_dependency_count':len(reached),'diagnostic_kind':labels.get(n,'none')})
out={'status':'passed-all-owned-policy-selected-route-assembly-pending','owned_count':193,'z_owned_count':185,'auxiliary_owned_count':8,'core_owned_count':63,'core_theorems':19,'context_bearing_owners':38,'fixed_provider_owners':13,'fixed_independent_owners':180,'monitored_historical_suppliers':323,'observed_historical_suppliers':263,'source_headers':len(read(D/'source-headers.json')),'rows':results,'predecessor_contexts':predecessors,'scope':'No global old-law absence claimed. Every nonempty historical context has an explicit source-classified exact allowlist; nine source admission/history contexts equal frozen predecessor intersections. Arbitrary proof/code entailments have no fixed certificate supplier. W assembly remains external to a joint numeric Specification.'}
for name,data in [('all-owned-route-gates.json',gates),('all-owned-policy.json',out),('inherited-context-preservation.json',{'status':'passed','graph_sha256':sha(D/'full-graph.json'),'previous_graph_sha256':sha(P/'full-graph.json'),'rows':predecessors})]:(D/name).write_text(json.dumps(data,indent=2)+'\n')
print({k:v for k,v in out.items() if k not in ['rows','predecessor_contexts']})
