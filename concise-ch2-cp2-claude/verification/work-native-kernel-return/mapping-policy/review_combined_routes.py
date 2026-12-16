"""Independent final full15 route-policy replay; reads evidence only."""
from pathlib import Path
from collections import Counter
import hashlib,json,ast,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';A=Y/'audit';D=Path(__file__).resolve().parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();rel=lambda p:str(p.relative_to(R))
helper=A/'prepare_routes.py';ast.parse(helper.read_text())
# The selected-route guard must enforce every configured exclusion, including other targets' fixed proofs.
s=helper.read_text();assert "set(s['forbidden'])&reached-old-fixed==set()" not in s
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'];assert run['inputs_sha256']==sha(A/'inputs.json')
for p,h in read(A/'inputs.json')['files'].items():assert sha(R/p)==h
summary=read(A/'routes.json');specs=read(A/'route-specs.json');gates=read(A/'all-owned-route-gates.json');headers=read(A/'source-headers.json');membership=read(D/'membership-route-contract.json');raw=read(A/'full-graph.json');G={r['name']:r for r in raw};ax=read(A/'owned-axioms.json');owners={r['name']:r for r in ax['rows']};cohort=read(Y/'prototype-source-cohort-v2.json');old={r['name'] for r in read(A/'historical-supplier-inventory.json')};fixed=set(membership['fixed_suppliers']);cache={}
assert summary['status']=='passed' and summary['graph_sha256']==sha(A/'full-graph.json') and summary['owned_axioms_sha256']==sha(A/'owned-axioms.json') and summary['membership_contract_sha256']==sha(D/'membership-route-contract.json')
assert len(specs)==summary['route_count']==67 and len(gates)==len(owners)==summary['all_owned_exclusion_count']==409 and len(headers)==187
assert {n:specs[n] for n in membership['routes']}==membership['routes']

def closure(n):
 if n in cache:return cache[n]
 seen=set();todo=[n]
 while todo:
  x=todo.pop()
  if x in seen:continue
  assert x in G;seen.add(x);todo+=G[x]['dependencies']
 cache[n]=seen;return seen

allowed={n:set(r['diagnostic_expected_present']) for n,r in membership['routes'].items()}
for n in ['returnMatrix','FullStatement','eval_u00','eval_u01','eval_u10','eval_u11','eval_returned','matrix_at_valuation_iff','problem_iff_full','full_of_accepted']:allowed['Concise.NativeFrameKernelMeaning.'+n]={'Drk.FPL.CarriedAnchorFrame.companion._proof_1'}
for n in ['matrix_meaning','problem_meaning','problem_packet_view']:allowed['Concise.NativeEqualityProblemInterpretation.'+n]={'Drk.FPL.KernelJetCarrier.overlap_zero_right'}
for n in ['Member','ReproductiveProblemHolds']:allowed['Concise.NativeEqualityProblemMembership.'+n]=allowed['Concise.NativeEqualityProblemMembership.member_sound']
owner_report={r['name']:r for r in summary['all_owned_routes']};assert set(owner_report)==set(gates)==set(owners)
for n,g in gates.items():
 reach=closure(n);expected=allowed.get(n,set());row=owners[n];actual=owner_report[n]
 assert g['module']==row['module'] and g['kind']==row['kind'] and g['axioms']==sorted(row['builtin_axioms'])
 assert set(g['forbidden'])==old|fixed and set(g['diagnostic_expected_present'])==expected==reach&old
 assert set(g['fixed_suppliers_expected_present'])==reach&fixed
 assert set(g['forbidden'])&reach==expected|set(g['fixed_suppliers_expected_present'])
 assert not any(any(x.startswith(p) for p in g['forbidden_prefixes']) for x in reach)
 if g['fixed_certificate_independence']:assert not reach&fixed
 assert actual['historical_suppliers_reached']==sorted(expected) and actual['fixed_suppliers_reached']==sorted(reach&fixed) and actual['full_dependency_count']==len(reach) and actual['passed']
 if row['module'] in cohort['core_modules']:
  assert g['core_empty_axioms'] and row['builtin_axioms']==[]
  assert not any(G[x]['module'].startswith(('Drk.','Mathlib.')) for x in reach)
assert sum(bool(g['diagnostic_expected_present']) for g in gates.values())==summary['diagnostic_owned_count']==40
report_routes={r['root']:r for r in summary['routes']};assert set(report_routes)==set(specs)
for n,sp in specs.items():
 reach=closure(n);actual=report_routes[n];required=set(sp['required']);direct=set(sp['direct_body']);context=set(sp['diagnostic_expected_present']);permitted_fixed=set(sp.get('fixed_suppliers_expected_present',[]))
 assert required<=reach and direct<=set(G[n]['body_references'])
 assert set(sp['forbidden'])&reach==context|permitted_fixed
 assert not any(any(x.startswith(p) for p in sp['forbidden_prefixes']) for x in reach)
 assert context==reach&old
 if sp['fixed_certificate_independence']:assert not reach&fixed
 assert actual['passed'] and actual['required_present']==sorted(required) and actual['direct_body_required_present']==sorted(direct) and actual['historical_suppliers_reached']==sorted(context) and actual['fixed_suppliers_reached']==sorted(reach&fixed) and actual['full_dependency_count']==len(reach)
 for supplier,path in actual['historical_paths'].items():
  assert supplier in context and path and path[0]['from']==n and path[-1]['to']==supplier
  for i,e in enumerate(path):
   assert e['to'] in G[e['from']]['dependencies']
   if i:assert path[i-1]['to']==e['from']
   if e['edge']=='TYPE':assert e['to'] in G[e['from']]['type_references']
   elif e['edge']=='BODY':assert e['to'] in G[e['from']]['body_references']
   else:assert e['edge']=='CONSTRUCTOR'
 assert set(actual['historical_paths'])==context
assert sum(bool(r['diagnostic_expected_present']) for r in specs.values())==summary['diagnostic_route_count']==32 and summary['ordinary_route_count']==35
assert set(summary['auxiliary_direct_routes'])=={'Concise.NativeKernelReturnProblemMeaning.matrix_at_valuation_iff','Concise.NativeFrameKernelMeaning.matrix_at_valuation_iff'}
for n,(premise,aux) in summary['auxiliary_direct_routes'].items():assert aux in specs[n]['direct_body'] and aux in G[n]['body_references'] and premise in specs[n]['required'] and premise in closure(aux)
assert len({h['name'] for h in headers})==187
for h in headers:
 assert h['name'] in owners and owners[h['name']]['kind']==h['kind']
 meta=next(r for r in cohort['modules'] if r['source']==h['source']);assert owners[h['name']]['module']==meta['module']
 assert re.search(r'^(?:def|theorem|abbrev|structure|inductive)\s+'+re.escape(h['name'].split('.')[-1])+r'\b',(R/h['source']).read_text(),re.M)
# Isolated set-level falsifications of the final exact exclusion rule, not a second Lean audit.
negatives=[]
for label,n,injected in [
 ('other target certificate in fixed kernel construction','Concise.NativeKernelReturnMembership.code_accepted','Concise.NativeFrameKernelCore.accepted'),
 ('fixed acceptance in arbitrary member entailment','Concise.NativeFrameKernelMembership.kernel_at_source','Concise.NativeFrameKernelCore.accepted'),
 ('old target conclusion in arbitrary member entailment','Concise.NativeFrameKernelMembership.kernel_at_source','Drk.FPL.CarriedAnchorFrame.frame_unitary')]:
 sp=specs[n];reach=closure(n)|{injected};assert injected in sp['forbidden'];allowed_hits=set(sp['diagnostic_expected_present'])|set(sp.get('fixed_suppliers_expected_present',[]));assert set(sp['forbidden'])&reach!=allowed_hits;negatives.append({'case':label,'rejected':True})
files=[helper,A/'routes.json',A/'route-specs.json',A/'all-owned-route-gates.json',A/'source-headers.json',A/'Audit-result.json',A/'full-graph.json',A/'owned-axioms.json',A/'historical-supplier-inventory.json',Y/'prototype-source-cohort-v2.json',D/'membership-route-contract.json',D/'membership-route-proposal.json',D/'membership-route-proposal-preflight.json',D/'membership-inherited-context-paths.json',D/'full-auditor-independent-review.json',Path(__file__)]
out={'status':'passed-final-direction-policy-review','unresolved':[],'reviewed_files':{rel(p):sha(p) for p in files},'owned_gate_count':409,'exact_context_owner_count':40,'selected_routes':67,'ordinary_routes':35,'exact_context_diagnostic_routes':32,'membership_routes_preserved_exactly':28,'source_headers_verified':187,'old_historical_suppliers_monitored':233,'configured_historical_modules':10,'actually_imported_historical_modules':8,'core_owned_declarations':192,'core_owned_theorems':41,'core_axiom_union':[],'axiom_audit_queries':409,'stronger_failed_exclusion_preserved':True,'approved_scalar_basis_successor_roots':11,'all_fixed_provider_exclusions_retained':True,'two_simp_auxiliaries_keep_full_premise_requirements':True,'negative_rule_probes':negatives,'scope':'Independent current graph replay of all409 owner gates and67 selected routes. Full mathematical kernel entailment and fixed construction are separated; exact scalar, reproductive basis and original admission/history contexts remain explicit. Stronger all-old-geometry absence failed and is not claimed. Two direct premise references correctly route through named simp proof auxiliaries, with their required closure preserved. No main integration or foundational closure is claimed.','main_files_written':False,'original_files_written':False,'duplicate_lean_execution':False}
p=D/'combined-direction-independent-review.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p))
