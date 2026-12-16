from pathlib import Path
from collections import Counter
import json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');J=R/'verification/work-native-joint-specification';D=J/'adjoint-certificates-audit';O=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(D/'result.json');i=read(D/'inputs.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound'];assert r['inputs_sha256']==sha(D/'inputs.json') and r['command']==i['command'] and '-DwarningAsError=true' in r['command']
for p,h in i['files'].items():assert sha(Path(p))==h,p
z=read(D/'resolved-import-artifacts.json');assert not z['missing'] and not z['mismatch']
for x in z['rows']:assert sha(Path(x['artifact']))==x['sha256']==x['final_build_provenance_sha256']==i['files'][x['artifact']]
assert read(D/'imported-modules.json')==read(D/'probe-imported-modules.json') and len(z['rows'])==r['imported_modules']
g={x['name']:x for x in read(D/'full-graph.json')};owned=read(D/'owned-axioms.json')['rows'];names={x['name'] for x in owned};assert len(g)==15400 and len(names)==len(owned)==84 and names==set(read(D/'compiled-inventory.json'))
M=read(J/'semantic-audit-v2/monitored-supplier-inventory.json');H=set(M['historical_theorem_names']);F=set(M['fixed_provider_names']);assert len(H)==323 and len(F)==27
N='Concise.NativeJointAdjointCertificate';V='Concise.NativeJointFiniteAdjointCertificate';B='Concise.NativeJointCertificateBuilders';Araw={N+'.'+k for k in ['certificate','branch','scalarStep','movedLabel','movedArgument']};Asemantic={N+'.accepted',N+'Meaning.full',N+'Complex.lifted_full',N+'Complex.complex_full'};Vraw={V+'.'+k for k in ['certificate','finiteStep','rowProof','weightedPointwise','fusion']};Vsemantic={V+'.accepted',V+'Meaning.full',V+'Complex.lifted_full'};providers=Araw|Asemantic|Vraw|Vsemantic
prefixes=['Drk.','_private.Drk.','Concise.NativeCompanion','Concise.NativeAdjointKernel','Concise.NativeExpansion','Concise.NativeJointCompanionCertificate','Concise.NativeJointSourceModel.','Concise.NativeJointRelationModel.','Concise.NativeJointExternalAssembly.','Concise.NativeSpecificationAssembly.'];extra={'Concise.NativeJointComplexRules.checked_sentence_implies_source'}
core={'NativeJointCertificateBuilders','NativeJointAdjointCertificate','NativeJointAdjointCertificateChecks','NativeJointFiniteAdjointCertificate','NativeJointFiniteAdjointCertificateChecks'}
policy=read(D/'all-owned-route-gates.json');rep=read(D/'routes.json');specs=read(D/'route-specs.json');assert set(policy)==names and set(rep)==set(specs) and len(specs)==29;cl={}
for x in owned:
 n=x['name'];seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in seen:seen.add(k);todo.extend(set(g[k]['dependencies'])|set(g[k]['type_references'])|set(g[k]['body_references']))
 cl[n]=seen;ax={k for k in seen if g[k]['kind']=='axiom'};assert ax==set(x['builtin_axioms'])==set(x['memoized_axioms']) and x['equal'];assert ax<={'propext','Quot.sound','Classical.choice'}
 assert not seen&(H|F|extra);assert not any(k.startswith(p) for k in seen for p in prefixes)
 allowed=set()
 if x['module'] in {'NativeJointAdjointCertificate','NativeJointAdjointCertificateChecks'} or n in {N+'Meaning.full',N+'Complex.lifted_full',N+'Complex.complex_full'}:allowed=Araw|Asemantic
 if x['module'] in {'NativeJointFiniteAdjointCertificate','NativeJointFiniteAdjointCertificateChecks'} or n in {V+'Meaning.full',V+'Complex.lifted_full'}:allowed=Vraw|Vsemantic|Araw
 assert not (providers-allowed)&seen
 p=policy[n];assert set(p['forbidden'])==H|F|extra and p['forbidden_prefixes']==prefixes and p['old_contextual_exceptions']==[] and p['full_dependency_count']==len(seen) and set(p['new_fixed_suppliers_reached'])==seen&providers and set(p['new_fixed_suppliers_allowed'])==allowed and set(p['new_fixed_suppliers_forbidden'])==providers-allowed
 if x['module'] in core:assert not ax and not any(g[k]['module'].startswith(('Mathlib','Drk')) for k in seen)
 if x['module']=='NativeJointCertificateBuilders':assert not any(k.startswith((N,V)) for k in seen)
for n,p in specs.items():
 assert set(p['required'])<=cl[n] and set(p['direct_body'])<=set(g[n]['body_references']);q=rep[n];assert q['full_dependency_count']==len(cl[n]) and q['old_forbidden_suppliers_reached']==[] and set(q['new_fixed_suppliers_reached'])==providers&cl[n]
 if p['generic_fixed_independence']:assert not providers&cl[n]
 if p['empty_axioms_required']:assert not set(next(x for x in owned if x['name']==n)['builtin_axioms'])
for ns in [N,V]:assert not providers&cl[ns+'Meaning.full_of_accepted']
assert N+'.certificate' in cl[V+'.certificate'] and not Asemantic&cl[V+'.certificate']
assert Counter(','.join(sorted(x['builtin_axioms']))or'none' for x in owned)=={'none':74,'Classical.choice,Quot.sound,propext':10}
assert sum(x['module'] in core for x in owned)==61
fs=['Audit.lean','run.py','check_routes.py','inputs.json','result.json','full-graph.json','owned-axioms.json','routes.json','all-owned-route-gates.json','route-specs.json','summary.json','resolved-import-artifacts.json','owned-expression-fingerprints.json']
out={'status':'passed-independent-auditor-policy-review','unresolved':[],'review_helper_sha256':sha(Path(__file__)),'reviewed_sha256':{str((D/n).relative_to(R)):sha(D/n) for n in fs},'source_scope_review_sha256':sha(J/'elaboration/reviews/adjoint-finite-certificate-source-review.json'),'cohort_sha256':sha(J/'certificates/adjoint-finite-source-cohort.json'),'bound_files_rehashed':len(i['files']),'imported_artifacts':len(z['rows']),'owned_count':84,'core_and_tests61_all_empty_axioms':True,'all_owned_routes':84,'selected_routes':29,'exact_contexts':{},'axiom_distribution':{'empty':74,'standard3':10},'all323_historical_and27_old_fixed_absent':True,'generic_arbitrary_proof_avoids_all_own_and_cross_certificate_suppliers':True,'finite_rechecks_pointwise_raw_proof_without_target_acceptance_theorem':True,'scope':'Static collector/runner/policy inspection and independent full exported TYPE/BODY/dependency replay. No duplicate Lean run. All84 owners and nine exact source/build/artifact lineages bound. Complete both-face pointwise and literal finite-row map+sum certificates and their conditional scalar interpretations; no full joint sentence certificate or scalar-foundation elimination claimed. Structural fingerprints are provenance only, not raw-expression preservation.'}
p=O/'adjoint-audit-independent-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p))
