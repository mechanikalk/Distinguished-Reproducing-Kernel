from pathlib import Path
import json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-native-geometry';D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
F='papers/no-free-parameters/revisions/2026-10-19-fixed-point-law/main.tex';C='algebraic/compact-dual-invariants/tex/main.tex'
G='Concise/Geometry.lean';S='Drk/Papers/NoFreeParameters/GlobalReturnSuccessor.lean';A='Drk/Papers/NoFreeParameters/IntrinsicPhaseSuccessor.lean';SP='Drk/Papers/NoFreeParameters/ReproductiveSpecificationSymmetry.lean';U='Drk/Papers/NoFreeParameters/ConstructedDualUniqueness.lean';CL='Drk/Papers/DistinguishedReproducingKernel/Closure.lean';J='Drk/Papers/NoFreeParameters/ActualReturnJetCoverage.lean';CA='Concise/ChartAdmission.lean'
def ref(path,start,end):
 text=(R/path).read_text().splitlines();assert 1<=start<=end<=len(text)
 return {'path':path,'absolute_path':str(R/path),'line_start':start,'line_end':end,'source_sha256':sha(R/path)}
ledger=read(R/'provenance/compact-dual-source-ledger.json');sources={r['id']:r for r in ledger['sources']}
assert sha(R/F)==sources['FPL']['sha256'] and sha(R/C)==sources['CDI']['sha256']
baseline=R/'verification/native-geometry-baseline';bm=read(baseline/'manifest.json');br=read(baseline/'verification/concise-audit.json');assert br['status']=='passed'
relevant=[G,'Concise/FourFamilySelection.lean',CA]
assert all(sha(R/p)==br['source_sha256'][p] for p in relevant)
snapshot=read(R/'provenance/source-snapshot.json')
assert all(sha(R/p)==snapshot['files'][p] for p in [S,A,SP,U,CL,J])
rows=[]
for r in ledger['environments']:
 if (r['source']=='FPL' and r['id'] in {'FPL:def:admission','FPL:thm:selection','FPL:prop:return','FPL:thm:recursive-realization'}) or (r['source']=='CDI' and 187<=r['line_start']<=244):
  rows.append({'id':r['id'],'title':r['title'],'concise_status':r['concise_status'],'source':ref(r['path'],r['line_start'],r['line_end']),'component_count':len(r.get('covered_components',[]))})
result={
 'status':'completed-read-only-manuscript-and-implementation-boundary-review',
 'scope':'Minimal datum-defining requirements, their concrete realization, and the remaining coverage/selection/uniqueness bridge. This is not a survey or reclassification of all695 source records.',
 'evidence_boundary':{'method':'Read exact selected local manuscripts, source ledger, unchanged audited implementation and documented conditional bridges. No new Lean proof, axiom, build or main metadata edit.','baseline119_report':{'path':'verification/native-geometry-baseline/verification/concise-audit.json','sha256':sha(baseline/'verification/concise-audit.json')},'relevant_concise_sources_unchanged_from_passed119':relevant,'copied_Drk_sources_match_original_snapshot':True,'source_ledger_sha256_at_read':sha(R/'provenance/compact-dual-source-ledger.json'),'new130_full_main_audit_success_claimed':False},
 'answer_for_proximity':'The datum can already be described precisely, and the chosen CH2/CP2 implementation already has proved nonempty reproduction, unique specified whole outputs and a unique specified signed family. The unresolved bootstrap is deriving the particular scalar/carrier/kernel/return structure and its complete coverage from the more primitive reproductive conditions, then internalizing that entire specification and its soundness. A percentage of695 assertions does not measure this gap.',
 'two_distinct_manuscript_starting_points':[
  {'id':'primitive_DRK','verified_fact':'FPL starts with arbitrary state and kernel spaces, a maintained nonzero kernel, a construction-specified partial action, and proper carriage. Exact return is T_K(s)=(K,t). Admission requires an exact predecessor in the admitted domain; a reproductive branch also is nonempty and continues forward.','sources':[ref(F,128,169)],'interpretive_boundary':'The words kernel-generated do not by themselves supply a formal derivation of the action. FPL then specifies candidate return laws separately.'},
  {'id':'compact_dual_geometry','verified_fact':'CDI starts with SU(2,1)/U(2) and SU(3)/U(2), Cartan compact duality, and a complex rank3 carrier split into a line plus rank2 complement. These are its starting geometric definitions, not conclusions there from the bare reproductive interface.','sources':[ref(C,119,136),ref(C,185,244)]}
 ],
 'minimal_primitive_checklist':[
  {'condition':'State/kernel carriers and a partial action with a maintained kernel','manuscript':[ref(F,130,136)],'implemented':[ref(CL,20,25)],'current_fact':'ClosureProposal expresses this interface over arbitrary Lean types. Carrier/logic operations remain part of the surrounding formal language.'},
  {'condition':'Maintained kernel nonzero','manuscript':[ref(F,130,131)],'implemented':[ref(CL,21,25),ref(S,264,275)],'current_fact':'Abstract proposal carries the nonzero proof as a field. The concrete selected kernel supplies that proof by evaluating its explicit formula, rather than assuming concrete nonemptiness.'},
  {'condition':'Both event endpoints carry K plus further content','manuscript':[ref(F,135,140),ref(F,159,163)],'implemented':[ref(CL,64,79),ref(S,259,275)],'current_fact':'Proper carriage is a realization-specific relation, not literal set inclusion. In this construction it means internal-kernel equality and a valid unit frame; a unit direction supplies additional nonzero content even if indexed sections are zero.'},
  {'condition':'Exact predecessor and well-defined action at every admitted state','manuscript':[ref(F,142,150)],'implemented':[ref(CL,43,71)],'current_fact':'AdmittedDomain matches this abstract requirement. Its existence for the chosen model is proved separately.'},
  {'condition':'Nonempty admitted branch and forward continuation','manuscript':[ref(F,151,157)],'implemented':[ref(CL,90,94),ref(A,102,114)],'current_fact':'The abstract branch records nonemptiness explicitly; the implemented branch constructs a seed and proves continuation. The user-permitted primitive existence premise is not yet the only retained foundation.'}
 ],
 'additional_defining_structure_in_the_implemented_model':[
  {'structure':'Complex2 carrier, complex kernel/sections, indexed finite kernel-section span','sources':[ref(S,32,39),ref(S,67,81)],'comparison':'State fixes Vec=Fin2→Complex, a kernel field, complex phase, direction, and every indexed section. These are more specific than the arbitrary S,K in the primitive interface.'},
  {'structure':'Selected signed cubic/inverse-cubic kernel and unit phase/direction admission','sources':[ref(F,101,110),ref(A,29,32),ref(S,79,81)],'comparison':'GluedAdmitted is exactly the selected kernel plus ValidFrame; it is not an arbitrary admitted predicate. The selection theorem that motivates this specialization retains its candidate-family conditions.'},
  {'structure':'Companion and full simultaneous output equations','sources':[ref(SP,28,43),ref(F,569,640)],'comparison':'Specification quantifies the companion constrained by orthogonality and determinant, computes both kernel fields with the pair-generated tangent matrix, retains phase, updates direction, and retains coefficients in every finite section expansion. This is a complete specified problem, not a proposition derived from the bare DRK tuple alone.'},
  {'structure':'Unique solution is an ordered signed kernel/rule family on the fixed state/admission type','sources':[ref(U,24,48),ref(U,69,128),ref(G,123,155)],'comparison':'The proved uniqueness identifies every family satisfying this same Specification. It does not identify every arbitrary primitive realization, all possible initial states, or all possible admitted subdomains.'}
 ],
 'verified_current_results':[
  {'result':'Every field of the certificate is supplied by a proof for the same construction','sources':[ref(G,90,121)],'boundary':'The certificate is an output, not an extra assumed certificate. Its specified field still refers to the chosen defining equations.'},
  {'result':'Certificate is equivalent to SpecifiedFamily; unique certified family and proof-bearing solution follow','sources':[ref(G,130,155)],'boundary':'Adding derived certificate fields does not broaden the specified class or establish primitive coverage.'},
  {'result':'Four-family selection is proved in exactly the manuscript comparison class','sources':[ref(F,178,188),ref(F,233,260),ref(F,290,297),ref(CA,174,185)],'boundary':'For the complex branch the signed degree m+1 profile, pair-generated return, unit anchor and same-generator trace zero remain explicit. Noncomplex exclusions concern the specified real and norm-cubic quaternionic/octonionic profiles.'},
  {'result':'Specified recursive histories and four-event recurrence are supported by the existing construction','sources':[ref(F,672,710),ref(G,99,121)],'boundary':'This is a family and per-initial-state history result, not a unique initial state or a stationary whole-state fixed point. The source ledger still leaves the full completed-content manuscript statements open to map.'},
  {'result':'A strictly weaker finite-observable bridge already reaches dimension selection conditionally','sources':[ref(J,4,15),ref(J,42,50),ref(J,102,134)],'boundary':'For an arbitrary proposal one must still supply the signed kernel identification, actual-output m² basis-jet law, and unit/trace conditions. Whole action equality is not required by this bridge, but primitive coverage is not concluded.'}
 ],
 'precise_remaining_bridge':{
  'documented_open_scope':[ref('docs/concise-obligations.md',67,86),ref('docs/concise-obligations.md',93,94),ref(SP,5,17),ref(J,4,15)],
  'requirements_to_derive_not_add_as_fields':['A faithful scalar/carrier and section realization, or an explicitly delimited equivalence class of primitive realizations.','The selected kernel profile and a kernel-generation/evaluation law tying the actual output to the pair construction.','The unit-anchor and same-generator determinant/trace normalization, or a proved replacement sufficient for the lower dimension exclusions.','Coverage: every intended primitive realization meets the needed finite-output laws and, for full rule uniqueness, the companion/whole-section Specification.','The exact equality or equivalence notion for the final uniqueness statement: signed family, realization up to transport, or another specified object.'],
  'not_enough':'Encoding already proved geometric formulas as members, or proving one chosen Specification has a unique family, does not establish that every primitive realization obeys that Specification.',
  'source_scope_warning':'FPL explicitly states selection within the four specified families. No claim that the selected manuscripts already prove unrestricted primitive realization coverage is made.'
 },
 'proposed_next_steps_not_verified_results':[
  {'priority':1,'proposal':'Write the intended primitive realization interface and target equivalence precisely, retaining only allowed starting data/non-null existence and avoiding fields that assert scalar laws, kernel profile, selection, Specification or uniqueness as desired conclusions.','reason':'This determines what coverage theorem is actually required.'},
  {'priority':2,'proposal':'Target the existing finite basis-jet bridge first: derive actual output probes, signed kernel identification and unit/trace normalization from the primitive generation/return law. Then reuse the existing dimension theorem.','reason':'It is a concrete smaller target than identifying an arbitrary full action; it still does not by itself fix all indexed content outputs.','reuse':[ref(J,46,50),ref(J,120,134)]},
  {'priority':3,'proposal':'Derive the full companion and coefficient-retaining section equations for arbitrary allowed realizations, transport them into Specification, and reuse specifiedFamily_eq_canonical in the chosen equivalence setting. Internalize these complete defining statements after the representation language supports them.','reason':'This is the missing bridge from constructed-model uniqueness to the intended datum-level uniqueness.','reuse':[ref(SP,31,43),ref(U,102,128)]},
  {'priority':4,'proposal':'Keep small ledger correspondence work separate: map the abstract admission definition and precisely scoped finite-section recurrence where available, without closing Hilbert-extension clauses or unrestricted coverage.','reason':'Open-to-map for a definition is a ledger status, not evidence that no corresponding formal definition exists.'}
 ],
 'focused_ledger_rows':rows,
 'scope_limits':{'native_grammar_limit_inventory':'Owned separately by calibration; not duplicated here.','no_new_axioms':True,'no_new_Lean_proofs':True,'no_main_source_or_metadata_changes':True,'no_original_changes':True,'no_web_used':True,'no_fresh_full130_audit_claim':True}
}
p=D/'manuscript-boundary.json';assert not p.exists();p.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n');print(p,sha(p))
