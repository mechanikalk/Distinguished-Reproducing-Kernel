"""Record the independent mathematical/source review; no Lean/main execution."""
from pathlib import Path
import hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');N=R/'verification/work-native-datum-clauses';Y=R/'verification/work-native-kernel-return';D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());rel=lambda p:str(p.relative_to(R))
modules={'NativeEqualityCore':'core-build-2','NativeEqualitySemantics':'semantics-build-4','NativeEqualityProblemCore':'problem-core-build-2','NativeEqualityProblemSemantics':'problem-semantics-build-2','NativeEqualityProblemInterpretation':'problem-interpretation-build-2','NativeKernelReturnCore':'kernel-core-build-2','NativeKernelReturnMeaning':'kernel-meaning-build-2','NativeKernelReturnProblemCore':'kernel-problem-core-build-2','NativeKernelReturnProblemMeaning':'kernel-problem-meaning-build-3','NativeFrameKernelCore':'frame-core-build-3','frame/NativeFrameKernelMeaning':'frame/build-2'}
reviewed={};builds=[];locations={};historical_drift=[];snap=D/'reviewed-sources';snap.mkdir()
for name,attempt in modules.items():
 source=Y/(name+'.lean');artifact=source.with_suffix('.olean');build=Y/attempt;run=read(build/'result.json');inp=read(build/'inputs.json')
 assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and '-DwarningAsError=true' in run['command']
 assert run['source_sha256']==sha(source) and run['artifact_sha256']==sha(artifact) and run['inputs_sha256']==sha(build/'inputs.json')
 drift=[p for p,h in inp.items() if not (R/p).is_file() or sha(R/p)!=h]
 if drift:
  assert name in {'NativeEqualityCore','NativeEqualityProblemCore'} and drift==['verification/work-native-kernel-return/NativeEqualitySemantics.olean']
  historical_drift.append({'module':name,'path':drift[0],'scope':'Historical broad build pin for an unimported downstream semantic artifact, subsequently rebuilt by the explicit-lookup correction. The module source/artifact and every actual imported core dependency remain current.'})
 for p in [source,artifact,build/'result.json',build/'inputs.json']:reviewed[rel(p)]=sha(p)
 target=snap/(source.stem+'.lean');target.write_bytes(source.read_bytes());assert sha(target)==sha(source)
 builds.append({'module':source.stem,'strict_terminal_exit':0,'source_sha256':sha(source),'artifact_sha256':sha(artifact),'broad_input_files':len(inp),'current_broad_pin_drifts':len(drift)})
 locations[source.stem]={m.group(2):i for i,line in enumerate(source.read_text().splitlines(),1) if (m:=re.match(r'(def|theorem|abbrev|structure|inductive)\s+(\w+)',line))}
cohort=N/'canonical-source-cohort.json';current=read(cohort)['sources'];assert len(current)==140 and all(sha(R/p)==h for p,h in current.items())
refs=[N/'independent-next-kernel-return/four-source-review.json',Y/'lookup-rebuild/result.json',Y/'lookup-audit-1/Audit.lean',Y/'lookup-audit-1/result.json',Y/'lookup-audit-1/compile.log',R/'Concise/NativeGeometryInterpretation.lean',R/'Concise/NativeUniquePairInterpretation.lean',R/'Concise/NativeUniquePairSemantics.lean',R/'Concise/NativeCompanionCore.lean',R/'Drk/Papers/NoFreeParameters/CommutatorSelection.lean',R/'Drk/Papers/NoFreeParameters/CarriedAnchorFrame.lean',R/'Drk/Papers/NoFreeParameters/GlobalReturnSuccessor.lean',cohort,Path(__file__)]
for p in refs:reviewed[rel(p)]=sha(p)
assert read(Y/'lookup-audit-1/result.json')['exit_code']==0
lookup_log=(Y/'lookup-audit-1/compile.log').read_text();assert all("'Concise.NativeEqualityCore."+n+"' does not depend on any axioms" in lookup_log for n in ['lookup','infer','check'])
out={'status':'passed-eleven-source-mathematical-scope-review','unresolved':[],'review_type':'Independent source mathematics, exact strict-build/source/artifact lineage and existing focused lookup evidence review. No duplicate Lean build or fresh all-owned/full-closure audit.','reviewed_files':reviewed,'source_count':11,'source_snapshots':{rel(p):sha(p) for p in sorted(snap.glob('*.lean'))},'strict_builds':builds,'declaration_line_locations':locations,'historical_broad_build_pin_drift':historical_drift,
'findings':[
 'The explicit lookup consumes exactly one list entry per successor index, returns none past the end, and has a structural membership proof. Only indexed premise lookup and its soundness case changed from the historical four-source review; no new proof opcode or acceptance condition was added.',
 'The equality checker uniformly composes indexed premises, exact guarded ideal consequences, reflexivity, symmetry, exact-middle transitivity and total function congruence. Inverse congruence requires no nonzero premise because it preserves equality of the existing total inverse, not cancellation.',
 'Complete Problem syntax stores parameter indices, nonzero guards, equality premises and both conclusion terms. Generic soundness proves the conditional matrix for every assignment and then every listed quantifier; no truth field or theorem-name selector is present.',
 'The eight-variable generic unitary Problem contains every matrix entry and both point coordinates. Its four literal column equations are equivalent to U.conjTranspose*U=1, with off-diagonal order handled explicitly. problem_iff_full is a two-way equivalence with equality of the entire existing degree3 two-point kernel for every unitary U, for both Bool faces.',
 'Native interpretation reuses quantifiers over all actual scalar sections and whole section equality. Parameters write actual bound sections; the packet view recovers every scalar register exactly. Generic states use constantPart of their registers, so this is explicitly a scalar-section language and does not identify arbitrary nonscalar sections from an origin value.',
 'The direct frame Problem quantifies all seven phase/direction/point coordinates. Its explicit companion coordinates determine pairBlock and the full tangentGenerator diagonal trace contributions; it assumes only unit direction and unit phase, not a preproved unitary matrix statement.',
 'The direct overlap ideal identity is returned-original = original*(phaseNorm*norm^2-1). The two multipliers original*phaseNorm*(norm+1) and original combine the norm-1 and phaseNorm-1 premises exactly; the missing-phase negative test still has matching multiplier length and is a substantive rejection.',
 'NativeFrameKernelMeaning expands all four entries of the actual existing tangentGenerator, including trace. phase_unit_iff and premises_iff identify exactly the original unit-direction and unit-phase requirements. matrix_realized covers arbitrary valuations, and problem_iff_full identifies the complete returned kernel function without a supplied unitary theorem.',
 'Both generic and direct-frame full_of_accepted endpoints are arbitrary in the accepted proof and route through generic checker soundness. Neither chooses the distinguished target acceptance proof. Their source proofs do not invoke old frame-unitarity, overlap-invariance or kernel-return theorems.',
 'The existing focused lookup audit reports AX[] for lookup/infer/check. This is a three-root fact, not an all-declaration axiom or full dependency-absence claim. The planned frozen-cohort all-owned/TYPE-BODY audit remains necessary.'
],
'boundaries':[
 'The noncompact equality uses Lean total complex inverse, including inverse0=0. It preserves the exact implemented kernel on all coordinates; it does not remove analytic poles or establish continuation across them. It specializes to the physical ball without enlarging the analytic claim.',
 'Unit phase and unit direction remain explicit conditional premises in the direct-frame sentence. They are encoded and used by the checker; their existence, selection and foundational origin are not derived by these modules.',
 'The frame returnMatrix is definitionally the actual tangentGenerator of the supplied phase/direction. Equality to a particular datum sharedReturn/state returnedKernel additionally requires the actual parameter identification and the original kernelIn assignment; no claim is made for arbitrary state kernel functions.',
 'All generic Problem free indices are covered externally by HoldsProblem over every assignment; the specific target sentences additionally list every used index distinctly. There is no claim that arbitrary parameter lists make an arbitrary problem syntactically closed.',
 'Numeric codecs, actual equality-proof solution membership/history and any later new source are outside this eleven-source review. The existing kernel/function and section/scalar/Lean foundations are retained.',
 'No scalar-foundation elimination, entire Specification internalization, unrestricted completeness or primitive-realization uniqueness is established. This remains a future private package outside the fixed140 integration.'
],
'main140_sources_rehashed_unchanged':True,'main_fixed140_files_written':False,'original_files_written':False,'fresh_all_owned_axiom_audit_claimed':False,'full_imported_dependency_absence_claimed':False}
p=D/'eleven-source-review.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p))
