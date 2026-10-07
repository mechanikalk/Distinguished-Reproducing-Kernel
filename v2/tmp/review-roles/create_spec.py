from pathlib import Path
import json
legend={
'MAIN':'A central datum, return, contradiction, or dimension statement in the argument being reviewed. This label does not mean that its hypotheses have all been derived from DRK.',
'BRIDGE':'Connects representations, actual state updates, recursion, geometry, or measure. A proved conditional bridge can still require realization inputs.',
'SUPPORT':'A definition, calculation, or proof helper used to establish or express other results. Keep its details outside the shortest conceptual reading path; support does not mean dispensable.',
'ALTERNATIVE':'A sufficient route with additional or different hypotheses. It is retained for reference and is not another requirement imposed on the datum.',
'DIAGNOSTIC':'A candidate calculation, test model, obstruction, or audit of a proposed inference. It is not a universal selection result.',
'OPEN TARGET':'A named goal or requirement interface whose intended full-datum instantiation remains to be established. A definition is not a proof of the target.'}
modules={
'Analytic':('SUPPORT','analytic presentations, stable outputs, and integral representation'),
'Closure':('SUPPORT','the structural datum and exact reproductive transitions'),
'FixedMeasure':('SUPPORT','normalization rigidity with the same reproducing measure'),
'History':('SUPPORT','the actual admitted-state history and predecessor/successor chains'),
'KernelCarriage':('SUPPORT','reading the maintained kernel inside the same whole state'),
'KernelRealization':('SUPPORT','values and sections of the same maintained kernel'),
'KernelRepresentation':('SUPPORT','the auxiliary Hilbert-basis integral representation'),
'KernelTransport':('SUPPORT','exact Gram return and the Hilbert-space metric'),
'PhaseResponse':('SUPPORT','the section-phase calculation in a complex RKHS'),
'PointMeasureObstruction':('DIAGNOSTIC','the finite point-weight obstruction; not a full DRK counterexample'),
'ProducedResponse':('SUPPORT','retaining the produced-state derivative and its renewed admission'),
'RecursiveResponse':('SUPPORT','differentiating the actual recursive update; Step 05 technical machinery'),
'ReturnBalance':('SUPPORT','stationary kernel return and horizontal/phase cancellation'),
'ReturnInvariant':('SUPPORT','the exact two-term return identity and kernel defect calculations'),
'SectionRecursion':('DIAGNOSTIC','the explicitly idempotent section model; fixed-state conclusions need that extra hypothesis'),
'WholeStateResponse':('SUPPORT','responses computed from the actual partial state action'),
'BallNormalization':('DIAGNOSTIC','radial normalization and divergence tests for candidate measures'),
'BoundaryTest':('SUPPORT','the explicit complex Heisenberg boundary model'),
'C7Euler':('SUPPORT','the return-generated complex action and downstream boundary dimension'),
'CH2LieCommutators':('SUPPORT','the explicit CH2 tangent/stabilizer calculation; dimension two is fixed in this candidate'),
'ConjunctiveReturn':('SUPPORT','the scalar return and its actual recursive combination'),
'Exhaustion':('SUPPORT','the response/absorber interface and conditional exhaustion implications'),
'GeometricReturn':('SUPPORT','inverse, isometry, and endpoint lemmas for an established return'),
'JointResponse':('SUPPORT','joint requirement bookkeeping and the C7 contradiction'),
'KernelBoundaryResponse':('SUPPORT','the canonical ball kernel, its response, and candidate-specific factorization'),
'KernelGeometryBridge':('SUPPORT','connections between scalar return, actual action, and canonical geometry'),
'KernelGeometryCover':('SUPPORT','kernel metric readouts, isometries, and covering arguments'),
'KernelGeometryMeasure':('SUPPORT','a fixed kernel-weighted Hausdorff measure along the same actual return'),
'MetricReturn':('ALTERNATIVE','the older metric/channel route, whose generation and increment-containment inputs remain explicit'),
'QuadraticEuler':('SUPPORT','Euler and cyclic-module lemmas, including helpers reused by candidate calculations'),
'QuadraticReturn':('SUPPORT','the older two-dimensional periodic-algebra classification'),
'RecursiveJoint':('ALTERNATIVE','recursive future-detection/cyclicity criteria; detection is an additional sufficient hypothesis'),
'ResponseGap':('DIAGNOSTIC','a weaker-interface model retaining an extra response; not a full DRK counterexample'),
'ScalarResponse':('ALTERNATIVE','the optional Riesz scalar-defect construction; the defect is a supplied input')}
overrides={}
def mark(module,names,role,why):
 for name in names.split():
  key=module+'.'+name
  assert key not in overrides,key
  overrides[key]={'role':role,'reason':why}
mark('Closure','ClosureProposal ExactReturn AdmittedDomain Transition Reproduces ReproductiveBranch recursiveClosure_iff kernel_drift_excludes_transition transition_carries_both output_without_proper_carriage_excludes_transition','MAIN','States the datum/closure contract or a direct exact-return consequence; interface fields remain inputs to a realized instance.')
mark('History','orbit admitted_image_eq orbit_admitted orbit_output','MAIN','Ordinary actual-state recursion; independent of Step 05 derivative transport.')
mark('FixedMeasure','scale_eq_one_of_same_measure','MAIN','Exact integral reproduction of nonzero representatives with the same measure forces the scalar to one.')
mark('KernelCarriage','KernelCarriage symmetry_iff transition_symmetry iterate_symmetry carried_value carried_section_apply carried_section_symmetry','BRIDGE','Connects the internal kernel read from an admitted state to the maintained kernel, its evaluations, or its comparison symmetries. Projection agreement remains explicit.')
mark('KernelRealization','KernelRealization ofScalarKernel ofKernel returned_value','BRIDGE','Identifies or constructs the maintained kernel realization; preserves one kernel object across its values and sections.')
mark('KernelRepresentation','generated_counting_representation exists_counting_representation basis_independent','BRIDGE','Supplies an auxiliary basis-indexed integral. Identification with the prescribed spatial/state measure is still separate.')
mark('Analytic','Realizes transition_has_common_exact_pair generated_kernel_integral integral_returns_kernel','BRIDGE','Links stable presentations or a supplied integral realization to the same maintained output; does not construct intrinsic evaluation merely by naming it.')
mark('KernelTransport','ReturnsKernel adjoint_comp_eq_id','MAIN','Defines exact Gram return and derives the operator identity used by the return invariant.')
mark('PhaseResponse','kernel_supplies_phase generated_kernel_supplies_phase','BRIDGE','A nonzero complex kernel supplies a real section-phase tangent. Its nonzero image in the actual joint evaluation remains a separate identification.')
mark('ProducedResponse','pair_responseSet_eq recursive_pair_response_mem','BRIDGE','Keeps the complete produced-state response and renewed admission while the kernel component returns exactly.')
mark('RecursiveResponse','recursive_balance','MAIN','The current actual-history route uses admitted derivative transport to establish horizontal/phase balance at every return.')
mark('RecursiveResponse','exhaustion_of_recursive_constraints exhaustion_of_recursive_balance','ALTERNATIVE','A future-detection hypothesis supplies exhaustion in this sufficient route; it is not a new datum clause.')
mark('ReturnBalance','return_hasFDerivAt_zero_of_branch return_hasGradientAt_zero stationary_balance branch_balance','MAIN','Exact kernel return implies stationarity and, for the verified joint formula, cancellation of its contributions. This does not freeze the whole state.')
mark('ReturnBalance','exact_return_of_stationary branch_of_stationary_return','ALTERNATIVE','A converse route using connected/open-chart and exact-anchor hypotheses; not needed merely to differentiate an already exact return.')
mark('ReturnInvariant','twoTerm gram_identity returns_iff_gram skew_of_kernel_flow quadratic_of_return negative_quadratic_of_return kernelDefect returns_iff_defect_zero not_returns_of_defect_ne_zero nonzero_gram_has_defect twoTerm_returns_iff_quadratic kernelDefect_of_quadratic ellipse_iff_return','MAIN','A central algebraic exact-return or defect statement. Its operator form, flow, and nontriviality hypotheses remain visible in the signature.')
mark('ReturnInvariant','returnMatrix det_returnMatrix eigenmode_invariant phase_return_iff','SUPPORT','A useful calculated manifestation of the return invariant; it is not an independent classification of all DRK realizations.')
mark('WholeStateResponse','response_eq_of_local_action hasResponse_of_local_action response_eq_of_stable_presentations gram_return_of_transition response_metric_of_gram_action','BRIDGE','Identifies the actual action or its derivative with a verified local/Gram formula. Availability of this bridge is distinct from a later theorem calling it.')
mark('WholeStateResponse','exhaustion_of_actual_action response_space_le_of_local_increments derivative_mem_of_local_increments','ALTERNATIVE','Uses a local-increment containment hypothesis as a sufficient exhaustion route; not a condition on all produced-state content.')
mark('WholeStateResponse','admitted_fixed_of_idempotent response_identity_of_open_admission phase_survives_gram_action','DIAGNOSTIC','Clarifies the scope of an explicit state-action model or added idempotence/openness conditions; not a general frozen-state requirement.')
mark('C7Euler','generatedComplexEquiv complexAction generatedResponse c7_iff_generated_exhaustion complex_dimension_of_c7 dimension_two_of_c7 c7_euler_selection boundary_selection_of_return_c7 boundary_dimension_two_of_return_containment','MAIN','Downstream C7/Euler construction and dimension implication for the same generated boundary response; the geometric response count remains explicit.')
mark('C7Euler','boundaryOfReturn boundaryResponseOfReturn boundary_c7_of_return_containment recursive_boundary_dimension_two','BRIDGE','Connects the generated return action to a preserved boundary and actual recursive use. Boundary identification/containment must concern the same realization.')
mark('CH2LieCommutators','tangent_commutator stabilizer_tangent_commutator stabilizer_commutator tangentLieSpan_eq_su21 su21_real_dimension Z_tangent_action Q_square Q_euler Q_half_return Q_full_return','DIAGNOSTIC','A proved calculation for the explicitly chosen CH2 candidate; the analogous family calculations do not by themselves yield uniqueness.')
mark('CH2LieCommutators','ad_Z_eq_geometricGenerator Q_flow_eq_geometricFlow','BRIDGE','Identifies the explicit Lie-algebra action/flow with the already calculated canonical geometric generator/flow.')
mark('ConjunctiveReturn','C7FromFullConjunction','OPEN TARGET','Names the full-conjunction implication to establish for the intended realization; the definition does not prove it.')
mark('ConjunctiveReturn','ScalarConclusions generated_algebra_dimension exponential_formula euler_half_return positive_full_return no_kernel_defect_of_scalar_conclusions scalar_consequences_of_joint_return joint_recursive_consequences','MAIN','Central scalar/Euler results and their combination on the actual orbit. The standalone scalar theorem does not require Step 05 transport; the actual-history theorem uses it for recursive balance.')
mark('ConjunctiveReturn','kernel_defect_zero_at_recursive_return recursive_scalar_conclusions_with_c7 recursive_evaluated_response_with_c7 recursive_evaluated_c7_and_renewed_response recursive_c7_and_renewed_response normalization_at_every_return','BRIDGE','Connects established scalar, defect, or normalization results to the same actual history. Per-state realization/response inputs remain explicit.')
mark('ConjunctiveReturn','c7_at_every_recursive_return','ALTERNATIVE','Older generic finite-absorber connector. The specialized skew two-term connector avoids that finite-dimensional premise.')
mark('ConjunctiveReturn','recursive_primitive_absorber_identification','ALTERNATIVE','Conditional identification requiring single-channel evaluation; the audit shows this is not an independent derivation of the primitive absorber.')
mark('Exhaustion','ResponseData C7 c7_of_return_identity response_dimension_one dimension_two','MAIN','Defines response exhaustion or supplies its algebraic/dimension consequence. A supplied response interface is not automatically the intrinsic boundary.')
mark('Exhaustion','evaluated','BRIDGE','Constructs the absorber as the actual image of a preserved subspace; does not identify that image with a primitive generated line.')
mark('Exhaustion','SingleChannel singleChannel_iff_eq independent_pair_of_absorber_mismatch scalar_containment_iff_c7','DIAGNOSTIC','Audits the logical strength of a single-channel or scalar-containment condition relative to exhaustion.')
mark('Exhaustion','absorber_eq_of_single_channel','ALTERNATIVE','Valid conditional equality, with single-channel behavior supplied; not an independent source of C7.')
mark('Exhaustion','complexLineModel complexLineModel_satisfies','DIAGNOSTIC','A response-only consistency model, not a complete intrinsic DRK realization.')
mark('GeometricReturn','returnIsometryEquiv isometryEquiv_of_scalar_conclusions recursive_surjective_of_scalar_conclusions','BRIDGE','Packages proved inverse/isometry results for downstream geometry and recursive use.')
mark('JointResponse','Requirements Prior Response NecessityTarget','OPEN TARGET','Names requirement predicates or the necessity goal; does not instantiate them from the full datum.')
mark('JointResponse','exhaustion_of_faithful_channel exhaustion_of_metric_preserving_channel exhaustion_of_finite_metric_channel dimension_two_of_metric_preserving_channel exhaustion_of_kernel_return kernel_defect_of_not_c7 higher_complex_dimension_kernel_defect','ALTERNATIVE','Conditional channel/exhaustion or candidate-exclusion route. Retains its particular channel, rank, or finite-dimensional assumptions; not a new universal DRK requirement.')
mark('JointResponse','twoTerm_return_identity exhaustion_of_twoTerm_kernel_return kernel_defect_of_not_c7_twoTerm','MAIN','The current skew two-term C7 argument and contradiction; no inherited finite-channel premise is required on this route.')
mark('JointResponse','evaluated_response_c7','BRIDGE','Applies the established return identity to an absorber constructed as the image of a preserved boundary subspace.')
mark('JointResponse','absorber_mismatch_has_independent_evaluations single_channel_evaluation_iff_c7','DIAGNOSTIC','Shows the strength of the proposed single-channel identification; does not derive it from the datum.')
mark('JointResponse','identify_evaluated_absorber','ALTERNATIVE','Conditional identification using single-channel evaluation; the accompanying audit prevents treating the input as independently derived.')
mark('JointResponse','horizontal_phase_response_positive phase_balance_requires_horizontal','DIAGNOSTIC','Explicit candidate contact-pairing calculation; the identification with the intrinsic joint evaluation remains separate.')
mark('KernelBoundaryResponse','kernel_isometry kernel_geometricFlow horizontal_isometry','BRIDGE','Canonical covariance calculation consumed by geometric return constructions; not a universal selection theorem.')
mark('KernelBoundaryResponse','one_horizontal_zero centered_two_factorization centered_two_return_real_factorization centered_two_response_c7 two_horizontal_factorization two_remainder_zero two_return_factorization two_return_real_factorization two_return_exists_real_coefficients two_response_c7 third_horizontal third_remainder third_remainder_survives','DIAGNOSTIC','Factorization or retained-remainder calculation in a chosen dimension/chart. An extra retained state direction is not automatically a defect in the maintained kernel.')
mark('KernelGeometryBridge','actual_hasFDerivAt_of_twoTerm_action admitted_variation_iterate_of_twoTerm_action','SUPPORT','Step 05 regularity/transport helper from a verified local two-term formula. A support result, not an extra selection condition; compiled callers are reported separately.')
mark('KernelGeometryBridge','linearReturn actual_local_geometry_of_scalar_action admitted_isometry_of_scalar_action admitted_covering_of_scalar_action admitted_recursive_covering_of_scalar_action admitted_covering_of_stable_presentations carried_isometry_of_kernel_symmetry ballReturn ballReturn_localHomeomorph ballReturn_covering ballReturn_kernel ballReturn_kernelJet ballReturn_readout ballReturn_kernelSection ballEvolution_covering ballEvolution_kernel CH2Return CH2Return_kernel CH2Return_distance carried_CH2_symmetry carried_CH2_recursive_symmetry CH2Return_covering CH2_recursive_covering','BRIDGE','Connects an established scalar/canonical return to an actual action, internal kernel, geometry, or recursive covering. Its verified realization formula remains explicit.')
mark('KernelGeometryCover','MetricFromKernel covering_of_exact_kernel surjective_covering_of_exact_kernel point_kernel_return_of_scalar_conclusions point_covering_of_scalar_conclusions admittedReturn admittedReturn_surjective admitted_covering_of_exact_kernel admitted_covering_of_scalar_conclusions admitted_covering_of_maintained_kernel admitted_recursive_covering_of_scalar_conclusions CH2_surjective_covering_with_readout CH2_surjective_covering CH2_global_homeomorph','BRIDGE','Connects exact kernel comparisons or the existing admitted action to metric/covering conclusions. Keep the relevant metric, point-action, chart, and completeness inputs visible.')
mark('KernelGeometryCover','covering_of_complete_isometry surjective_of_complete_isometry completeCopyHomeomorph','ALTERNATIVE','Complete-copy route to a covering/global inverse. A complete source and local-chart hypotheses remain explicit; onto admitted returns have a shorter route.')
mark('KernelGeometryMeasure','admitted_recursive_metric_measure maintained_kernel_return recursive_maintained_geometry scale_eq_one_after_measure_transport','BRIDGE','Connects the same actual return to a fixed kernel-weighted Hausdorff measure and normalization rigidity. Identifying the manuscript measure and proving analytic reproduction remain open.')
mark('QuadraticEuler','cyclicEquiv cyclic_complex_dimension dimension_two_of_cyclic_response joint_scalar_horizontal_restriction','ALTERNATIVE','Earlier cyclic-response route; its exhaustion/cyclicity input must not be silently imposed on the whole produced state.')
mark('QuadraticReturn','complex_classification','ALTERNATIVE','Older classification starting from a two-dimensional generated algebra and positive periodic return, instead of deriving the algebra dimension from the newer invariant.')
mark('BoundaryTest','central_iff_horizontal_zero horizontal_complex_dimension ch3_center_test invariant_real_linear_readout_zero','DIAGNOSTIC','Family/candidate boundary test; helps assess the geometric response count without establishing full DRK selection.')
step_list=[
('MAIN','The structural datum and exact return are the starting contract.'),
('MAIN','Defines admitted recursive reproduction for the same action.'),
('MAIN','Exact representative and proper carriage constrain an admitted return.'),
('MAIN','Ordinary histories and state recursion; no derivative transport is needed.'),
('SUPPORT','Technical machinery for differentiating recursion. Used by Steps 06, 07 and 16; the special two-term wrapper is an available helper, not a required selection premise.'),
('BRIDGE','Connects whole-state derivative response to the produced pair and renewed admission.'),
('MAIN','Stationarity and joint balance feed the scalar-return argument; the recursive version uses Step 05 support.'),
('BRIDGE','Connects analytic presentation limits to the actual pair output.'),
('BRIDGE','Supplies a phase tangent in a complex realization; its nonzero joint contribution still needs identification.'),
('BRIDGE','Constructs kernel views and an auxiliary basis integral; the point-weight obstruction is diagnostic.'),
('MAIN','Exact normalization at a fixed reproducing measure; not itself a construction of that measure.'),
('MAIN','Exact Gram reproduction gives the operator identity.'),
('MAIN','The kernel-preserving flow gives the skew generator.'),
('MAIN','The two-term invariant yields quadratic closure from nontrivial exact return.'),
('MAIN','Constructs the return-generated complex algebra and Euler return.'),
('MAIN','Combines the actual recursive state, balance and scalar results; uses Step 05 support.'),
('SUPPORT','Audits which inputs supply which conclusions; not an additional mathematical requirement.'),
('MAIN','States precisely which response/absorber equality is C7.'),
('MAIN','The established non-C7 defect contradiction on the skew two-term route.'),
('BRIDGE','Applies the contradiction/scalar results at the actual recursive events.'),
('BRIDGE','Constructs an evaluated-image absorber and proves its equality, with boundary preservation explicit.'),
('DIAGNOSTIC','Shows why a single-channel premise cannot silently supply the missing primitive identification.'),
('MAIN','Downstream C7/Euler implication to complex rank one and n=2, with the geometric count explicit.'),
('DIAGNOSTIC','Dimension-specific candidate factorization; not a proof that all admissible realizations have this dimension.'),
('SUPPORT','Inverse/isometry and endpoint tools for geometry after exact return is established.'),
('BRIDGE','Connects kernel comparisons to metric and covering claims under geometric realization inputs.'),
('BRIDGE','Available bridges from a verified actual-action formula. Availability and actual downstream calls are recorded separately.'),
('BRIDGE','Connects the explicit canonical return to its charts, kernel and distance.'),
('DIAGNOSTIC','Boundary-center and dimension tests in an explicit family.'),
('DIAGNOSTIC','Candidate measure normalization/divergence calculations.'),
('ALTERNATIVE','Optional scalar-defect/Riesz construction; not an added DRK necessity.'),
('ALTERNATIVE','Earlier quadratic/periodic/cyclic routes; preserve their extra inputs and any reused helpers.'),
('DIAGNOSTIC','Future-detection and idempotence diagnostics. Their extra hypotheses do not follow merely from exact kernel return.'),
('OPEN TARGET','Names the full selection and existence goals; the current interfaces do not discharge these goals by definition.'),
('DIAGNOSTIC','Explicit CH2 Lie brackets and dimension; does not establish uniqueness among realizations.'),
('BRIDGE','Connects the kernel inside the state to its evaluated symmetries.'),
('BRIDGE','Connects exact comparisons to the whole-state metric and a fixed measure; intended measure identification remains explicit.')]
steps={str(i):{'role':r,'reason':why} for i,(r,why) in enumerate(step_list,1)}
# Mixed steps retain the role of each individual logical row.
for i,roles in {10:['BRIDGE','BRIDGE','BRIDGE','DIAGNOSTIC'],11:['SUPPORT','SUPPORT','MAIN','MAIN'],17:['SUPPORT']*6,24:['DIAGNOSTIC']*3,26:['BRIDGE','BRIDGE','BRIDGE','ALTERNATIVE','ALTERNATIVE'],33:['SUPPORT','ALTERNATIVE','DIAGNOSTIC'],35:['SUPPORT','DIAGNOSTIC','DIAGNOSTIC','DIAGNOSTIC','DIAGNOSTIC','BRIDGE'],37:['BRIDGE','BRIDGE','SUPPORT','SUPPORT','BRIDGE','BRIDGE','BRIDGE']}.items():
 steps[str(i)]['logic_roles']=roles
spec={'scope':'Active local Drk.lean import closure and the current step-by-step review; frozen imported papers and historical algebraic sources are outside this annotation pass.',
'legend':legend,'modules':{k:{'default_role':v[0],'purpose':v[1]} for k,v in modules.items()},'declarations':overrides,'steps':steps,
'notes':['Roles are editorial routing labels, not axioms, proof status, or claims of mathematical necessity.','SUPPORT can be required by an existing proof and must not be deleted merely because it is supporting.','Compiler references establish use in the current checked implementation. No callers does not imply uselessness; final exported theorems often have none.','A BRIDGE label does not assert that the intended realization has instantiated all its inputs.','The review retains its step numbers and all existing FOL and English statements.']}
Path('docs/lean-review-role-spec.json').write_text(json.dumps(spec,indent=2)+'\n')
print('Module rules',len(modules),'explicit declaration rules',len(overrides),'review steps',len(steps))
