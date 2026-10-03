# FPL Lean map

The [active declaration role index](../../docs/lean-review-roles.md) labels
main results, bridges, support, alternative routes, diagnostics and open
targets. The labels describe their role, not whether their realization inputs
have been discharged. Matching comments appear in every indexed Lean declaration.

October 3 addition: [TraceReturn.lean](../../Drk/Papers/NoFreeParameters/TraceReturn.lean)
computes the determinant derivative of an arbitrary full matrix response:
`d(det U)/dt at 0 = trace Q` when `U(0)=I` and `U'(0)=Q`. No common horizontal
action, covariance, diagonal form, or C7 is used. For a specified block
decomposition, the trace is `trace A + trace D`, with unrestricted cross-block
couplings. Those couplings remain in the determinant and can affect higher
orders.

The existing `trace_zero_of_represented_flow` supplier now calls this general
derivative and no longer takes horizontal sign-flip or swap conditions. Its
dimension-selection caller is otherwise unchanged; that caller still uses
horizontal covariance in the separate dimension-dependent rate argument.

The module connects this derivative to the SAME actual kernel return along
admitted curves. Given a verified local formula
`kernelReturn P (γ t) = det(U t) • P.kernel`, exact reproduction and the datum's
nonzero kernel force `trace Q = 0`; nonzero trace gives actual kernel drift
arbitrarily close to the return. That return formula is a realization input,
not a newly asserted datum clause or a consequence proved from proper carriage.

The Hermitian formula `det(U t) * conj(det(U t)) • P.kernel` instead yields
`Re(trace Q) = 0`. This distinction matters for the existing determinant-kernel
source, whose transformation law pairs holomorphic and antiholomorphic
determinant factors (with a reciprocal on the negative branch). A common unit
phase cancels in that pairing. Identifying a phase-sensitive determinant
representative with the maintained return is still unresolved; neither trace
balance alone nor these bridges prove dimension two. The focused checks are in
[TraceReturnChecks.lean](../../checks/TraceReturnChecks.lean).

October 3 validation: the full `make check` passed (3,092 build jobs,
26 check files and 463 axiom reports), as did the separate supplier audit
(26 reports). Only the existing allowed axioms occurred. The original forward
and contrapositive proof sources were preserved, and all exact arithmetic and
imported-source checks passed. See the
[trace-return validation record](../../output/pdf/contrapositive-selection/trace-return-regression.json).

October 2 addition: [CH2BalancedReturn.lean](../../Drk/Papers/NoFreeParameters/CH2BalancedReturn.lean)
derives the balanced tangent generator `diag(i,-i)` from the existing
commutator difference `H1-H2`, then proves its quadratic, Euler exponential,
determinant-one flow and half/full returns. Its declarations have BRIDGE and
SUPPORT source labels; this addition is not yet included in the earlier review
PDF or generated declaration index. The [supplier audit](return-supplier-audit.md)
records its checked connection to the shorter route's matrix conditions and
the scope of the CH² candidate calculation.

Validation: `make check` passed all 25 check files (451 axiom reports), and the
separate supplier check passed 26 reports. The exact arithmetic checks also
passed. See the [balanced-return verification record](../../output/pdf/contrapositive-selection/balanced-return-regression.json).

September 23 source calculation: [kernel boundary factorization](kernel-boundary-factorization.md)
derives the negative kernel's endpoint response and explicit real return
coefficients in the source's centered C² geometric chart. It proves C7 for
that calculated candidate response without a containment premise. Identifying
this geometric response/flow with the intrinsic whole-state evaluation, and
proving it must have this dimension, remain open. See FPL-T11.

Entry module: `Drk.Papers.NoFreeParameters`. The C7/Euler implication to n=2
is now connected for the generated-boundary response. Full geometric existence
and classification coverage remain separate. The original dimension theorem
takes C7 explicitly. The connected recursive
proof now derives response exhaustion in the skew two-term model without
finite-dimensionality. The evaluated-image route constructs containment;
its intrinsic boundary/primitive-absorber identification remains explicit. The auxiliary tests
remain distinct from the full DRK predicate.

September 23 downstream connection: [C7 + Euler selection](c7-euler-selection.md)
derives the complex response line and n=2 from C7 for the return-generated
absorber and the geometric n−1 count. The existing C7 return proof is also
connected through its shared algebraic core; no new single-channel input is used.

| Claim | File / declarations | Actual scope |
| --- | --- | --- |
| Kernel, metric and measure through the same actual return | [KernelGeometryMeasure.lean](../../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean): `recursive_maintained_geometry`, `state_eq_of_section_eq`, `scale_eq_one_after_measure_transport` | Exact comparisons and predecessors preserve the existing kernel-determined whole-state metric and its fixed diagonal-weighted Hausdorff measure at every actual iterate. No independent isometry or measure-preservation input is used by the main theorem. The section/action formula, full metric readout and intended measure identification remain explicit. See [the logical steps and input audit](kernel-metric-measure.md). |
| FPL-T11: kernel-derived geometric factorization | [KernelBoundaryResponse.lean](../../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean): `kernel_hasDerivAt`, `horizontal_iff_responses_zero`, `centered_two_return_real_factorization`, `centered_two_response_c7` | Calculates the endpoint jet, horizontal subspace, geometric flow and explicit u,Qu coefficients at every nonzero radius in the centered C² chart. C¹ and C³ calculations expose the scope without declaring retained state content a kernel defect. No full DRK identification or universal selection conclusion. |
| Build on C7: complex response and n=2 | [C7Euler.lean](../../Drk/Papers/NoFreeParameters/C7Euler.lean): `generatedComplexEquiv`, `boundary_selection_of_return_c7`, `boundary_dimension_two_of_return_containment`, `recursive_boundary_dimension_two` | The established negative quadratic/Euler return constructs the complex action and generated absorber on a preserved boundary subspace. C7 gives one complex boundary dimension; the same geometric n−1 count gives n=2. A connector derives C7 via the original containment/inverse-identity proof. The boundary can be proper in the ambient RKHS. No complex-line rank or SingleChannel hypothesis is added. See [the argument and exact inputs](c7-euler-selection.md). |
| Primitive-absorber identification: conditional only | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `absorber_mismatch_has_independent_evaluations`, `identify_evaluated_absorber`, `single_channel_evaluation_iff_c7`; [ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean): `recursive_primitive_absorber_identification` | Mismatch produces two independent actual evaluations. Supplying single-channel evaluation excludes them, but for a nonzero primitive line that premise is equivalent to C7 under the same return. The September 23 audit withdraws this route as an independent datum/C6 bridge; the conditional lemmas remain valid. |
| C7 connected to actual recursive reproduction | [ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean): `recursive_scalar_conclusions_with_c7`, `recursive_evaluated_response_with_c7`, `recursive_evaluated_c7_and_renewed_response` | The joint scalar conclusions give zero defect, contradicting the skew two-term non-C7 defect witness without finite-dimensionality. The evaluated-image route constructs its absorber and containment from a generator-preserved boundary subspace. Both recursive events retain scalar conclusions and the complete renewed Σ′ response. Identification with the primitive geometric absorber remains open. See [the connection](c7-evaluation-connection.md). |
| Candidate application and its scope | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `higher_complex_dimension_kernel_defect`; [Exhaustion.lean](../../Drk/Papers/NoFreeParameters/Exhaustion.lean): `scalar_containment_iff_c7` | For every n≥3, a response of complex dimension n−1 mapped into its complex absorber line has a kernel-pair defect. Identifying that map with the intrinsic candidate return remains open. For nonzero scalar transport, containment is equivalent to C7, so the available phase map cannot discharge that premise under non-C7. See [the candidate application](c7-selection.md). |
| Non-C7 gives a kernel defect, conditional response model | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `kernel_defect_of_not_c7` | Directly proves ¬C7 → ∃z,w, Δ_T(z,w)≠0 when the same response T maps the admitted response into its finite-dimensional absorber. No exact-return premise or two-term formula is used. Channel containment is inherited from the existing conditional exhaustion theorem and remains unproved for the intrinsic DRK action. |
| Existential defect criterion | [ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean): `twoTerm_returns_iff_quadratic`, `exists_defect_iff_quadratic_failure`, `exists_defect_of_one_quadratic_failure`; `ConjunctiveReturn.no_kernel_defect_of_scalar_conclusions` | For b≠0 and skew Q, one kernel-pair defect exists iff the mixed-return quadratic identity fails. Failure on one vector suffices. The joint scalar conclusions make all these defects zero; deriving incompatibility with non-C7 from the intrinsic boundary construction remains open. See [the proof attempt](full-conjunction.md). |
| Full conjunction, scalar progress | [ConjunctiveReturn.lean](../../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean): `C7FromFullConjunction`, `scalar_consequences_of_joint_return`, `joint_recursive_consequences`, `normalization_at_every_return` | The full C7 target is recorded as open. The same analytic branch yields recursive pair/response closure, balance and scalar conclusions; the generated algebra's dimension two and Euler/positive return are derived, without channel containment. Actual flow/response formulas remain explicit inputs. See [the attempt and remaining obligations](full-conjunction.md). |
| Direct kernel defect | [ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean): `kernelDefect_eq_gram`, `returns_iff_defect_zero`, `not_returns_of_defect_ne_zero`, `nonzero_gram_has_defect`, `kernelDefect_twoTerm`, `kernelDefect_of_quadratic` | Pointwise returned-minus-maintained Gram kernel equals the Gram-operator defect paired with kernel sections. One nonzero value excludes return without C7. The quadratic family has scalar defect (a²+ω²b²−1)K. Candidate-specific action identification remains necessary; ordinary canonical composition factors are recorded separately in [kernel-defect-test.md](kernel-defect-test.md). |
| Mixed real–phase return invariant | [ReturnInvariant.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean): `quadratic_of_kernel_flow`, `negative_quadratic_of_return`, `ellipse_iff_return`, `eigenmode_invariant`, `det_returnMatrix` | Exact return in aI+bQ is equivalent to a²I−b²Q²=I. For b≠0 it derives quadratic closure; nonzero response gives a positive frequency and a²+ω²b²=1. The same invariant composes and constrains eigenfrequencies, without assuming rank or determining multiplicity. Identifying this family with the intrinsic DRK boundary action remains open. |
| Actual produced response and recursive admission | [ProducedResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean): `pair_hasDerivAt_iff`, `pair_responseSet_eq`, `produced_response_admitted`, `recursive_pair_response`, `recursive_pair_response_mem` | Every actual pair response is exactly (0,w), with w the full actual Σ′ response. Renewed admission retains it through the same recursive history. No chosen channel, rank, future detection or ambient-open admission. This is not a proof of the geometric boundary line claim. |
| Remaining-premise audit | `RecursiveJoint.recursive_detection_iff_cyclicity`; [ResponseGap.lean](../../Drk/Papers/NoFreeParameters/ResponseGap.lean): `actual_pair_response`, `actual_update_is_euler_half_return`, `extra_survives_with_nonzero_balance`, `not_joint_conclusions` | Future detection is equivalent to cyclicity under the other premises. The example's pair derivative is (0,-v): an extra state direction survives in Σ′ without changing K. It refutes whole-chart cyclicity from the analytic conditions, but that chart has not been identified with C7's boundary response. No C7 obstruction or full DRK model is established. |
| Calculated section-state recursion | [SectionRecursion.lean](../../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean): `recursive_domain_iff_fixed`, `transport_fixes_admitted_variation`, `future_detection_iff_initial`, `section_constraintSpace`, `section_return_constraintSpace` | For the explicitly idempotent source projection action, prior production fixes admitted states and admitted curve velocities. Idempotence is an additional hypothesis, not a consequence of exact K return. Repeated coupled tests equal their initial values. The ambient intersection is ker C ∩ ker(CP); the actual returned-kernel derivative gives the whole ambient space. Intrinsic admission/response identification and C5–C7 remain open. |
| Quadratic scalar classification | [QuadraticReturn.lean](../../Drk/Papers/NoFreeParameters/QuadraticReturn.lean): `complex_classification`, `coefficients_of_periodic_return` | A=ℝ[Q], real dimension two, and an actual positive exponential return produce A≃ℂ and e(Q)=iω with ω>0. The quadratic relation and its negative coefficient are derived. These return premises still need a full-datum derivation. |
| Euler and complete horizontal exhaustion | [QuadraticEuler.lean](../../Drk/Papers/NoFreeParameters/QuadraticEuler.lean): `joint_scalar_horizontal_restriction`, `return_flow_formula`, `half_return`, `normalized_half_return`, `least_positive_return`, `cyclicEquiv` | Proves J²=−1, both exact Euler half-returns and least period 2π/ω. C7's nonzero cyclic A-module becomes a complex line under the derived scalar action; no prior complex rank is assumed. Compatible real scalar multiplication is preserved. |
| Joint reproduction/metric results | [MetricReturn.lean](../../Drk/Papers/NoFreeParameters/MetricReturn.lean): `coefficients_of_metric_response`, `complex_classification_of_metric`, `cyclicity_of_actual_action`, `joint_consequences_of_branch` | Exact reproduction supplies stationarity/balance; nonzero phase contribution forces nonzero horizontal response. The quadratic scalar action preserving the real metric gives the complex algebra and positive period; actual channel increments plus metric preservation give complete horizontal cyclic exhaustion. Periodicity and cyclicity are outputs. Intrinsic quadratic generation, the common response realization, phase contribution and channel containment remain explicit. |
| Recursive joint response | [RecursiveResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean): `transport_cocycle`, `AdmittedVariation.iterate`, `recursive_balance`, `exhaustion_of_recursive_balance`; [RecursiveJoint.lean](../../Drk/Papers/NoFreeParameters/RecursiveJoint.lean): `joint_consequences_of_recursion` | Actual output-to-input feedback composes the derivative at successive states. The same admitted variation must satisfy horizontal/real-phase cancellation at every return, without ambient open admission. Future incompatibility excludes a present variation; detection of every off-channel direction gives exhaustion and connects to the scalar/Euler results. Computing those recursive constraints from the intrinsic construction remains open. |
| Joint C5–C7 target | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `Requirements.NecessityTarget`, `necessity_iff_each`, `from_datum`, `failure_excludes_datum` | Full datum and C1–C4 are jointly available. Defines the open target and proves logical bookkeeping; does not assert a proof of that target. |
| Stationary return in the joint argument | [ReturnBalance.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean): `return_hasFDerivAt_zero_of_branch`, `return_hasGradientAt_zero`, `branch_balance`, `exact_return_of_stationary`, `branch_of_stationary_return` | Exact local return gives zero derivative and cancellation through a verified joint response formula. Stationarity throughout a connected open chart plus an exact anchor gives exact return; renewed output admission supplies a structural branch. Intrinsic response identification and C5–C7 necessity remain open. |
| Whole-state response / optional channel criterion | [WholeStateResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean): `response`, `response_space_finrank`, `exhaustion_of_actual_action`, `response_identity_of_open_admission` | The derivative is computed from the actual partial action. Metric preservation retains admitted dimension; local state increments in a finite channel are an optional sufficient hypothesis for exhaustion, not a DRK requirement. Predecessor admission for an idempotent action fixes states and retains all open-chart tangents. |
| C5 phase component | [PhaseResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean): `generated_kernel_supplies_phase`, `phaseLine_equivariant` | Nonzero positive complex K supplies an actual nonzero section-phase derivative and a real line. Boundary/action identification and field selection remain open. |
| Exact K and maintained norm | [KernelTransport.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelTransport.lean): `adjoint_comp_eq_id`, `inner_preserved`, `norm_preserved` | Continuous complex-linear transport returning the Gram kernel preserves the full H_K norm, using density of sections. No separate isometry is supplied. |
| C7 via response preservation | [JointResponse.lean](../../Drk/Papers/NoFreeParameters/JointResponse.lean): `exhaustion_of_kernel_return`, `exhaustion_of_finite_metric_channel`, `dimension_two_of_metric_preserving_channel` | Exhaustion follows when the same norm-preserving response lands in a finite-dimensional admitted channel, without a fixation premise. Channel/action identification remains explicit; the dimension corollary retains the complex-line and CR-count inputs. |
| FPL-001 / C4 | [Analytic.lean](../../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean): common-limit/admission results, `generated_kernel_integral` | Admission forces stable presentations of the same action; a supplied isometric L² realization of H_K gives an integrable kernel pairing returning K. Does not supply the measure or whole-state integral. |
| FPL-001 / C4 follow-up | [KernelRepresentation.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean): `generated_counting_representation`, `basis_independent` | Positive K constructs an integrable representation on Hilbert-basis indices without a supplied L² isometry or measure density. Identifying it with the whole-state action remains open. |
| FPL-002 / C5–C6 | [ScalarResponse.lean](../../Drk/Papers/NoFreeParameters/ScalarResponse.lean): `absorber_rank_one`, `absorber_eq_kernel_orthogonal`, `unique_correction`, `normal_fixed`, `absorber_preserved`, `remainder_in_kernel` | Real Hilbert response space plus nonzero continuous scalar defect yields a canonical real line. Its metric, boundary first-variation interpretation and use by the DRK action remain open. No C7 or rank-one input. |
| Optional scalar route / C7 | Same file: `exhaustion_of_metric_preserving_correction` | If the canonical correction preserves the entire admitted response norm and the absorber is admitted, exhaustion follows. Identification with the full action remains open. |
| FPL-005 / FPL-006 | [Exhaustion.lean](../../Drk/Papers/NoFreeParameters/Exhaustion.lean): `ResponseData.C7`, `response_dimension_one`, `dimension_two`, `dimension_one_excluded`, `higher_dimensions_excluded`, `complexLineModel_satisfies` | Explicit response exhaustion plus a separately supplied complex-line rank and response-degree count. Proves n=2 and excludes n=1 / n≥3 within that model. The example is response-only, not a DRK branch. |
| FPL-T01 | [BoundaryTest.lean](../../Drk/Papers/NoFreeParameters/BoundaryTest.lean): `central_iff_horizontal_zero`, `omega_unitary_invariant`, `bracket_unitary_equivariant`, `vertical_axis_fixed`, `center_preserved_by_bracket_equiv` | Any complex inner product space; explicit Heisenberg bracket. Center is exactly the real axis. |
| FPL-T02 | Same file: `phase_square`, `invariant_real_linear_readout_zero`, `horizontal_complex_dimension`, `ch3_center_test` | No horizontal dimension is selected; linear readout obstruction assumes invariance under −I only. |
| FPL-T03 | [BallNormalization.lean](../../Drk/Papers/NoFreeParameters/BallNormalization.lean): `normalized_radial_mass` | Genuine interval integral, all positive dimensions represented as n+1. |
| FPL-T04 | Same file: `cutoffPrimitive_hasDerivAt`, `raw_radial_cutoff`, `raw_radial_cutoff_tendsto_atTop` | Exact integral and divergent cutoff limit. Does not formalize polar-coordinate change or rule out alternate state norms. |
| FPL-T05 | [Exact arithmetic script](../../scripts/check_ball_family.py) | Finite moment and metric-determinant checks; not a replacement for the full analytic theorem. |

Namespaces: `Drk.FPL.BoundaryTest`, `Drk.FPL.BallNormalization`, and
`Drk.FPL.Exhaustion`, and `Drk.FPL.ScalarResponse`; the analytic bridge is in
`Drk.DRK.Analytic`.
`make check` compiles both the original structural foundation and these new
tests, checks examples and axiom dependencies, and reruns all exact arithmetic.

The mathematical dependency is pinned to mathlib v4.29.1. No historical
`Drk` module or algebraic application bridge is imported. Standard mathlib
axioms (`propext`, `Classical.choice`, `Quot.sound`) are distinguished from
unproved project premises; no custom axiom or `sorryAx` is allowed by the check.

See the [C4–C6 derivation report](c4-c6-derivation.md) for the precise open
construction targets and the [joint C5–C7 report](joint-response-requirements.md)
for the new conditional exhaustion routes. Still to construct: the same
kernel-generated whole-state action, admitted domain, and actual response
linking C1–C7. The original dimension theorem assumes C7; the response-transport
routes derive it under explicit hypotheses. The [quadratic-return route](quadratic-return.md)
now obtains the complex horizontal line from complete cyclic exhaustion by
the generated scalar algebra, while keeping the real vertical line distinct.
Derive and identify that return algebra/action and the geometric response
count, then establish full realization and classification coverage.
See [c7-selection.md](c7-selection.md).

The [joint metric follow-up](joint-datum-results.md) removes positive periodicity
and cyclic exhaustion from the premises of its stronger route. It does not yet
derive intrinsic quadratic generation or channel containment from the datum.
