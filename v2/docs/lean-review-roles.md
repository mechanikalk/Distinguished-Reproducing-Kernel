# Roles in the active Lean argument and review paper

Active local Drk.lean import closure and the current step-by-step review; frozen imported papers and historical algebraic sources are outside this annotation pass.

This is a reading and dependency guide. Roles do not change any theorem, hypothesis, definition, or proof status. A support result can be required by its callers. An exported result can have no library callers and still be worth keeping.

## Labels

| Label | Meaning |
| --- | --- |
| **MAIN** | A central datum, return, contradiction, or dimension statement in the argument being reviewed. This label does not mean that its hypotheses have all been derived from DRK. |
| **BRIDGE** | Connects representations, actual state updates, recursion, geometry, or measure. A proved conditional bridge can still require realization inputs. |
| **SUPPORT** | A definition, calculation, or proof helper used to establish or express other results. Keep its details outside the shortest conceptual reading path; support does not mean dispensable. |
| **ALTERNATIVE** | A sufficient route with additional or different hypotheses. It is retained for reference and is not another requirement imposed on the datum. |
| **DIAGNOSTIC** | A candidate calculation, test model, obstruction, or audit of a proposed inference. It is not a universal selection result. |
| **OPTIONAL TARGET** | Optional bookkeeping for one necessity/selection proof route. These interfaces are not mandatory intermediate results or additional hypotheses. Their definitions do not assert a proof of the displayed endpoint. |

## Recommended reading

Read Steps 01-04 for the datum and actual recursion, then 12-15 for the return invariant and Euler algebra. Step 34 describes optional target bookkeeping and the separate symmetry/Euler/determinant dimension route; its target interfaces are not mandatory prerequisites. Steps 18-19 and 23 retain the C7-based route. Step 11 is the fixed-measure normalization branch. Steps 07 and 16 explain the current actual-history derivation of balance and scalar conclusions.

The checked companion `output/pdf/kernel-state-tests/IsotropicSelection.lean` proves `dimension_two_from_existing_euler`: the established nonzero Euler quadratic, horizontal covariance and determinant-one flow for the same representation imply matrix dimension two. Complete horizontal factorization follows afterwards. No separate full-geometric-response or exhaustion premise occurs in this theorem. The companion is outside the active Drk import closure; connecting the supplied symmetry and determinant facts is the next task on that route.

Step 05 is SUPPORT: admitted curves and derivative transport support the recursive response proof. Ordinary state reproduction already appears in Step 04. The particular local two-term derivative wrapper is an available helper, not an added selection requirement.

Response retained in Sigma-prime is the actual successor component. It is not an assertion that every produced variation lies in a generated boundary line. A temporal state history and an algebra-generated response orbit are also different constructions. Neither belongs in the direct matrix theorem as an additional hypothesis.

## Compiler evidence for Step 05

**RecursiveResponse.AdmittedVariation.iterate**

Named body consumers: `KernelGeometryBridge.admitted_variation_iterate_of_twoTerm_action`, `ProducedResponse.recursive_pair_response_mem`, `RecursiveResponse.recursive_constraint`.

Actual-history path: `ConjunctiveReturn.joint_recursive_consequences` → `ProducedResponse.recursive_pair_response_mem` → `RecursiveResponse.AdmittedVariation.iterate`.

A missing path describes this implementation; it does not prove that every mathematically possible proof can omit the concept.

**RecursiveResponse.transport**

Named body consumers: `ConjunctiveReturn.joint_recursive_consequences`, `ConjunctiveReturn.recursive_c7_and_renewed_response`, `ConjunctiveReturn.recursive_evaluated_c7_and_renewed_response`, `ProducedResponse.recursive_pair_response`, `ProducedResponse.recursive_pair_response_mem`, `RecursiveJoint.cyclicity_of_recursive_constraints`, `RecursiveJoint.joint_consequences_of_recursion`, `RecursiveJoint.recursive_detection_iff_cyclicity`, `RecursiveResponse.AdmittedVariation.iterate`, `RecursiveResponse.exhaustion_of_recursive_balance`, `RecursiveResponse.exhaustion_of_recursive_constraints`, `RecursiveResponse.future_failure_excludes_variation`, `RecursiveResponse.hasFDerivAt_orbit`, `RecursiveResponse.recursiveConstraintSpace`, `RecursiveResponse.recursive_balance`, `RecursiveResponse.recursive_constraint`, `RecursiveResponse.transport_cocycle`, `RecursiveResponse.transport_ne_zero`, `RecursiveResponse.transport_norm`, `RecursiveResponse.variation_mem_recursiveConstraintSpace`, `ResponseGap.extra_balances_forever`, `ResponseGap.extra_outside_each_channel`, `ResponseGap.extra_survives_with_nonzero_balance`, `ResponseGap.transported_variation`, `SectionRecursion.future_detection_iff_initial`, `SectionRecursion.recursive_test_eq_initial`, `SectionRecursion.section_constraintSpace`, `SectionRecursion.section_return_constraintSpace`, `SectionRecursion.section_transport_succ`, `SectionRecursion.transport_fixes_admitted_variation`.

Actual-history path: `ConjunctiveReturn.joint_recursive_consequences` → `RecursiveResponse.transport`.

A missing path describes this implementation; it does not prove that every mathematically possible proof can omit the concept.

**KernelGeometryBridge.actual_hasFDerivAt_of_twoTerm_action**

Named body consumers: `KernelGeometryBridge.actual_local_geometry_of_scalar_action`, `KernelGeometryBridge.admitted_variation_iterate_of_twoTerm_action`.

No compiled body-reference path from `joint_recursive_consequences` to this particular declaration.

A missing path describes this implementation; it does not prove that every mathematically possible proof can omit the concept.

**KernelGeometryBridge.admitted_variation_iterate_of_twoTerm_action**

Named body consumers: none.

No compiled body-reference path from `joint_recursive_consequences` to this particular declaration.

A missing path describes this implementation; it does not prove that every mathematically possible proof can omit the concept.


## Direct route: existing suppliers, not new inputs

The [compiled route audit](lean-direct-route-audit.json) finds no state-history, derivative-transport, produced-response, or C7 dependency in either the standalone scalar-return theorem or the direct matrix dimension theorem. This does not erase their actual signature inputs.

| Item | Existing supplier | Treatment |
| --- | --- | --- |
| Positive frequency and quadratic identity | C7Euler.returnFrequency_pos and C7Euler.returnFrequency_square extract the existing ScalarConclusions witness. | Derived; reuse, do not resupply independently. |
| Normalized generator | ConjunctiveReturn.normalized Q omega and normalized_mul. | A definition from the same Q, not a new physical operator or extra hypothesis. |
| Represented Euler formula | IsotropicSelection.represented_euler_formula transfers the established exponential identity through the existing real-algebra representation. | Derived; no second unrelated flow required. |
| Trace balance | IsotropicSelection.trace_zero_of_covariance_det_euler. | Derived from the same determinant-one Euler flow and covariance; not an additional assumption. |
| Complete horizontal factorization | IsotropicSelection.complete_factorization_of_matrix_conditions. | Downstream result of dimension selection; no input exhaustion premise. |
| Horizontal covariance and determinant-one flow | Supplied hflip/hswap and hdet of dimension_two_from_existing_euler. | Trace existing symmetry/determinant results for this same represented generator before calling either a missing datum requirement. Kernel symmetry alone and a differently represented determinant must not be identified merely by renaming. |

## Review steps

| Step | Role | Reason |
| --- | --- | --- |
| 01. The datum and one exact kernel return | **MAIN** | The structural datum and exact return are the starting contract. |
| 02. The recursively admitted domain | **MAIN** | Defines admitted recursive reproduction for the same action. |
| 03. Exact return excludes a changed representative | **MAIN** | Exact representative and proper carriage constrain an admitted return. |
| 04. Histories and the actual recursive state map | **MAIN** | Ordinary histories and state recursion; no derivative transport is needed. |
| 05. Admitted variations and recursive transport | **SUPPORT** | Technical machinery for differentiating recursion. Used by Steps 06, 07 and 16; the special two-term wrapper is an available helper, not a required selection premise. |
| 06. The whole produced response is retained | **BRIDGE** | Retains the actual produced-state response in Sigma-prime. No rank, cyclicity or generated-line restriction follows from this retention. |
| 07. Stationary kernel return and response balance | **MAIN** | Stationarity and joint balance feed the scalar-return argument; the recursive version uses Step 05 support. |
| 08. Analytic evaluation and presentation independence | **BRIDGE** | Connects analytic presentation limits to the actual pair output. |
| 09. A nonzero complex kernel supplies a real phase line | **BRIDGE** | Supplies a phase tangent in a complex realization; its nonzero joint contribution still needs identification. |
| 10. Kernel-generated representation and its measure | **BRIDGE** | Constructs kernel views and an auxiliary basis integral; the point-weight obstruction is diagnostic. |
| 11. Fixed measure forbids scalar repair | **MAIN** | Exact normalization at a fixed reproducing measure; not itself a construction of that measure. |
| 12. Kernel preservation determines the Gram operator | **MAIN** | Exact Gram reproduction gives the operator identity. |
| 13. A preserving flow gives a skew generator | **MAIN** | The kernel-preserving flow gives the skew generator. |
| 14. The two-term return and its invariant | **MAIN** | The two-term invariant yields quadratic closure from nontrivial exact return. |
| 15. Complexity and Euler return from the quadratic | **MAIN** | Constructs the return-generated complex algebra and Euler return. |
| 16. The full conjunction on the actual orbit | **MAIN** | Packages scalar conclusions and retained response over the actual state history. This assembly is not a dependency of the standalone scalar theorem or direct matrix dimension theorem. |
| 17. Which conjunction inputs are actually used? | **SUPPORT** | Audits which inputs supply which conclusions; not an additional mathematical requirement. |
| 18. C7: what equality is being proved? | **MAIN** | C7 is equality of a specified boundary subspace and absorber; it is distinct from retaining the whole produced response in Sigma-prime. |
| 19. The established C7 contradiction and kernel defect | **MAIN** | Established non-C7 defect contradiction for the specified boundary subspace. Its containment premise is local to this route, not a restriction on all produced content. |
| 20. C7 is connected to the actual recursive return | **BRIDGE** | Applies the contradiction/scalar results at the actual recursive events. |
| 21. The evaluated-image absorber closes without a size bound | **BRIDGE** | Constructs an evaluated-image absorber and proves its equality, with boundary preservation explicit. |
| 22. Auditing a proposed single-channel bridge | **DIAGNOSTIC** | Shows why a single-channel premise cannot silently supply the missing primitive identification. |
| 23. From C7 and Euler action to complex dimension two | **MAIN** | C7-based dimension route for a generated boundary absorber. Its algebraic orbit and boundary count are not inputs to the direct matrix route. |
| 24. Concrete factorization in two complex dimensions | **DIAGNOSTIC** | Dimension-specific candidate factorization; not a proof that all admissible realizations have this dimension. |
| 25. The reverse return and geometric completeness | **SUPPORT** | Inverse/isometry and endpoint tools for geometry after exact return is established. |
| 26. Exact point kernels, metrics, and a covering | **BRIDGE** | Connects kernel comparisons to metric and covering claims under geometric realization inputs. |
| 27. Bridges from a verified actual-action formula | **BRIDGE** | Available bridges from a verified actual-action formula. Availability and actual downstream calls are recorded separately. |
| 28. The canonical ball return has its own charts and cover | **BRIDGE** | Connects the explicit canonical return to its charts, kernel and distance. |
| 29. The vertical center and horizontal dimension | **DIAGNOSTIC** | Boundary-center and dimension tests in an explicit family. |
| 30. Radial normalization tests | **DIAGNOSTIC** | Candidate measure normalization/divergence calculations. |
| 31. The scalar Riesz absorber is an optional route | **ALTERNATIVE** | Optional scalar-defect/Riesz construction; not an added DRK necessity. |
| 32. Earlier quadratic and metric routes | **ALTERNATIVE** | Earlier quadratic/periodic/cyclic routes; preserve their extra inputs and any reused helpers. |
| 33. Recursive detection and the idempotence diagnostic | **DIAGNOSTIC** | Future-detection and idempotence diagnostics. Their extra hypotheses do not follow merely from exact kernel return. |
| 34. Optional target interfaces and a direct route | **OPTIONAL TARGET** | Optional necessity/selection packaging. The direct matrix dimension route uses the established Euler quadratic, horizontal covariance and determinant-one flow; no additional full-response or exhaustion hypothesis is supplied. |
| 35. The CH2 tangent commutators and Euler action | **DIAGNOSTIC** | Explicit CH2 Lie brackets and dimension; does not establish uniqueness among realizations. |
| 36. The internal kernel inherits symmetry through reproduction | **BRIDGE** | Connects the kernel inside the state to its evaluated symmetries. |
| 37. Exact return, whole-state metric, and measure | **BRIDGE** | Connects exact comparisons to the whole-state metric and a fixed measure; intended measure identification remains explicit. |

## Module coverage

| Module | Declarations | Role counts |
| --- | ---: | --- |
| Analytic | 12 | BRIDGE: 4, SUPPORT: 8 |
| BallNormalization | 7 | DIAGNOSTIC: 7 |
| BoundaryTest | 16 | DIAGNOSTIC: 4, SUPPORT: 12 |
| C7Euler | 19 | BRIDGE: 4, MAIN: 9, SUPPORT: 6 |
| CH2LieCommutators | 50 | BRIDGE: 2, DIAGNOSTIC: 10, SUPPORT: 38 |
| Closure | 18 | MAIN: 10, SUPPORT: 8 |
| ConjunctiveReturn | 22 | ALTERNATIVE: 2, BRIDGE: 6, MAIN: 8, OPTIONAL TARGET: 1, SUPPORT: 5 |
| Exhaustion | 16 | ALTERNATIVE: 1, BRIDGE: 1, DIAGNOSTIC: 6, MAIN: 5, SUPPORT: 3 |
| FixedMeasure | 4 | MAIN: 1, SUPPORT: 3 |
| GeometricReturn | 18 | BRIDGE: 3, SUPPORT: 15 |
| History | 13 | MAIN: 4, SUPPORT: 9 |
| JointResponse | 26 | ALTERNATIVE: 8, BRIDGE: 1, DIAGNOSTIC: 4, MAIN: 3, OPTIONAL TARGET: 4, SUPPORT: 6 |
| KernelBoundaryResponse | 52 | BRIDGE: 3, DIAGNOSTIC: 13, SUPPORT: 36 |
| KernelCarriage | 15 | BRIDGE: 7, SUPPORT: 8 |
| KernelGeometryBridge | 32 | BRIDGE: 23, SUPPORT: 9 |
| KernelGeometryCover | 26 | ALTERNATIVE: 3, BRIDGE: 14, SUPPORT: 9 |
| KernelGeometryMeasure | 10 | BRIDGE: 4, SUPPORT: 6 |
| KernelRealization | 9 | BRIDGE: 4, SUPPORT: 5 |
| KernelRepresentation | 6 | BRIDGE: 3, SUPPORT: 3 |
| KernelTransport | 4 | MAIN: 2, SUPPORT: 2 |
| MetricReturn | 12 | ALTERNATIVE: 12 |
| PhaseResponse | 10 | BRIDGE: 2, SUPPORT: 8 |
| PointMeasureObstruction | 3 | DIAGNOSTIC: 3 |
| ProducedResponse | 7 | BRIDGE: 2, SUPPORT: 5 |
| QuadraticEuler | 18 | ALTERNATIVE: 4, SUPPORT: 14 |
| QuadraticReturn | 13 | ALTERNATIVE: 1, SUPPORT: 12 |
| RecursiveJoint | 3 | ALTERNATIVE: 3 |
| RecursiveResponse | 17 | ALTERNATIVE: 2, MAIN: 1, SUPPORT: 14 |
| ResponseGap | 32 | DIAGNOSTIC: 32 |
| ReturnBalance | 10 | ALTERNATIVE: 2, MAIN: 4, SUPPORT: 4 |
| ReturnInvariant | 28 | MAIN: 13, SUPPORT: 15 |
| ScalarResponse | 16 | ALTERNATIVE: 16 |
| SectionRecursion | 14 | DIAGNOSTIC: 14 |
| WholeStateResponse | 23 | ALTERNATIVE: 3, BRIDGE: 5, DIAGNOSTIC: 3, SUPPORT: 12 |

## Every indexed declaration

The full [TSV index](lean-review-roles.tsv) and [JSON dependency record](lean-review-roles.json) include status, fully qualified names, paths, current source lines, and direct body/signature consumers. Anonymous instances and section setup are labelled SUPPORT at module level; compiler-generated constructors, projections and auxiliaries are grouped under their named owner.

| Declaration | Role | Definition or theorem | Source |
| --- | --- | --- | --- |
| `Analytic.Presentations` | **SUPPORT** | definition / interface / instance | [line 25](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L25) |
| `Analytic.StableAt` | **SUPPORT** | definition / interface / instance | [line 36](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L36) |
| `Analytic.stable_unique` | **SUPPORT** | proved with signature inputs | [line 42](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L42) |
| `Analytic.unequal_limits_exclude_stability` | **SUPPORT** | proved with signature inputs | [line 48](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L48) |
| `Analytic.missing_limit_excludes_stability` | **SUPPORT** | proved with signature inputs | [line 58](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L58) |
| `Analytic.Realizes` | **BRIDGE** | definition / interface / instance | [line 75](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L75) |
| `Analytic.admitted_has_common_limit` | **SUPPORT** | proved with signature inputs | [line 79](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L79) |
| `Analytic.transition_has_common_exact_pair` | **BRIDGE** | proved with signature inputs | [line 85](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L85) |
| `Analytic.unstable_excludes_admission` | **SUPPORT** | proved with signature inputs | [line 91](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L91) |
| `Analytic.kernel_integrand_integrable` | **SUPPORT** | proved with signature inputs | [line 106](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L106) |
| `Analytic.integral_returns_kernel` | **BRIDGE** | proved with signature inputs | [line 113](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L113) |
| `Analytic.generated_kernel_integral` | **BRIDGE** | proved with signature inputs | [line 125](../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean#L125) |
| `Closure.ClosureProposal` | **MAIN** | definition / interface / instance | [line 21](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L21) |
| `Closure.successor` | **SUPPORT** | definition / interface / instance | [line 34](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L34) |
| `Closure.successor_of_output` | **SUPPORT** | proved with signature inputs | [line 38](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L38) |
| `Closure.WellDefined` | **SUPPORT** | definition / interface / instance | [line 44](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L44) |
| `Closure.ExactReturn` | **MAIN** | definition / interface / instance | [line 50](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L50) |
| `Closure.exactReturn_wellDefined` | **SUPPORT** | proved with signature inputs | [line 54](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L54) |
| `Closure.exactReturn_output_unique` | **SUPPORT** | proved with signature inputs | [line 60](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L60) |
| `Closure.AdmittedDomain` | **MAIN** | definition / interface / instance | [line 66](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L66) |
| `Closure.Transition` | **MAIN** | definition / interface / instance | [line 78](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L78) |
| `Closure.Reproduces` | **MAIN** | definition / interface / instance | [line 82](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L82) |
| `Closure.successor_of_transition` | **SUPPORT** | proved with signature inputs | [line 86](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L86) |
| `Closure.ReproductiveBranch` | **MAIN** | definition / interface / instance | [line 92](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L92) |
| `Closure.kernel_drift_excludes_transition` | **MAIN** | proved with signature inputs | [line 98](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L98) |
| `Closure.reproduces_iff_output_admitted` | **SUPPORT** | proved with signature inputs | [line 108](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L108) |
| `Closure.transition_carries_both` | **MAIN** | proved with signature inputs | [line 120](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L120) |
| `Closure.output_without_proper_carriage_excludes_transition` | **MAIN** | proved with signature inputs | [line 126](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L126) |
| `Closure.transition_output_unique` | **SUPPORT** | proved with signature inputs | [line 131](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L131) |
| `Closure.recursiveClosure_iff` | **MAIN** | proved with signature inputs | [line 143](../Drk/Papers/DistinguishedReproducingKernel/Closure.lean#L143) |
| `FixedMeasure.convolution` | **SUPPORT** | definition / interface / instance | [line 23](../Drk/Papers/DistinguishedReproducingKernel/FixedMeasure.lean#L23) |
| `FixedMeasure.ReproducesWith` | **SUPPORT** | definition / interface / instance | [line 28](../Drk/Papers/DistinguishedReproducingKernel/FixedMeasure.lean#L28) |
| `FixedMeasure.convolution_scale` | **SUPPORT** | proved with signature inputs | [line 33](../Drk/Papers/DistinguishedReproducingKernel/FixedMeasure.lean#L33) |
| `FixedMeasure.scale_eq_one_of_same_measure` | **MAIN** | proved with signature inputs | [line 45](../Drk/Papers/DistinguishedReproducingKernel/FixedMeasure.lean#L45) |
| `History.Chain` | **SUPPORT** | definition / interface / instance | [line 16](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L16) |
| `History.Chain.start_admitted` | **SUPPORT** | proved with signature inputs | [line 21](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L21) |
| `History.Chain.end_admitted` | **SUPPORT** | proved with signature inputs | [line 27](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L27) |
| `History.Chain.snoc` | **SUPPORT** | proved with signature inputs | [line 33](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L33) |
| `History.finite_predecessors` | **SUPPORT** | proved with signature inputs | [line 40](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L40) |
| `History.finite_successors` | **SUPPORT** | proved with signature inputs | [line 50](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L50) |
| `History.finite_prior_and_further_closure` | **SUPPORT** | proved with signature inputs | [line 61](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L61) |
| `History.orbit` | **MAIN** | definition / interface / instance | [line 79](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L79) |
| `History.produced_transition` | **SUPPORT** | proved with signature inputs | [line 84](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L84) |
| `History.admitted_image_eq` | **MAIN** | proved with signature inputs | [line 94](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L94) |
| `History.orbit_admitted` | **MAIN** | proved with signature inputs | [line 106](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L106) |
| `History.orbit_output` | **MAIN** | proved with signature inputs | [line 117](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L117) |
| `History.orbit_chain` | **SUPPORT** | proved with signature inputs | [line 126](../Drk/Papers/DistinguishedReproducingKernel/History.lean#L126) |
| `KernelCarriage.KernelCarriage` | **BRIDGE** | definition / interface / instance | [line 27](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L27) |
| `KernelCarriage.kernelIn_eq` | **SUPPORT** | proved with signature inputs | [line 36](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L36) |
| `KernelCarriage.transition_kernelIn` | **SUPPORT** | proved with signature inputs | [line 41](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L41) |
| `KernelCarriage.value` | **SUPPORT** | definition / interface / instance | [line 48](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L48) |
| `KernelCarriage.value_eq` | **SUPPORT** | proved with signature inputs | [line 52](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L52) |
| `KernelCarriage.Symmetry` | **SUPPORT** | definition / interface / instance | [line 60](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L60) |
| `KernelCarriage.symmetry_iff` | **BRIDGE** | proved with signature inputs | [line 66](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L66) |
| `KernelCarriage.transition_symmetry` | **BRIDGE** | proved with signature inputs | [line 72](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L72) |
| `KernelCarriage.readout_invariant` | **SUPPORT** | proved with signature inputs | [line 80](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L80) |
| `KernelCarriage.iterate_kernelIn` | **SUPPORT** | proved with signature inputs | [line 92](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L92) |
| `KernelCarriage.iterate_symmetry` | **BRIDGE** | proved with signature inputs | [line 98](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L98) |
| `KernelCarriage.orbit_kernelIn` | **SUPPORT** | proved with signature inputs | [line 107](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L107) |
| `KernelCarriage.carried_value` | **BRIDGE** | proved with signature inputs | [line 122](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L122) |
| `KernelCarriage.carried_section_apply` | **BRIDGE** | proved with signature inputs | [line 129](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L129) |
| `KernelCarriage.carried_section_symmetry` | **BRIDGE** | proved with signature inputs | [line 136](../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean#L136) |
| `KernelRealization.KernelRealization` | **BRIDGE** | definition / interface / instance | [line 22](../Drk/Papers/DistinguishedReproducingKernel/KernelRealization.lean#L22) |
| `KernelRealization.value` | **SUPPORT** | definition / interface / instance | [line 34](../Drk/Papers/DistinguishedReproducingKernel/KernelRealization.lean#L34) |
| `KernelRealization.sectionAt` | **SUPPORT** | definition / interface / instance | [line 38](../Drk/Papers/DistinguishedReproducingKernel/KernelRealization.lean#L38) |
| `KernelRealization.value_eq` | **SUPPORT** | proved with signature inputs | [line 41](../Drk/Papers/DistinguishedReproducingKernel/KernelRealization.lean#L41) |
| `KernelRealization.section_apply` | **SUPPORT** | proved with signature inputs | [line 46](../Drk/Papers/DistinguishedReproducingKernel/KernelRealization.lean#L46) |
| `KernelRealization.section_inner` | **SUPPORT** | proved with signature inputs | [line 51](../Drk/Papers/DistinguishedReproducingKernel/KernelRealization.lean#L51) |
| `KernelRealization.returned_value` | **BRIDGE** | proved with signature inputs | [line 58](../Drk/Papers/DistinguishedReproducingKernel/KernelRealization.lean#L58) |
| `KernelRealization.ofScalarKernel` | **BRIDGE** | definition / interface / instance | [line 69](../Drk/Papers/DistinguishedReproducingKernel/KernelRealization.lean#L69) |
| `KernelRealization.ofKernel` | **BRIDGE** | definition / interface / instance | [line 79](../Drk/Papers/DistinguishedReproducingKernel/KernelRealization.lean#L79) |
| `KernelRepresentation.integrand` | **SUPPORT** | definition / interface / instance | [line 27](../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean#L27) |
| `KernelRepresentation.basis_integrand_integrable` | **SUPPORT** | proved with signature inputs | [line 31](../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean#L31) |
| `KernelRepresentation.basis_integral_returns_kernel` | **SUPPORT** | proved with signature inputs | [line 39](../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean#L39) |
| `KernelRepresentation.basis_independent` | **BRIDGE** | proved with signature inputs | [line 55](../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean#L55) |
| `KernelRepresentation.exists_counting_representation` | **BRIDGE** | proved with signature inputs | [line 66](../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean#L66) |
| `KernelRepresentation.generated_counting_representation` | **BRIDGE** | proved with signature inputs | [line 77](../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean#L77) |
| `KernelTransport.ReturnsKernel` | **MAIN** | definition / interface / instance | [line 23](../Drk/Papers/DistinguishedReproducingKernel/KernelTransport.lean#L23) |
| `KernelTransport.adjoint_comp_eq_id` | **MAIN** | proved with signature inputs | [line 29](../Drk/Papers/DistinguishedReproducingKernel/KernelTransport.lean#L29) |
| `KernelTransport.inner_preserved` | **SUPPORT** | proved with signature inputs | [line 49](../Drk/Papers/DistinguishedReproducingKernel/KernelTransport.lean#L49) |
| `KernelTransport.norm_preserved` | **SUPPORT** | proved with signature inputs | [line 56](../Drk/Papers/DistinguishedReproducingKernel/KernelTransport.lean#L56) |
| `PhaseResponse.orbit` | **SUPPORT** | definition / interface / instance | [line 31](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L31) |
| `PhaseResponse.phaseLine` | **SUPPORT** | definition / interface / instance | [line 34](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L34) |
| `PhaseResponse.tangent_ne_zero` | **SUPPORT** | proved with signature inputs | [line 37](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L37) |
| `PhaseResponse.phaseLine_rank_one` | **SUPPORT** | proved with signature inputs | [line 41](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L41) |
| `PhaseResponse.orbit_hasDerivAt_zero` | **SUPPORT** | proved with signature inputs | [line 46](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L46) |
| `PhaseResponse.phaseLine_equivariant` | **SUPPORT** | proved with signature inputs | [line 54](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L54) |
| `PhaseResponse.common_phase_preserves_pairing` | **SUPPORT** | proved with signature inputs | [line 64](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L64) |
| `PhaseResponse.exists_nonzero_section` | **SUPPORT** | proved with signature inputs | [line 76](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L76) |
| `PhaseResponse.kernel_supplies_phase` | **BRIDGE** | proved with signature inputs | [line 85](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L85) |
| `PhaseResponse.generated_kernel_supplies_phase` | **BRIDGE** | proved with signature inputs | [line 98](../Drk/Papers/DistinguishedReproducingKernel/PhaseResponse.lean#L98) |
| `PointMeasureObstruction.finiteKernel` | **DIAGNOSTIC** | definition / interface / instance | [line 19](../Drk/Papers/DistinguishedReproducingKernel/PointMeasureObstruction.lean#L19) |
| `PointMeasureObstruction.finiteKernel_posDef` | **DIAGNOSTIC** | proved with signature inputs | [line 23](../Drk/Papers/DistinguishedReproducingKernel/PointMeasureObstruction.lean#L23) |
| `PointMeasureObstruction.no_diagonal_reproduction` | **DIAGNOSTIC** | proved with signature inputs | [line 27](../Drk/Papers/DistinguishedReproducingKernel/PointMeasureObstruction.lean#L27) |
| `ProducedResponse.realized_pair_of_admitted` | **SUPPORT** | proved with signature inputs | [line 31](../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean#L31) |
| `ProducedResponse.pair_hasDerivAt_iff` | **SUPPORT** | proved with signature inputs | [line 43](../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean#L43) |
| `ProducedResponse.responseSet` | **SUPPORT** | definition / interface / instance | [line 67](../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean#L67) |
| `ProducedResponse.pair_responseSet_eq` | **BRIDGE** | proved with signature inputs | [line 76](../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean#L76) |
| `ProducedResponse.produced_response_admitted` | **SUPPORT** | proved with signature inputs | [line 92](../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean#L92) |
| `ProducedResponse.recursive_pair_response` | **SUPPORT** | proved with signature inputs | [line 104](../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean#L104) |
| `ProducedResponse.recursive_pair_response_mem` | **BRIDGE** | proved with signature inputs | [line 125](../Drk/Papers/DistinguishedReproducingKernel/ProducedResponse.lean#L125) |
| `RecursiveResponse.transport` | **SUPPORT** | definition / interface / instance | [line 29](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L29) |
| `RecursiveResponse.hasFDerivAt_orbit` | **SUPPORT** | proved with signature inputs | [line 36](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L36) |
| `RecursiveResponse.transport_cocycle` | **SUPPORT** | proved with signature inputs | [line 52](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L52) |
| `RecursiveResponse.transport_norm` | **SUPPORT** | proved with signature inputs | [line 70](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L70) |
| `RecursiveResponse.transport_ne_zero` | **SUPPORT** | proved with signature inputs | [line 86](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L86) |
| `RecursiveResponse.AdmittedVariation` | **SUPPORT** | definition / interface / instance | [line 101](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L101) |
| `RecursiveResponse.AdmittedVariation.admitted` | **SUPPORT** | proved with signature inputs | [line 106](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L106) |
| `RecursiveResponse.AdmittedVariation.iterate` | **SUPPORT** | proved with signature inputs | [line 114](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L114) |
| `RecursiveResponse.constraint_of_admitted_variation` | **SUPPORT** | proved with signature inputs | [line 135](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L135) |
| `RecursiveResponse.recursive_constraint` | **SUPPORT** | proved with signature inputs | [line 150](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L150) |
| `RecursiveResponse.future_failure_excludes_variation` | **SUPPORT** | proved with signature inputs | [line 164](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L164) |
| `RecursiveResponse.recursiveConstraintSpace` | **SUPPORT** | definition / interface / instance | [line 178](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L178) |
| `RecursiveResponse.variation_mem_recursiveConstraintSpace` | **SUPPORT** | proved with signature inputs | [line 183](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L183) |
| `RecursiveResponse.exhaustion_of_recursive_constraints` | **ALTERNATIVE** | proved with signature inputs | [line 200](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L200) |
| `RecursiveResponse.recursive_balance` | **MAIN** | proved with signature inputs | [line 227](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L227) |
| `RecursiveResponse.balanced_contributions_nonzero_iff` | **SUPPORT** | proved with signature inputs | [line 258](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L258) |
| `RecursiveResponse.exhaustion_of_recursive_balance` | **ALTERNATIVE** | proved with signature inputs | [line 269](../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean#L269) |
| `ReturnBalance.kernelReturn` | **SUPPORT** | definition / interface / instance | [line 31](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L31) |
| `ReturnBalance.kernelReturn_of_output` | **SUPPORT** | proved with signature inputs | [line 36](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L36) |
| `ReturnBalance.return_hasFDerivAt_zero` | **SUPPORT** | proved with signature inputs | [line 43](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L43) |
| `ReturnBalance.return_hasFDerivAt_zero_of_branch` | **MAIN** | proved with signature inputs | [line 53](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L53) |
| `ReturnBalance.return_hasGradientAt_zero` | **MAIN** | proved with signature inputs | [line 69](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L69) |
| `ReturnBalance.stationary_balance` | **MAIN** | proved with signature inputs | [line 89](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L89) |
| `ReturnBalance.branch_balance` | **MAIN** | proved with signature inputs | [line 108](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L108) |
| `ReturnBalance.horizontal_nonzero_of_balance` | **SUPPORT** | proved with signature inputs | [line 123](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L123) |
| `ReturnBalance.exact_return_of_stationary` | **ALTERNATIVE** | proved with signature inputs | [line 133](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L133) |
| `ReturnBalance.branch_of_stationary_return` | **ALTERNATIVE** | proved with signature inputs | [line 146](../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean#L146) |
| `ReturnInvariant.twoTerm` | **MAIN** | definition / interface / instance | [line 28](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L28) |
| `ReturnInvariant.gram_identity` | **MAIN** | proved with signature inputs | [line 33](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L33) |
| `ReturnInvariant.twoTerm_mul` | **SUPPORT** | proved with signature inputs | [line 47](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L47) |
| `ReturnInvariant.returns_iff_gram` | **MAIN** | proved with signature inputs | [line 62](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L62) |
| `ReturnInvariant.skew_of_kernel_flow` | **MAIN** | proved with signature inputs | [line 74](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L74) |
| `ReturnInvariant.twoTerm_returns_iff` | **SUPPORT** | proved with signature inputs | [line 97](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L97) |
| `ReturnInvariant.quadratic_of_return` | **MAIN** | proved with signature inputs | [line 104](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L104) |
| `ReturnInvariant.quadratic_of_kernel_flow` | **SUPPORT** | proved with signature inputs | [line 119](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L119) |
| `ReturnInvariant.negative_quadratic_of_return` | **MAIN** | proved with signature inputs | [line 129](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L129) |
| `ReturnInvariant.gram_of_quadratic` | **SUPPORT** | proved with signature inputs | [line 172](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L172) |
| `ReturnInvariant.kernelDefect` | **MAIN** | definition / interface / instance | [line 182](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L182) |
| `ReturnInvariant.kernelDefect_eq_gram` | **SUPPORT** | proved with signature inputs | [line 187](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L187) |
| `ReturnInvariant.returns_iff_defect_zero` | **MAIN** | proved with signature inputs | [line 197](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L197) |
| `ReturnInvariant.not_returns_of_defect_ne_zero` | **MAIN** | proved with signature inputs | [line 203](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L203) |
| `ReturnInvariant.nonzero_gram_has_defect` | **MAIN** | proved with signature inputs | [line 210](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L210) |
| `ReturnInvariant.twoTerm_returns_iff_quadratic` | **MAIN** | proved with signature inputs | [line 218](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L218) |
| `ReturnInvariant.exists_defect_iff_quadratic_failure` | **SUPPORT** | proved with signature inputs | [line 236](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L236) |
| `ReturnInvariant.exists_defect_of_one_quadratic_failure` | **SUPPORT** | proved with signature inputs | [line 254](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L254) |
| `ReturnInvariant.kernelDefect_twoTerm` | **SUPPORT** | proved with signature inputs | [line 264](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L264) |
| `ReturnInvariant.kernelDefect_of_quadratic` | **MAIN** | proved with signature inputs | [line 274](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L274) |
| `ReturnInvariant.ellipse_iff_return` | **MAIN** | proved with signature inputs | [line 290](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L290) |
| `ReturnInvariant.phase_return_iff` | **SUPPORT** | proved with signature inputs | [line 307](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L307) |
| `ReturnInvariant.eigenmode_invariant` | **SUPPORT** | proved with signature inputs | [line 322](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L322) |
| `ReturnInvariant.returns_mul` | **SUPPORT** | proved with signature inputs | [line 348](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L348) |
| `ReturnInvariant.ellipse_multiplicative` | **SUPPORT** | proved with signature inputs | [line 360](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L360) |
| `ReturnInvariant.frequency_square_eq` | **SUPPORT** | proved with signature inputs | [line 366](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L366) |
| `ReturnInvariant.returnMatrix` | **SUPPORT** | definition / interface / instance | [line 373](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L373) |
| `ReturnInvariant.det_returnMatrix` | **SUPPORT** | proved with signature inputs | [line 377](../Drk/Papers/DistinguishedReproducingKernel/ReturnInvariant.lean#L377) |
| `SectionRecursion.recursive_domain_iff_fixed` | **DIAGNOSTIC** | proved with signature inputs | [line 33](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L33) |
| `SectionRecursion.orbit_eq_of_idempotent` | **DIAGNOSTIC** | proved with signature inputs | [line 52](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L52) |
| `SectionRecursion.response_fixes_admitted_variation` | **DIAGNOSTIC** | proved with signature inputs | [line 67](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L67) |
| `SectionRecursion.transport_fixes_admitted_variation` | **DIAGNOSTIC** | proved with signature inputs | [line 84](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L84) |
| `SectionRecursion.recursive_test_eq_initial` | **DIAGNOSTIC** | proved with signature inputs | [line 99](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L99) |
| `SectionRecursion.future_detection_iff_initial` | **DIAGNOSTIC** | proved with signature inputs | [line 111](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L111) |
| `SectionRecursion.section_producedState` | **DIAGNOSTIC** | proved with signature inputs | [line 128](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L128) |
| `SectionRecursion.section_hasFDerivAt` | **DIAGNOSTIC** | proved with signature inputs | [line 132](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L132) |
| `SectionRecursion.section_response` | **DIAGNOSTIC** | proved with signature inputs | [line 138](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L138) |
| `SectionRecursion.section_idempotent` | **DIAGNOSTIC** | proved with signature inputs | [line 142](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L142) |
| `SectionRecursion.section_transport_succ` | **DIAGNOSTIC** | proved with signature inputs | [line 148](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L148) |
| `SectionRecursion.section_constraintSpace` | **DIAGNOSTIC** | proved with signature inputs | [line 161](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L161) |
| `SectionRecursion.section_return_derivative` | **DIAGNOSTIC** | proved with signature inputs | [line 189](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L189) |
| `SectionRecursion.section_return_constraintSpace` | **DIAGNOSTIC** | proved with signature inputs | [line 199](../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean#L199) |
| `WholeStateResponse.response` | **SUPPORT** | definition / interface / instance | [line 36](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L36) |
| `WholeStateResponse.responseSpace` | **SUPPORT** | definition / interface / instance | [line 41](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L41) |
| `WholeStateResponse.response_eq_of_local_action` | **BRIDGE** | proved with signature inputs | [line 46](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L46) |
| `WholeStateResponse.hasResponse_of_local_action` | **BRIDGE** | proved with signature inputs | [line 55](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L55) |
| `WholeStateResponse.response_unique` | **SUPPORT** | proved with signature inputs | [line 64](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L64) |
| `WholeStateResponse.response_eq_of_stable_presentations` | **BRIDGE** | proved with signature inputs | [line 69](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L69) |
| `WholeStateResponse.realizedPair` | **SUPPORT** | definition / interface / instance | [line 84](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L84) |
| `WholeStateResponse.pair_response` | **SUPPORT** | proved with signature inputs | [line 90](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L90) |
| `WholeStateResponse.pair_response_of_branch` | **SUPPORT** | proved with signature inputs | [line 102](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L102) |
| `WholeStateResponse.derivative_norm_of_local_distance` | **SUPPORT** | proved with signature inputs | [line 119](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L119) |
| `WholeStateResponse.response_norm_preserved` | **SUPPORT** | proved with signature inputs | [line 146](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L146) |
| `WholeStateResponse.response_injective` | **SUPPORT** | proved with signature inputs | [line 155](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L155) |
| `WholeStateResponse.response_space_finrank` | **SUPPORT** | proved with signature inputs | [line 168](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L168) |
| `WholeStateResponse.derivative_mem_of_local_increments` | **ALTERNATIVE** | proved with signature inputs | [line 188](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L188) |
| `WholeStateResponse.response_space_le_of_local_increments` | **ALTERNATIVE** | proved with signature inputs | [line 201](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L201) |
| `WholeStateResponse.exhaustion_of_actual_action` | **ALTERNATIVE** | proved with signature inputs | [line 216](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L216) |
| `WholeStateResponse.gramReturn` | **SUPPORT** | definition / interface / instance | [line 248](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L248) |
| `WholeStateResponse.gram_return_of_transition` | **BRIDGE** | proved with signature inputs | [line 254](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L254) |
| `WholeStateResponse.response_of_gram_action` | **SUPPORT** | proved with signature inputs | [line 270](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L270) |
| `WholeStateResponse.response_metric_of_gram_action` | **BRIDGE** | proved with signature inputs | [line 286](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L286) |
| `WholeStateResponse.phase_survives_gram_action` | **DIAGNOSTIC** | proved with signature inputs | [line 300](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L300) |
| `WholeStateResponse.admitted_fixed_of_idempotent` | **DIAGNOSTIC** | proved with signature inputs | [line 318](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L318) |
| `WholeStateResponse.response_identity_of_open_admission` | **DIAGNOSTIC** | proved with signature inputs | [line 330](../Drk/Papers/DistinguishedReproducingKernel/WholeStateResponse.lean#L330) |
| `BallNormalization.normalized_radial_mass` | **DIAGNOSTIC** | proved with signature inputs | [line 22](../Drk/Papers/NoFreeParameters/BallNormalization.lean#L22) |
| `BallNormalization.cutoffPrimitive` | **DIAGNOSTIC** | definition / interface / instance | [line 29](../Drk/Papers/NoFreeParameters/BallNormalization.lean#L29) |
| `BallNormalization.cutoffPrimitive_hasDerivAt` | **DIAGNOSTIC** | proved with signature inputs | [line 34](../Drk/Papers/NoFreeParameters/BallNormalization.lean#L34) |
| `BallNormalization.cutoffPrimitive_at_zero` | **DIAGNOSTIC** | proved with signature inputs | [line 48](../Drk/Papers/NoFreeParameters/BallNormalization.lean#L48) |
| `BallNormalization.cutoffPrimitive_at_ratio` | **DIAGNOSTIC** | proved with signature inputs | [line 53](../Drk/Papers/NoFreeParameters/BallNormalization.lean#L53) |
| `BallNormalization.raw_radial_cutoff` | **DIAGNOSTIC** | proved with signature inputs | [line 63](../Drk/Papers/NoFreeParameters/BallNormalization.lean#L63) |
| `BallNormalization.raw_radial_cutoff_tendsto_atTop` | **DIAGNOSTIC** | proved with signature inputs | [line 84](../Drk/Papers/NoFreeParameters/BallNormalization.lean#L84) |
| `BoundaryTest.omega` | **SUPPORT** | definition / interface / instance | [line 28](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L28) |
| `BoundaryTest.bracket` | **SUPPORT** | definition / interface / instance | [line 31](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L31) |
| `BoundaryTest.IsCentral` | **SUPPORT** | definition / interface / instance | [line 34](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L34) |
| `BoundaryTest.rotate` | **SUPPORT** | definition / interface / instance | [line 37](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L37) |
| `BoundaryTest.omega_unitary_invariant` | **SUPPORT** | proved with signature inputs | [line 40](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L40) |
| `BoundaryTest.bracket_unitary_equivariant` | **SUPPORT** | proved with signature inputs | [line 45](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L45) |
| `BoundaryTest.vertical_axis_fixed` | **SUPPORT** | proved with signature inputs | [line 50](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L50) |
| `BoundaryTest.center_preserved_by_bracket_equiv` | **SUPPORT** | proved with signature inputs | [line 57](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L57) |
| `BoundaryTest.omega_mul_I_self` | **SUPPORT** | proved with signature inputs | [line 66](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L66) |
| `BoundaryTest.central_iff_horizontal_zero` | **DIAGNOSTIC** | proved with signature inputs | [line 74](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L74) |
| `BoundaryTest.vertical_axis_nonzero` | **SUPPORT** | proved with signature inputs | [line 87](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L87) |
| `BoundaryTest.phase_square` | **SUPPORT** | proved with signature inputs | [line 93](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L93) |
| `BoundaryTest.invariant_real_linear_readout_zero` | **DIAGNOSTIC** | proved with signature inputs | [line 100](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L100) |
| `BoundaryTest.Horizontal` | **SUPPORT** | definition / interface / instance | [line 110](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L110) |
| `BoundaryTest.horizontal_complex_dimension` | **DIAGNOSTIC** | proved with signature inputs | [line 113](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L113) |
| `BoundaryTest.ch3_center_test` | **DIAGNOSTIC** | proved with signature inputs | [line 119](../Drk/Papers/NoFreeParameters/BoundaryTest.lean#L119) |
| `C7Euler.generatedComplexEquiv` | **MAIN** | definition / interface / instance | [line 28](../Drk/Papers/NoFreeParameters/C7Euler.lean#L28) |
| `C7Euler.complexAction` | **MAIN** | definition / interface / instance | [line 44](../Drk/Papers/NoFreeParameters/C7Euler.lean#L44) |
| `C7Euler.complexAction_extends_real` | **SUPPORT** | proved with signature inputs | [line 50](../Drk/Papers/NoFreeParameters/C7Euler.lean#L50) |
| `C7Euler.generatedResponse` | **MAIN** | definition / interface / instance | [line 62](../Drk/Papers/NoFreeParameters/C7Euler.lean#L62) |
| `C7Euler.mem_generated_absorber_iff` | **SUPPORT** | proved with signature inputs | [line 73](../Drk/Papers/NoFreeParameters/C7Euler.lean#L73) |
| `C7Euler.c7_iff_generated_exhaustion` | **MAIN** | proved with signature inputs | [line 94](../Drk/Papers/NoFreeParameters/C7Euler.lean#L94) |
| `C7Euler.complex_dimension_of_c7` | **MAIN** | proved with signature inputs | [line 114](../Drk/Papers/NoFreeParameters/C7Euler.lean#L114) |
| `C7Euler.dimension_two_of_c7` | **MAIN** | proved with signature inputs | [line 129](../Drk/Papers/NoFreeParameters/C7Euler.lean#L129) |
| `C7Euler.c7_euler_selection` | **MAIN** | proved with signature inputs | [line 142](../Drk/Papers/NoFreeParameters/C7Euler.lean#L142) |
| `C7Euler.returnFrequency` | **SUPPORT** | definition / interface / instance | [line 167](../Drk/Papers/NoFreeParameters/C7Euler.lean#L167) |
| `C7Euler.returnFrequency_pos` | **SUPPORT** | proved with signature inputs | [line 171](../Drk/Papers/NoFreeParameters/C7Euler.lean#L171) |
| `C7Euler.returnFrequency_square` | **SUPPORT** | proved with signature inputs | [line 178](../Drk/Papers/NoFreeParameters/C7Euler.lean#L178) |
| `C7Euler.returnComplexAction` | **SUPPORT** | definition / interface / instance | [line 187](../Drk/Papers/NoFreeParameters/C7Euler.lean#L187) |
| `C7Euler.boundaryOfReturn` | **BRIDGE** | definition / interface / instance | [line 201](../Drk/Papers/NoFreeParameters/C7Euler.lean#L201) |
| `C7Euler.boundaryResponseOfReturn` | **BRIDGE** | definition / interface / instance | [line 221](../Drk/Papers/NoFreeParameters/C7Euler.lean#L221) |
| `C7Euler.boundary_selection_of_return_c7` | **MAIN** | proved with signature inputs | [line 234](../Drk/Papers/NoFreeParameters/C7Euler.lean#L234) |
| `C7Euler.boundary_c7_of_return_containment` | **BRIDGE** | proved with signature inputs | [line 262](../Drk/Papers/NoFreeParameters/C7Euler.lean#L262) |
| `C7Euler.boundary_dimension_two_of_return_containment` | **MAIN** | proved with signature inputs | [line 285](../Drk/Papers/NoFreeParameters/C7Euler.lean#L285) |
| `C7Euler.recursive_boundary_dimension_two` | **BRIDGE** | proved with signature inputs | [line 300](../Drk/Papers/NoFreeParameters/C7Euler.lean#L300) |
| `CH2LieCommutators.Mat` | **SUPPORT** | definition / interface / instance | [line 28](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L28) |
| `CH2LieCommutators.Tangent` | **SUPPORT** | definition / interface / instance | [line 30](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L30) |
| `CH2LieCommutators.eta` | **SUPPORT** | definition / interface / instance | [line 34](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L34) |
| `CH2LieCommutators.IsSu21` | **SUPPORT** | definition / interface / instance | [line 38](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L38) |
| `CH2LieCommutators.X` | **SUPPORT** | definition / interface / instance | [line 42](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L42) |
| `CH2LieCommutators.H` | **SUPPORT** | definition / interface / instance | [line 47](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L47) |
| `CH2LieCommutators.X1` | **SUPPORT** | definition / interface / instance | [line 51](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L51) |
| `CH2LieCommutators.Y1` | **SUPPORT** | definition / interface / instance | [line 53](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L53) |
| `CH2LieCommutators.X2` | **SUPPORT** | definition / interface / instance | [line 55](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L55) |
| `CH2LieCommutators.Y2` | **SUPPORT** | definition / interface / instance | [line 57](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L57) |
| `CH2LieCommutators.H1` | **SUPPORT** | definition / interface / instance | [line 59](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L59) |
| `CH2LieCommutators.H2` | **SUPPORT** | definition / interface / instance | [line 61](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L61) |
| `CH2LieCommutators.A12` | **SUPPORT** | definition / interface / instance | [line 63](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L63) |
| `CH2LieCommutators.B12` | **SUPPORT** | definition / interface / instance | [line 65](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L65) |
| `CH2LieCommutators.tangent_commutator` | **DIAGNOSTIC** | proved with signature inputs | [line 74](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L74) |
| `CH2LieCommutators.stabilizer_tangent_commutator` | **DIAGNOSTIC** | proved with signature inputs | [line 80](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L80) |
| `CH2LieCommutators.stabilizer_commutator` | **DIAGNOSTIC** | proved with signature inputs | [line 95](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L95) |
| `CH2LieCommutators.bracket_X1_Y1` | **SUPPORT** | proved with signature inputs | [line 100](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L100) |
| `CH2LieCommutators.bracket_X2_Y2` | **SUPPORT** | proved with signature inputs | [line 102](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L102) |
| `CH2LieCommutators.bracket_X1_X2` | **SUPPORT** | proved with signature inputs | [line 104](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L104) |
| `CH2LieCommutators.bracket_Y1_Y2` | **SUPPORT** | proved with signature inputs | [line 106](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L106) |
| `CH2LieCommutators.bracket_X1_Y2` | **SUPPORT** | proved with signature inputs | [line 108](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L108) |
| `CH2LieCommutators.bracket_Y1_X2` | **SUPPORT** | proved with signature inputs | [line 110](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L110) |
| `CH2LieCommutators.combination` | **SUPPORT** | definition / interface / instance | [line 114](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L114) |
| `CH2LieCommutators.coordinates` | **SUPPORT** | definition / interface / instance | [line 120](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L120) |
| `CH2LieCommutators.coordinates_combination` | **SUPPORT** | proved with signature inputs | [line 125](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L125) |
| `CH2LieCommutators.combination_isSu21` | **SUPPORT** | proved with signature inputs | [line 133](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L133) |
| `CH2LieCommutators.combination_coordinates` | **SUPPORT** | proved with signature inputs | [line 145](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L145) |
| `CH2LieCommutators.su21` | **SUPPORT** | definition / interface / instance | [line 168](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L168) |
| `CH2LieCommutators.tangentGenerators` | **SUPPORT** | definition / interface / instance | [line 200](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L200) |
| `CH2LieCommutators.tangentLieSpan` | **SUPPORT** | definition / interface / instance | [line 203](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L203) |
| `CH2LieCommutators.tangent_generators_mem` | **SUPPORT** | proved with signature inputs | [line 207](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L207) |
| `CH2LieCommutators.stabilizer_generators_mem` | **SUPPORT** | proved with signature inputs | [line 214](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L214) |
| `CH2LieCommutators.isSu21_mem_tangentLieSpan` | **SUPPORT** | proved with signature inputs | [line 227](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L227) |
| `CH2LieCommutators.tangent_isSu21` | **SUPPORT** | proved with signature inputs | [line 246](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L246) |
| `CH2LieCommutators.tangentLieSpan_eq_su21` | **DIAGNOSTIC** | proved with signature inputs | [line 255](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L255) |
| `CH2LieCommutators.coordinateEquiv` | **SUPPORT** | definition / interface / instance | [line 267](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L267) |
| `CH2LieCommutators.su21_real_dimension` | **DIAGNOSTIC** | proved with signature inputs | [line 280](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L280) |
| `CH2LieCommutators.Z` | **SUPPORT** | definition / interface / instance | [line 286](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L286) |
| `CH2LieCommutators.Z_from_tangent_commutators` | **SUPPORT** | proved with signature inputs | [line 289](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L289) |
| `CH2LieCommutators.Z_central_in_stabilizer` | **SUPPORT** | proved with signature inputs | [line 295](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L295) |
| `CH2LieCommutators.Z_tangent_action` | **DIAGNOSTIC** | proved with signature inputs | [line 301](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L301) |
| `CH2LieCommutators.Q` | **SUPPORT** | definition / interface / instance | [line 316](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L316) |
| `CH2LieCommutators.Q_is_ad_Z` | **SUPPORT** | proved with signature inputs | [line 320](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L320) |
| `CH2LieCommutators.ad_Z_eq_geometricGenerator` | **BRIDGE** | proved with signature inputs | [line 326](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L326) |
| `CH2LieCommutators.Q_square` | **DIAGNOSTIC** | proved with signature inputs | [line 333](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L333) |
| `CH2LieCommutators.Q_euler` | **DIAGNOSTIC** | proved with signature inputs | [line 339](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L339) |
| `CH2LieCommutators.Q_flow_eq_geometricFlow` | **BRIDGE** | proved with signature inputs | [line 348](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L348) |
| `CH2LieCommutators.Q_half_return` | **DIAGNOSTIC** | proved with signature inputs | [line 358](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L358) |
| `CH2LieCommutators.Q_full_return` | **DIAGNOSTIC** | proved with signature inputs | [line 363](../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean#L363) |
| `ConjunctiveReturn.C7FromFullConjunction` | **OPTIONAL TARGET** | definition / interface / instance | [line 34](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L34) |
| `ConjunctiveReturn.normalized` | **SUPPORT** | definition / interface / instance | [line 50](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L50) |
| `ConjunctiveReturn.normalized_mul` | **SUPPORT** | proved with signature inputs | [line 53](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L53) |
| `ConjunctiveReturn.scalarMap` | **SUPPORT** | definition / interface / instance | [line 62](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L62) |
| `ConjunctiveReturn.scalarMap_generator` | **SUPPORT** | proved with signature inputs | [line 67](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L67) |
| `ConjunctiveReturn.scalarMap_range` | **SUPPORT** | proved with signature inputs | [line 76](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L76) |
| `ConjunctiveReturn.generated_algebra_dimension` | **MAIN** | proved with signature inputs | [line 93](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L93) |
| `ConjunctiveReturn.exponential_formula` | **MAIN** | proved with signature inputs | [line 103](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L103) |
| `ConjunctiveReturn.euler_half_return` | **MAIN** | proved with signature inputs | [line 124](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L124) |
| `ConjunctiveReturn.positive_full_return` | **MAIN** | proved with signature inputs | [line 131](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L131) |
| `ConjunctiveReturn.ScalarConclusions` | **MAIN** | definition / interface / instance | [line 154](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L154) |
| `ConjunctiveReturn.no_kernel_defect_of_scalar_conclusions` | **MAIN** | proved with signature inputs | [line 167](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L167) |
| `ConjunctiveReturn.scalar_consequences_of_joint_return` | **MAIN** | proved with signature inputs | [line 178](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L178) |
| `ConjunctiveReturn.joint_recursive_consequences` | **MAIN** | proved with signature inputs | [line 214](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L214) |
| `ConjunctiveReturn.kernel_defect_zero_at_recursive_return` | **BRIDGE** | proved with signature inputs | [line 300](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L300) |
| `ConjunctiveReturn.c7_at_every_recursive_return` | **ALTERNATIVE** | proved with signature inputs | [line 322](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L322) |
| `ConjunctiveReturn.recursive_scalar_conclusions_with_c7` | **BRIDGE** | proved with signature inputs | [line 349](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L349) |
| `ConjunctiveReturn.recursive_evaluated_response_with_c7` | **BRIDGE** | proved with signature inputs | [line 380](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L380) |
| `ConjunctiveReturn.recursive_evaluated_c7_and_renewed_response` | **BRIDGE** | proved with signature inputs | [line 408](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L408) |
| `ConjunctiveReturn.recursive_primitive_absorber_identification` | **ALTERNATIVE** | proved with signature inputs | [line 444](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L444) |
| `ConjunctiveReturn.recursive_c7_and_renewed_response` | **BRIDGE** | proved with signature inputs | [line 472](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L472) |
| `ConjunctiveReturn.normalization_at_every_return` | **BRIDGE** | proved with signature inputs | [line 507](../Drk/Papers/NoFreeParameters/ConjunctiveReturn.lean#L507) |
| `Exhaustion.SingleChannel` | **DIAGNOSTIC** | definition / interface / instance | [line 31](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L31) |
| `Exhaustion.independent_pair_of_absorber_mismatch` | **DIAGNOSTIC** | proved with signature inputs | [line 38](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L38) |
| `Exhaustion.absorber_eq_of_single_channel` | **ALTERNATIVE** | proved with signature inputs | [line 55](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L55) |
| `Exhaustion.singleChannel_iff_eq` | **DIAGNOSTIC** | proved with signature inputs | [line 67](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L67) |
| `Exhaustion.ResponseData` | **MAIN** | definition / interface / instance | [line 82](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L82) |
| `Exhaustion.C7` | **MAIN** | definition / interface / instance | [line 91](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L91) |
| `Exhaustion.c7_of_return_identity` | **MAIN** | proved with signature inputs | [line 97](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L97) |
| `Exhaustion.evaluated` | **BRIDGE** | definition / interface / instance | [line 114](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L114) |
| `Exhaustion.evaluated_mem` | **SUPPORT** | proved with signature inputs | [line 124](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L124) |
| `Exhaustion.scalar_containment_iff_c7` | **DIAGNOSTIC** | proved with signature inputs | [line 134](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L134) |
| `Exhaustion.response_dimension_one` | **MAIN** | proved with signature inputs | [line 150](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L150) |
| `Exhaustion.dimension_two` | **MAIN** | proved with signature inputs | [line 159](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L159) |
| `Exhaustion.dimension_one_excluded` | **SUPPORT** | proved with signature inputs | [line 166](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L166) |
| `Exhaustion.higher_dimensions_excluded` | **SUPPORT** | proved with signature inputs | [line 174](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L174) |
| `Exhaustion.complexLineModel` | **DIAGNOSTIC** | definition / interface / instance | [line 185](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L185) |
| `Exhaustion.complexLineModel_satisfies` | **DIAGNOSTIC** | proved with signature inputs | [line 191](../Drk/Papers/NoFreeParameters/Exhaustion.lean#L191) |
| `GeometricReturn.unique_endpoint_of_cauchy` | **SUPPORT** | proved with signature inputs | [line 35](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L35) |
| `GeometricReturn.cauchy_of_remaining_length` | **SUPPORT** | proved with signature inputs | [line 44](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L44) |
| `GeometricReturn.unique_endpoint_of_remaining_length` | **SUPPORT** | proved with signature inputs | [line 58](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L58) |
| `GeometricReturn.isometry_of_kernel_return` | **SUPPORT** | proved with signature inputs | [line 73](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L73) |
| `GeometricReturn.closed_range_of_kernel_return` | **SUPPORT** | proved with signature inputs | [line 80](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L80) |
| `GeometricReturn.endpoint_of_kernel_return` | **SUPPORT** | proved with signature inputs | [line 86](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L86) |
| `GeometricReturn.reverse_products` | **SUPPORT** | proved with signature inputs | [line 97](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L97) |
| `GeometricReturn.adjoint_twoTerm` | **SUPPORT** | proved with signature inputs | [line 106](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L106) |
| `GeometricReturn.two_sided_inverse_of_return` | **SUPPORT** | proved with signature inputs | [line 115](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L115) |
| `GeometricReturn.surjective_of_return` | **SUPPORT** | proved with signature inputs | [line 124](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L124) |
| `GeometricReturn.returnIsometryEquiv` | **BRIDGE** | definition / interface / instance | [line 135](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L135) |
| `GeometricReturn.returns_of_scalar_conclusions` | **SUPPORT** | proved with signature inputs | [line 151](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L151) |
| `GeometricReturn.isometryEquiv_of_scalar_conclusions` | **BRIDGE** | definition / interface / instance | [line 158](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L158) |
| `GeometricReturn.surjective_of_scalar_conclusions` | **SUPPORT** | proved with signature inputs | [line 165](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L165) |
| `GeometricReturn.endpoint_of_scalar_conclusions` | **SUPPORT** | proved with signature inputs | [line 172](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L172) |
| `GeometricReturn.eigenrate_square_of_quadratic` | **SUPPORT** | proved with signature inputs | [line 184](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L184) |
| `GeometricReturn.signed_rates_of_scalar_conclusions` | **SUPPORT** | proved with signature inputs | [line 203](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L203) |
| `GeometricReturn.recursive_surjective_of_scalar_conclusions` | **BRIDGE** | proved with signature inputs | [line 215](../Drk/Papers/NoFreeParameters/GeometricReturn.lean#L215) |
| `JointResponse.Requirements` | **OPTIONAL TARGET** | definition / interface / instance | [line 32](../Drk/Papers/NoFreeParameters/JointResponse.lean#L32) |
| `JointResponse.Prior` | **OPTIONAL TARGET** | definition / interface / instance | [line 46](../Drk/Papers/NoFreeParameters/JointResponse.lean#L46) |
| `JointResponse.Response` | **OPTIONAL TARGET** | definition / interface / instance | [line 50](../Drk/Papers/NoFreeParameters/JointResponse.lean#L50) |
| `JointResponse.NecessityTarget` | **OPTIONAL TARGET** | definition / interface / instance | [line 56](../Drk/Papers/NoFreeParameters/JointResponse.lean#L56) |
| `JointResponse.necessity_iff_each` | **SUPPORT** | proved with signature inputs | [line 62](../Drk/Papers/NoFreeParameters/JointResponse.lean#L62) |
| `JointResponse.from_datum` | **SUPPORT** | proved with signature inputs | [line 76](../Drk/Papers/NoFreeParameters/JointResponse.lean#L76) |
| `JointResponse.failure_excludes_datum` | **SUPPORT** | proved with signature inputs | [line 84](../Drk/Papers/NoFreeParameters/JointResponse.lean#L84) |
| `JointResponse.norm_preserving_response_injective` | **SUPPORT** | proved with signature inputs | [line 104](../Drk/Papers/NoFreeParameters/JointResponse.lean#L104) |
| `JointResponse.norm_preserving_response_nonzero` | **SUPPORT** | proved with signature inputs | [line 113](../Drk/Papers/NoFreeParameters/JointResponse.lean#L113) |
| `JointResponse.exhaustion_of_faithful_channel` | **ALTERNATIVE** | proved with signature inputs | [line 124](../Drk/Papers/NoFreeParameters/JointResponse.lean#L124) |
| `JointResponse.exhaustion_of_metric_preserving_channel` | **ALTERNATIVE** | proved with signature inputs | [line 138](../Drk/Papers/NoFreeParameters/JointResponse.lean#L138) |
| `JointResponse.exhaustion_of_finite_metric_channel` | **ALTERNATIVE** | proved with signature inputs | [line 149](../Drk/Papers/NoFreeParameters/JointResponse.lean#L149) |
| `JointResponse.dimension_two_of_metric_preserving_channel` | **ALTERNATIVE** | proved with signature inputs | [line 166](../Drk/Papers/NoFreeParameters/JointResponse.lean#L166) |
| `JointResponse.horizontal_phase_response_positive` | **DIAGNOSTIC** | proved with signature inputs | [line 178](../Drk/Papers/NoFreeParameters/JointResponse.lean#L178) |
| `JointResponse.phase_balance_requires_horizontal` | **DIAGNOSTIC** | proved with signature inputs | [line 187](../Drk/Papers/NoFreeParameters/JointResponse.lean#L187) |
| `JointResponse.exhaustion_of_kernel_return` | **ALTERNATIVE** | proved with signature inputs | [line 204](../Drk/Papers/NoFreeParameters/JointResponse.lean#L204) |
| `JointResponse.kernel_defect_of_not_c7` | **ALTERNATIVE** | proved with signature inputs | [line 217](../Drk/Papers/NoFreeParameters/JointResponse.lean#L217) |
| `JointResponse.twoTerm_return_identity` | **MAIN** | proved with signature inputs | [line 230](../Drk/Papers/NoFreeParameters/JointResponse.lean#L230) |
| `JointResponse.exhaustion_of_twoTerm_kernel_return` | **MAIN** | proved with signature inputs | [line 252](../Drk/Papers/NoFreeParameters/JointResponse.lean#L252) |
| `JointResponse.kernel_defect_of_not_c7_twoTerm` | **MAIN** | proved with signature inputs | [line 263](../Drk/Papers/NoFreeParameters/JointResponse.lean#L263) |
| `JointResponse.twoTerm_preserves` | **SUPPORT** | proved with signature inputs | [line 278](../Drk/Papers/NoFreeParameters/JointResponse.lean#L278) |
| `JointResponse.evaluated_response_c7` | **BRIDGE** | proved with signature inputs | [line 292](../Drk/Papers/NoFreeParameters/JointResponse.lean#L292) |
| `JointResponse.absorber_mismatch_has_independent_evaluations` | **DIAGNOSTIC** | proved with signature inputs | [line 310](../Drk/Papers/NoFreeParameters/JointResponse.lean#L310) |
| `JointResponse.identify_evaluated_absorber` | **ALTERNATIVE** | proved with signature inputs | [line 342](../Drk/Papers/NoFreeParameters/JointResponse.lean#L342) |
| `JointResponse.single_channel_evaluation_iff_c7` | **DIAGNOSTIC** | proved with signature inputs | [line 366](../Drk/Papers/NoFreeParameters/JointResponse.lean#L366) |
| `JointResponse.higher_complex_dimension_kernel_defect` | **ALTERNATIVE** | proved with signature inputs | [line 385](../Drk/Papers/NoFreeParameters/JointResponse.lean#L385) |
| `KernelBoundaryResponse.kernel` | **SUPPORT** | definition / interface / instance | [line 42](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L42) |
| `KernelBoundaryResponse.kernelJet` | **SUPPORT** | definition / interface / instance | [line 46](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L46) |
| `KernelBoundaryResponse.kernel_hasDerivAt` | **SUPPORT** | proved with signature inputs | [line 51](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L51) |
| `KernelBoundaryResponse.logResponse` | **SUPPORT** | definition / interface / instance | [line 73](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L73) |
| `KernelBoundaryResponse.diagonal_jet_ratio` | **SUPPORT** | proved with signature inputs | [line 77](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L77) |
| `KernelBoundaryResponse.horizontal` | **SUPPORT** | definition / interface / instance | [line 87](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L87) |
| `KernelBoundaryResponse.mem_horizontal` | **SUPPORT** | proved with signature inputs | [line 90](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L90) |
| `KernelBoundaryResponse.horizontal_iff_responses_zero` | **SUPPORT** | proved with signature inputs | [line 93](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L93) |
| `KernelBoundaryResponse.kernel_common_phase` | **SUPPORT** | proved with signature inputs | [line 105](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L105) |
| `KernelBoundaryResponse.kernel_isometry` | **BRIDGE** | proved with signature inputs | [line 111](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L111) |
| `KernelBoundaryResponse.horizontal_isometry` | **BRIDGE** | proved with signature inputs | [line 116](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L116) |
| `KernelBoundaryResponse.horizontal_smul` | **SUPPORT** | proved with signature inputs | [line 121](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L121) |
| `KernelBoundaryResponse.geometricGenerator` | **SUPPORT** | definition / interface / instance | [line 127](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L127) |
| `KernelBoundaryResponse.geometricFlow` | **SUPPORT** | definition / interface / instance | [line 130](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L130) |
| `KernelBoundaryResponse.geometricFlow_hasDerivAt_zero` | **SUPPORT** | proved with signature inputs | [line 134](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L134) |
| `KernelBoundaryResponse.kernel_geometricFlow` | **BRIDGE** | proved with signature inputs | [line 142](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L142) |
| `KernelBoundaryResponse.scalar_in_real_return_basis` | **SUPPORT** | proved with signature inputs | [line 150](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L150) |
| `KernelBoundaryResponse.coefficient` | **SUPPORT** | definition / interface / instance | [line 166](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L166) |
| `KernelBoundaryResponse.remainder` | **SUPPORT** | definition / interface / instance | [line 169](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L169) |
| `KernelBoundaryResponse.response_decomposition` | **SUPPORT** | proved with signature inputs | [line 172](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L172) |
| `KernelBoundaryResponse.remainder_orthogonal` | **SUPPORT** | proved with signature inputs | [line 177](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L177) |
| `KernelBoundaryResponse.remainder_eq_zero_iff` | **SUPPORT** | proved with signature inputs | [line 184](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L184) |
| `KernelBoundaryResponse.remainder_smul` | **SUPPORT** | proved with signature inputs | [line 196](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L196) |
| `KernelBoundaryResponse.phase_remainder_zero_iff` | **SUPPORT** | proved with signature inputs | [line 203](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L203) |
| `KernelBoundaryResponse.phase_factorization_iff` | **SUPPORT** | proved with signature inputs | [line 209](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L209) |
| `KernelBoundaryResponse.Chart` | **SUPPORT** | definition / interface / instance | [line 219](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L219) |
| `KernelBoundaryResponse.center` | **SUPPORT** | definition / interface / instance | [line 224](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L224) |
| `KernelBoundaryResponse.center_horizontal_iff` | **SUPPORT** | proved with signature inputs | [line 227](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L227) |
| `KernelBoundaryResponse.point` | **SUPPORT** | definition / interface / instance | [line 236](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L236) |
| `KernelBoundaryResponse.point_denominator` | **SUPPORT** | proved with signature inputs | [line 239](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L239) |
| `KernelBoundaryResponse.point_horizontal_iff` | **SUPPORT** | proved with signature inputs | [line 244](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L244) |
| `KernelBoundaryResponse.one_horizontal_zero` | **DIAGNOSTIC** | proved with signature inputs | [line 251](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L251) |
| `KernelBoundaryResponse.seed` | **SUPPORT** | definition / interface / instance | [line 258](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L258) |
| `KernelBoundaryResponse.seed_ne_zero` | **SUPPORT** | proved with signature inputs | [line 261](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L261) |
| `KernelBoundaryResponse.seed_horizontal` | **SUPPORT** | proved with signature inputs | [line 264](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L264) |
| `KernelBoundaryResponse.centered_two_factorization` | **DIAGNOSTIC** | proved with signature inputs | [line 269](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L269) |
| `KernelBoundaryResponse.centered_two_return_real_factorization` | **DIAGNOSTIC** | proved with signature inputs | [line 277](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L277) |
| `KernelBoundaryResponse.centeredTwoResponse` | **SUPPORT** | definition / interface / instance | [line 288](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L288) |
| `KernelBoundaryResponse.centered_two_return_containment` | **SUPPORT** | proved with signature inputs | [line 298](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L298) |
| `KernelBoundaryResponse.centered_two_response_c7` | **DIAGNOSTIC** | proved with signature inputs | [line 306](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L306) |
| `KernelBoundaryResponse.two_horizontal_factorization` | **DIAGNOSTIC** | proved with signature inputs | [line 317](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L317) |
| `KernelBoundaryResponse.two_remainder_zero` | **DIAGNOSTIC** | proved with signature inputs | [line 324](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L324) |
| `KernelBoundaryResponse.two_return_factorization` | **DIAGNOSTIC** | proved with signature inputs | [line 331](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L331) |
| `KernelBoundaryResponse.two_return_real_factorization` | **DIAGNOSTIC** | proved with signature inputs | [line 337](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L337) |
| `KernelBoundaryResponse.two_return_exists_real_coefficients` | **DIAGNOSTIC** | proved with signature inputs | [line 345](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L345) |
| `KernelBoundaryResponse.twoResponse` | **SUPPORT** | definition / interface / instance | [line 353](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L353) |
| `KernelBoundaryResponse.two_return_containment` | **SUPPORT** | proved with signature inputs | [line 364](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L364) |
| `KernelBoundaryResponse.two_response_c7` | **DIAGNOSTIC** | proved with signature inputs | [line 373](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L373) |
| `KernelBoundaryResponse.third` | **SUPPORT** | definition / interface / instance | [line 382](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L382) |
| `KernelBoundaryResponse.third_horizontal` | **DIAGNOSTIC** | proved with signature inputs | [line 385](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L385) |
| `KernelBoundaryResponse.third_remainder` | **DIAGNOSTIC** | proved with signature inputs | [line 390](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L390) |
| `KernelBoundaryResponse.third_remainder_survives` | **DIAGNOSTIC** | proved with signature inputs | [line 397](../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean#L397) |
| `KernelGeometryBridge.gram_of_scalar_conclusions` | **SUPPORT** | proved with signature inputs | [line 32](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L32) |
| `KernelGeometryBridge.linearReturn` | **BRIDGE** | definition / interface / instance | [line 42](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L42) |
| `KernelGeometryBridge.linearReturn_apply` | **SUPPORT** | proved with signature inputs | [line 65](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L65) |
| `KernelGeometryBridge.linearReturn_symm_apply` | **SUPPORT** | proved with signature inputs | [line 70](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L70) |
| `KernelGeometryBridge.actual_hasFDerivAt_of_twoTerm_action` | **SUPPORT** | proved with signature inputs | [line 93](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L93) |
| `KernelGeometryBridge.admitted_variation_iterate_of_twoTerm_action` | **SUPPORT** | proved with signature inputs | [line 109](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L109) |
| `KernelGeometryBridge.actual_local_geometry_of_scalar_action` | **BRIDGE** | proved with signature inputs | [line 125](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L125) |
| `KernelGeometryBridge.admitted_isometry_of_scalar_action` | **BRIDGE** | proved with signature inputs | [line 147](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L147) |
| `KernelGeometryBridge.admitted_covering_of_scalar_action` | **BRIDGE** | proved with signature inputs | [line 165](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L165) |
| `KernelGeometryBridge.admitted_recursive_covering_of_scalar_action` | **BRIDGE** | proved with signature inputs | [line 181](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L181) |
| `KernelGeometryBridge.admitted_covering_of_stable_presentations` | **BRIDGE** | proved with signature inputs | [line 194](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L194) |
| `KernelGeometryBridge.carried_isometry_of_kernel_symmetry` | **BRIDGE** | proved with signature inputs | [line 218](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L218) |
| `KernelGeometryBridge.UnitBall` | **SUPPORT** | definition / interface / instance | [line 234](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L234) |
| `KernelGeometryBridge.ballReturn` | **BRIDGE** | definition / interface / instance | [line 239](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L239) |
| `KernelGeometryBridge.ballReturn_val` | **SUPPORT** | proved with signature inputs | [line 251](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L251) |
| `KernelGeometryBridge.ballReturn_localHomeomorph` | **BRIDGE** | proved with signature inputs | [line 257](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L257) |
| `KernelGeometryBridge.ballReturn_covering` | **BRIDGE** | proved with signature inputs | [line 261](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L261) |
| `KernelGeometryBridge.ballReturn_kernel` | **BRIDGE** | proved with signature inputs | [line 266](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L266) |
| `KernelGeometryBridge.ballReturn_kernelJet` | **BRIDGE** | proved with signature inputs | [line 272](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L272) |
| `KernelGeometryBridge.ballReturn_readout` | **BRIDGE** | proved with signature inputs | [line 281](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L281) |
| `KernelGeometryBridge.ballReturn_kernelSection` | **BRIDGE** | proved with signature inputs | [line 295](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L295) |
| `KernelGeometryBridge.ballEvolution` | **SUPPORT** | definition / interface / instance | [line 305](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L305) |
| `KernelGeometryBridge.ballEvolution_succ` | **SUPPORT** | proved with signature inputs | [line 310](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L310) |
| `KernelGeometryBridge.ballEvolution_covering` | **BRIDGE** | proved with signature inputs | [line 314](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L314) |
| `KernelGeometryBridge.ballEvolution_kernel` | **BRIDGE** | proved with signature inputs | [line 319](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L319) |
| `KernelGeometryBridge.CH2Return` | **BRIDGE** | definition / interface / instance | [line 334](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L334) |
| `KernelGeometryBridge.CH2Return_kernel` | **BRIDGE** | proved with signature inputs | [line 339](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L339) |
| `KernelGeometryBridge.CH2Return_distance` | **BRIDGE** | proved with signature inputs | [line 347](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L347) |
| `KernelGeometryBridge.carried_CH2_symmetry` | **BRIDGE** | proved with signature inputs | [line 356](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L356) |
| `KernelGeometryBridge.carried_CH2_recursive_symmetry` | **BRIDGE** | proved with signature inputs | [line 370](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L370) |
| `KernelGeometryBridge.CH2Return_covering` | **BRIDGE** | proved with signature inputs | [line 382](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L382) |
| `KernelGeometryBridge.CH2_recursive_covering` | **BRIDGE** | proved with signature inputs | [line 392](../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean#L392) |
| `KernelGeometryCover.covering_of_surjective_isometry` | **SUPPORT** | proved with signature inputs | [line 45](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L45) |
| `KernelGeometryCover.covering_iterates_of_surjective_isometry` | **SUPPORT** | proved with signature inputs | [line 58](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L58) |
| `KernelGeometryCover.covering_of_complete_isometry` | **ALTERNATIVE** | proved with signature inputs | [line 79](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L79) |
| `KernelGeometryCover.surjective_of_complete_isometry` | **ALTERNATIVE** | proved with signature inputs | [line 91](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L91) |
| `KernelGeometryCover.completeCopyHomeomorph` | **ALTERNATIVE** | definition / interface / instance | [line 103](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L103) |
| `KernelGeometryCover.completeCopyHomeomorph_apply` | **SUPPORT** | proved with signature inputs | [line 109](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L109) |
| `KernelGeometryCover.MetricFromKernel` | **BRIDGE** | definition / interface / instance | [line 123](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L123) |
| `KernelGeometryCover.isometry_of_exact_kernel` | **SUPPORT** | proved with signature inputs | [line 129](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L129) |
| `KernelGeometryCover.covering_of_exact_kernel` | **BRIDGE** | proved with signature inputs | [line 140](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L140) |
| `KernelGeometryCover.surjective_covering_of_exact_kernel` | **BRIDGE** | proved with signature inputs | [line 149](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L149) |
| `KernelGeometryCover.point_kernel_return_of_scalar_conclusions` | **BRIDGE** | proved with signature inputs | [line 172](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L172) |
| `KernelGeometryCover.point_covering_of_scalar_conclusions` | **BRIDGE** | proved with signature inputs | [line 188](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L188) |
| `KernelGeometryCover.admittedReturn` | **BRIDGE** | definition / interface / instance | [line 211](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L211) |
| `KernelGeometryCover.admittedReturn_surjective` | **BRIDGE** | proved with signature inputs | [line 219](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L219) |
| `KernelGeometryCover.admitted_covering_of_exact_kernel` | **BRIDGE** | proved with signature inputs | [line 230](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L230) |
| `KernelGeometryCover.admitted_covering_of_scalar_conclusions` | **BRIDGE** | proved with signature inputs | [line 246](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L246) |
| `KernelGeometryCover.admitted_covering_of_maintained_kernel` | **BRIDGE** | proved with signature inputs | [line 266](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L266) |
| `KernelGeometryCover.admitted_recursive_covering_of_scalar_conclusions` | **BRIDGE** | proved with signature inputs | [line 285](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L285) |
| `KernelGeometryCover.CH2Ball` | **SUPPORT** | definition / interface / instance | [line 308](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L308) |
| `KernelGeometryCover.CH2Ball_simplyConnected` | **SUPPORT** | proved with signature inputs | [line 320](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L320) |
| `KernelGeometryCover.CH2Kernel` | **SUPPORT** | definition / interface / instance | [line 324](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L324) |
| `KernelGeometryCover.CH2MetricReadout` | **SUPPORT** | definition / interface / instance | [line 334](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L334) |
| `KernelGeometryCover.CH2Distance` | **SUPPORT** | definition / interface / instance | [line 338](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L338) |
| `KernelGeometryCover.CH2_surjective_covering_with_readout` | **BRIDGE** | proved with signature inputs | [line 350](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L350) |
| `KernelGeometryCover.CH2_surjective_covering` | **BRIDGE** | proved with signature inputs | [line 367](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L367) |
| `KernelGeometryCover.CH2_global_homeomorph` | **BRIDGE** | definition / interface / instance | [line 388](../Drk/Papers/NoFreeParameters/KernelGeometryCover.lean#L388) |
| `KernelGeometryMeasure.measurePreserving_withDensity_of_invariant` | **SUPPORT** | proved with signature inputs | [line 37](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L37) |
| `KernelGeometryMeasure.measurePreserving_of_exact_kernel` | **SUPPORT** | proved with signature inputs | [line 56](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L56) |
| `KernelGeometryMeasure.weighted_measurePreserving_of_exact_kernel` | **SUPPORT** | proved with signature inputs | [line 69](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L69) |
| `KernelGeometryMeasure.admitted_iterate_val` | **SUPPORT** | proved with signature inputs | [line 90](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L90) |
| `KernelGeometryMeasure.admitted_kernel_iterate` | **SUPPORT** | proved with signature inputs | [line 104](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L104) |
| `KernelGeometryMeasure.admitted_recursive_metric_measure` | **BRIDGE** | proved with signature inputs | [line 119](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L119) |
| `KernelGeometryMeasure.maintained_kernel_return` | **BRIDGE** | proved with signature inputs | [line 147](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L147) |
| `KernelGeometryMeasure.state_eq_of_section_eq` | **SUPPORT** | proved with signature inputs | [line 162](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L162) |
| `KernelGeometryMeasure.recursive_maintained_geometry` | **BRIDGE** | proved with signature inputs | [line 178](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L178) |
| `KernelGeometryMeasure.scale_eq_one_after_measure_transport` | **BRIDGE** | proved with signature inputs | [line 213](../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean#L213) |
| `MetricReturn.inner_zero_of_preserved_norm` | **ALTERNATIVE** | proved with signature inputs | [line 29](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L29) |
| `MetricReturn.orbitMap` | **ALTERNATIVE** | definition / interface / instance | [line 51](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L51) |
| `MetricReturn.channel` | **ALTERNATIVE** | definition / interface / instance | [line 56](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L56) |
| `MetricReturn.channel_finiteDimensional` | **ALTERNATIVE** | definition / interface / instance | [line 59](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L59) |
| `MetricReturn.scalar_flow_derivative` | **ALTERNATIVE** | proved with signature inputs | [line 64](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L64) |
| `MetricReturn.generator_inner_zero` | **ALTERNATIVE** | proved with signature inputs | [line 74](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L74) |
| `MetricReturn.coefficients_of_metric_response` | **ALTERNATIVE** | proved with signature inputs | [line 84](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L84) |
| `MetricReturn.complex_classification_of_metric` | **ALTERNATIVE** | proved with signature inputs | [line 107](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L107) |
| `MetricReturn.cyclicity_of_actual_action` | **ALTERNATIVE** | proved with signature inputs | [line 124](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L124) |
| `MetricReturn.Conclusions` | **ALTERNATIVE** | definition / interface / instance | [line 162](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L162) |
| `MetricReturn.joint_consequences` | **ALTERNATIVE** | proved with signature inputs | [line 178](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L178) |
| `MetricReturn.joint_consequences_of_branch` | **ALTERNATIVE** | proved with signature inputs | [line 208](../Drk/Papers/NoFreeParameters/MetricReturn.lean#L208) |
| `QuadraticEuler.normalizedGenerator` | **SUPPORT** | definition / interface / instance | [line 27](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L27) |
| `QuadraticEuler.normalized_image` | **SUPPORT** | proved with signature inputs | [line 31](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L31) |
| `QuadraticEuler.generator_square` | **SUPPORT** | proved with signature inputs | [line 38](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L38) |
| `QuadraticEuler.normalized_square` | **SUPPORT** | proved with signature inputs | [line 45](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L45) |
| `QuadraticEuler.map_return_flow` | **SUPPORT** | proved with signature inputs | [line 53](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L53) |
| `QuadraticEuler.return_flow_formula` | **SUPPORT** | proved with signature inputs | [line 62](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L62) |
| `QuadraticEuler.half_return` | **SUPPORT** | proved with signature inputs | [line 73](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L73) |
| `QuadraticEuler.normalized_half_return` | **SUPPORT** | proved with signature inputs | [line 82](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L82) |
| `QuadraticEuler.return_iff_integer_turn` | **SUPPORT** | proved with signature inputs | [line 89](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L89) |
| `QuadraticEuler.full_return` | **SUPPORT** | proved with signature inputs | [line 103](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L103) |
| `QuadraticEuler.least_positive_return` | **SUPPORT** | proved with signature inputs | [line 110](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L110) |
| `QuadraticEuler.flow_periodic` | **SUPPORT** | proved with signature inputs | [line 122](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L122) |
| `QuadraticEuler.complexModule` | **SUPPORT** | definition / interface / instance | [line 143](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L143) |
| `QuadraticEuler.complex_action_extends_real` | **SUPPORT** | proved with signature inputs | [line 148](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L148) |
| `QuadraticEuler.cyclicEquiv` | **ALTERNATIVE** | definition / interface / instance | [line 158](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L158) |
| `QuadraticEuler.cyclic_complex_dimension` | **ALTERNATIVE** | proved with signature inputs | [line 173](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L173) |
| `QuadraticEuler.dimension_two_of_cyclic_response` | **ALTERNATIVE** | proved with signature inputs | [line 182](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L182) |
| `QuadraticEuler.joint_scalar_horizontal_restriction` | **ALTERNATIVE** | proved with signature inputs | [line 199](../Drk/Papers/NoFreeParameters/QuadraticEuler.lean#L199) |
| `QuadraticReturn.generator_independent` | **SUPPORT** | proved with signature inputs | [line 38](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L38) |
| `QuadraticReturn.generator_spans` | **SUPPORT** | proved with signature inputs | [line 54](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L54) |
| `QuadraticReturn.exists_quadratic_relation` | **SUPPORT** | proved with signature inputs | [line 63](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L63) |
| `QuadraticReturn.presentationEquiv` | **SUPPORT** | definition / interface / instance | [line 74](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L74) |
| `QuadraticReturn.presentationEquiv_generator` | **SUPPORT** | proved with signature inputs | [line 92](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L92) |
| `QuadraticReturn.exists_character` | **SUPPORT** | proved with signature inputs | [line 103](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L103) |
| `QuadraticReturn.exp_of_square_zero` | **SUPPORT** | proved with signature inputs | [line 127](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L127) |
| `QuadraticReturn.real_character_generator_zero` | **SUPPORT** | proved with signature inputs | [line 137](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L137) |
| `QuadraticReturn.real_root_zero` | **SUPPORT** | proved with signature inputs | [line 148](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L148) |
| `QuadraticReturn.discriminant_negative` | **SUPPORT** | proved with signature inputs | [line 159](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L159) |
| `QuadraticReturn.coefficients_of_periodic_return` | **SUPPORT** | proved with signature inputs | [line 189](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L189) |
| `QuadraticReturn.complex_classification_of_negative_relation` | **SUPPORT** | proved with signature inputs | [line 218](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L218) |
| `QuadraticReturn.complex_classification` | **ALTERNATIVE** | proved with signature inputs | [line 245](../Drk/Papers/NoFreeParameters/QuadraticReturn.lean#L245) |
| `RecursiveJoint.cyclicity_of_recursive_constraints` | **ALTERNATIVE** | proved with signature inputs | [line 37](../Drk/Papers/NoFreeParameters/RecursiveJoint.lean#L37) |
| `RecursiveJoint.recursive_detection_iff_cyclicity` | **ALTERNATIVE** | proved with signature inputs | [line 71](../Drk/Papers/NoFreeParameters/RecursiveJoint.lean#L71) |
| `RecursiveJoint.joint_consequences_of_recursion` | **ALTERNATIVE** | proved with signature inputs | [line 94](../Drk/Papers/NoFreeParameters/RecursiveJoint.lean#L94) |
| `ResponseGap.H` | **DIAGNOSTIC** | definition / interface / instance | [line 35](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L35) |
| `ResponseGap.u` | **DIAGNOSTIC** | definition / interface / instance | [line 39](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L39) |
| `ResponseGap.extra` | **DIAGNOSTIC** | definition / interface / instance | [line 43](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L43) |
| `ResponseGap.readout` | **DIAGNOSTIC** | definition / interface / instance | [line 46](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L46) |
| `ResponseGap.phase` | **DIAGNOSTIC** | definition / interface / instance | [line 51](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L51) |
| `ResponseGap.jointDerivative` | **DIAGNOSTIC** | definition / interface / instance | [line 54](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L54) |
| `ResponseGap.joint` | **DIAGNOSTIC** | definition / interface / instance | [line 58](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L58) |
| `ResponseGap.proposal` | **DIAGNOSTIC** | definition / interface / instance | [line 63](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L63) |
| `ResponseGap.domain` | **DIAGNOSTIC** | definition / interface / instance | [line 70](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L70) |
| `ResponseGap.u_ne_zero` | **DIAGNOSTIC** | proved with signature inputs | [line 78](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L78) |
| `ResponseGap.branch` | **DIAGNOSTIC** | proved with signature inputs | [line 82](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L82) |
| `ResponseGap.actual_derivative` | **DIAGNOSTIC** | proved with signature inputs | [line 86](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L86) |
| `ResponseGap.actual_pair_derivative` | **DIAGNOSTIC** | proved with signature inputs | [line 93](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L93) |
| `ResponseGap.actual_pair_response` | **DIAGNOSTIC** | proved with signature inputs | [line 102](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L102) |
| `ResponseGap.actual_metric` | **DIAGNOSTIC** | proved with signature inputs | [line 108](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L108) |
| `ResponseGap.all_variations` | **DIAGNOSTIC** | proved with signature inputs | [line 116](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L116) |
| `ResponseGap.return_formula` | **DIAGNOSTIC** | proved with signature inputs | [line 126](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L126) |
| `ResponseGap.joint_hasFDerivAt` | **DIAGNOSTIC** | proved with signature inputs | [line 132](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L132) |
| `ResponseGap.generator_contributions` | **DIAGNOSTIC** | proved with signature inputs | [line 137](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L137) |
| `ResponseGap.generator_response_ne_zero` | **DIAGNOSTIC** | proved with signature inputs | [line 143](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L143) |
| `ResponseGap.scalar_metric` | **DIAGNOSTIC** | proved with signature inputs | [line 148](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L148) |
| `ResponseGap.quadratic_euler_return` | **DIAGNOSTIC** | proved with signature inputs | [line 155](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L155) |
| `ResponseGap.dimensions_and_generation` | **DIAGNOSTIC** | proved with signature inputs | [line 169](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L169) |
| `ResponseGap.actual_update_is_euler_half_return` | **DIAGNOSTIC** | proved with signature inputs | [line 177](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L177) |
| `ResponseGap.actual_history` | **DIAGNOSTIC** | proved with signature inputs | [line 185](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L185) |
| `ResponseGap.transported_variation` | **DIAGNOSTIC** | proved with signature inputs | [line 196](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L196) |
| `ResponseGap.recursive_joint_balance` | **DIAGNOSTIC** | proved with signature inputs | [line 209](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L209) |
| `ResponseGap.extra_not_cyclic` | **DIAGNOSTIC** | proved with signature inputs | [line 223](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L223) |
| `ResponseGap.extra_outside_each_channel` | **DIAGNOSTIC** | proved with signature inputs | [line 231](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L231) |
| `ResponseGap.extra_balances_forever` | **DIAGNOSTIC** | proved with signature inputs | [line 243](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L243) |
| `ResponseGap.extra_survives_with_nonzero_balance` | **DIAGNOSTIC** | proved with signature inputs | [line 255](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L255) |
| `ResponseGap.not_joint_conclusions` | **DIAGNOSTIC** | proved with signature inputs | [line 271](../Drk/Papers/NoFreeParameters/ResponseGap.lean#L271) |
| `ScalarResponse.normal` | **ALTERNATIVE** | definition / interface / instance | [line 24](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L24) |
| `ScalarResponse.absorber` | **ALTERNATIVE** | definition / interface / instance | [line 27](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L27) |
| `ScalarResponse.normal_represents` | **ALTERNATIVE** | proved with signature inputs | [line 31](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L31) |
| `ScalarResponse.normal_ne_zero` | **ALTERNATIVE** | proved with signature inputs | [line 35](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L35) |
| `ScalarResponse.absorber_rank_one` | **ALTERNATIVE** | proved with signature inputs | [line 43](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L43) |
| `ScalarResponse.kernel_eq_absorber_orthogonal` | **ALTERNATIVE** | proved with signature inputs | [line 49](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L49) |
| `ScalarResponse.absorber_eq_kernel_orthogonal` | **ALTERNATIVE** | proved with signature inputs | [line 57](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L57) |
| `ScalarResponse.correction` | **ALTERNATIVE** | definition / interface / instance | [line 67](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L67) |
| `ScalarResponse.correction_mem` | **ALTERNATIVE** | proved with signature inputs | [line 71](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L71) |
| `ScalarResponse.correction_response` | **ALTERNATIVE** | proved with signature inputs | [line 76](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L76) |
| `ScalarResponse.response_injective_on_absorber` | **ALTERNATIVE** | proved with signature inputs | [line 83](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L83) |
| `ScalarResponse.unique_correction` | **ALTERNATIVE** | proved with signature inputs | [line 94](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L94) |
| `ScalarResponse.remainder_in_kernel` | **ALTERNATIVE** | proved with signature inputs | [line 103](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L103) |
| `ScalarResponse.exhaustion_of_metric_preserving_correction` | **ALTERNATIVE** | proved with signature inputs | [line 113](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L113) |
| `ScalarResponse.normal_fixed` | **ALTERNATIVE** | proved with signature inputs | [line 130](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L130) |
| `ScalarResponse.absorber_preserved` | **ALTERNATIVE** | proved with signature inputs | [line 138](../Drk/Papers/NoFreeParameters/ScalarResponse.lean#L138) |
