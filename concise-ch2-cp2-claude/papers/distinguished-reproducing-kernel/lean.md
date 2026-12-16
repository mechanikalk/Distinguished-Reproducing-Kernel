# New Lean map

The [active declaration role index](../../docs/lean-review-roles.md) labels
main results, bridges, support, alternative routes, diagnostics and open
targets. The labels describe their role, not whether their realization inputs
have been discharged. Matching comments appear in every indexed Lean declaration.

Namespace: `Drk.DRK`. Entry module: `Drk.Papers.DistinguishedReproducingKernel`.

| Claim | Declarations | Explicit assumptions |
| --- | --- | --- |
| Mixed return invariant | `ReturnInvariant.quadratic_of_kernel_flow`, `negative_quadratic_of_return`, `ellipse_iff_return`, `eigenmode_invariant` | A differentiable family of bounded complex-linear Gram-kernel transports supplies skew-adjointness. An exact aI+bQ return with b≠0 forces quadratic closure; nonzero response gives a positive frequency and the ellipse invariant. The intrinsic DRK boundary/action identification and multiplicity are not supplied or proved. See [the calculation](../no-free-parameters/return-invariant.md). |
| Recursive response | `RecursiveResponse.orbit_output`, `hasFDerivAt_orbit`, `AdmittedVariation.iterate`, `recursive_balance` | The actual produced state and variation are fed through the same action. Every later return constrains the same transported variation. Future detection is an optional sufficient route, not a requirement on all state content. |
| Section-state recursion | `SectionRecursion.recursive_domain_iff_fixed`, `response_fixes_admitted_variation`, `recursive_test_eq_initial`, `section_constraintSpace` | An additional idempotence hypothesis, together with predecessor admission, fixes states and admitted variations without ambient openness; state equality is not a datum premise. For the source projection formula every coupled test repeats its initial value. No full intrinsic DRK realization or counterexample is asserted. |
| DRK-001/002 | `ClosureProposal`, `ExactReturn`, `WellDefined`, `AdmittedDomain` | Nonzero designated kernel; abstract proper-carriage relation; partial single-valued action; admission predicate satisfying the three stated conditions |
| DRK-003 | `Transition`, `Reproduces`, `ReproductiveBranch`, `recursiveClosure_iff` | The four recursive-domain clauses are equivalent to the existing domain and branch. Definedness is derived from forward exact reproduction in this characterization; existence is not asserted for arbitrary proposals. |
| DRK-004 | `Chain`, `finite_predecessors`, `finite_successors`, `finite_prior_and_further_closure` | Admitted center; predecessors from the domain; successors additionally require a branch |
| DRK-005 | `kernel_drift_excludes_transition` | Existing output and inequality of its kernel component |
| DRK-006 | `transition_carries_both`, `output_without_proper_carriage_excludes_transition` | Domain carriage property |
| DRK-007 | `reproduces_iff_output_admitted`, `transition_output_unique` | Given action is a partial function; input admitted and specified output. Uniqueness compares two outputs of that same input, not input with successor |
| DRK-008 | `Analytic.Presentations.stable_unique`, `unequal_limits_exclude_stability`, `missing_limit_excludes_stability`; `admitted_has_common_limit`, `transition_has_common_exact_pair`, `unstable_excludes_admission` | Fixed nonempty presentation family; Hausdorff output and nontrivial limit filter for uniqueness; explicit correspondence to the same closure action for admission results |
| C4 analytic bridge | `Analytic.kernel_integrand_integrable`, `integral_returns_kernel`, `generated_kernel_integral` | Positive kernel/RKHS and supplied isometric L² realization; the last theorem uses H_K actually constructed from K; measure and whole-state construction remain open |
| DRK-A01 | `KernelRepresentation.basis_integrand_integrable`, `basis_integral_returns_kernel`, `basis_independent`, `exists_counting_representation`, `generated_counting_representation` | Positive K constructs H_K and an integral on basis indices, with no supplied isometry or density. The integral's value is independent of basis. Does not construct the whole-state action. |
| DRK-A02 | `PointMeasureObstruction.finiteKernel_posDef`, `no_diagonal_reproduction` | Positive 2×2 kernel with no scalar point weights satisfying K diag(d) K = K; tests an inference, not a full DRK realization |
| DRK-A03 | `FixedMeasure.convolution_scale`, `scale_eq_one_of_same_measure` | Actual scalar kernel integral with the same measure; both reproduction hypotheses include integrability. No metric or dimension is assumed; the whole-state bridge remains open. |
| DRK-A04 | `PhaseResponse.generated_kernel_supplies_phase`, `orbit_hasDerivAt_zero`, `phaseLine_equivariant` | Nonzero positive complex K, with H_K constructed from K. The real section-fiber phase line is not yet identified with boundary response. |
| DRK-A05 | `KernelTransport.adjoint_comp_eq_id`, `inner_preserved`, `norm_preserved` | One continuous complex-linear transport returns the exact Gram kernel. Density of sections extends preservation to the entire H_K. |
| DRK-A06 | `WholeStateResponse.response`, `response_eq_of_stable_presentations`, `pair_response_of_branch`, `response_metric_of_gram_action`, `phase_survives_gram_action` | Response is computed from P.action in a differentiable real chart. A specified common Gram/state-transport formula plus an actual reproductive transition gives preservation of the actual response norm. No intrinsic-generation or single-channel assertion is hidden in the construction. |
| DRK-A07 | `ReturnBalance.return_hasFDerivAt_zero_of_branch`, `return_hasGradientAt_zero`, `branch_balance`, `exact_return_of_stationary`, `branch_of_stationary_return` | Differentiable joint formula identifies the two contributions to actual return. Connected-chart stationarity and an exact anchor recover kernel return; renewed admission is an explicit additional premise for a structural branch. |

The proposal, exact-return and recursive-closure declarations are in
`Drk.DRK.ClosureProposal`; transitions and finite chains are in its
`AdmittedDomain` namespace. The generic orbit and its structural theorems
are defined in `History.lean` under `Drk.DRK.RecursiveResponse`. See [Closure.lean](../../Drk/Papers/DistinguishedReproducingKernel/Closure.lean)
and [History.lean](../../Drk/Papers/DistinguishedReproducingKernel/History.lean).
The analytic declarations are in `Drk.DRK.Analytic`, in
[Analytic.lean](../../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean).

`Option.none` represents absence of a realized technical value; it does not
encode or prove analytic divergence. Both kernel and state are arbitrary types.
The arbitrary map is a structural interface, not evidence of co-determination.
The proper-carriage relation has no built-in order laws until a realization
supplies them. Histories retain every admitted edge; no choice axiom is needed
for the finite existential chains.

No global axioms, proof placeholders, or inherited DRK modules are used.
Run `make check` for compilation, examples, and dependency reports. The
core closure and finite-history proofs use no axioms; the analytic results use standard mathlib
foundations. DRK-009–013 remain documentation targets. See the
[derivation report](../no-free-parameters/c4-c6-derivation.md) for exact scope.

## Action constructed from evaluated presentations

The paper's requirement of kernel-generated reproduction is part of the datum;
the partial `ClosureProposal` record does not itself formalize that requirement.
[EvaluatedConstruction.lean](../../Drk/Papers/DistinguishedReproducingKernel/EvaluatedConstruction.lean)
now separates independently prescribed evaluated data from the resulting action.
Its data contain no action field. Every stage reads the input's internal kernel,
and `evaluate_at_maintained` proves that this is the maintained kernel on admitted
inputs. The action is defined precisely when the allowed presentations have a
common limit, with that limit as its complete kernel/state output.

`realizes` proves the analytic realization equation for this constructed action.
`action_eq_of_realizes` then identifies every proposal realizing those same
evaluations, including its undefined inputs, without an action-equality premise.
The admission and branch transfer lemmas retain the same admitted states. Their
kernel and carriage comparisons are explicit; `Realizes` alone does not inspect
those independent fields of an arbitrary proposal.

[GeneratedConstructionIdentification.lean](../../Drk/Papers/NoFreeParameters/GeneratedConstructionIdentification.lean)
instantiates this layer with the existing finite section evaluations for both
kernel signs. The evaluator actually consumes its kernel argument in both output
kernel fields. Its unique-limit proposal equals `gluedProposal`, and any realization
of the same evaluations supplies the full output specification and the same
successor history. All comparisons for the implemented instance are proved.

This formalizes action generation **from a given evaluated construction**. It
does not certify that an arbitrary function is intrinsically generated merely
because it accepts a kernel argument, or identify every possible evaluation rule
with this one. No new field, dimension, kernel-profile, or response-exhaustion
axiom is introduced. The exact guarded convolution construction remains in
`CarriedKernelConvolution`; no artificial analytic stages are added outside its
integrability domain, and its existing R/H/O contradictions retain their scope.

## Internal kernel and symmetry connection

[KernelCarriage.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelCarriage.lean)
connects proper carriage to a kernel projection from the whole state. Its
`symmetry_iff`, `transition_symmetry`, and `iterate_symmetry` prove that the
internal kernel has exactly K's comparison symmetries through actual returns.
The existing `KernelRealization` now has internal-value and section-transport
lemmas. The structural projection agreement remains explicit, while symmetry
inheritance is proved. The concrete CH² test proves that agreement from the
state's first field and also proves changing non-kernel content. See the
[connection record](../../docs/kernel-state-notation.md#lean-connection-added-internal-kernel-carriage).

## Consolidated closure foundation

The review's Steps 01 and 02 now state distinct parts of one construction:
one exact-return event, then the nonempty recursively admitted domain.
The checked equivalence derives definedness from forward reproduction.
The weaker domain keeps that field for analytic lemmas used before a branch
is known. Shared generic history proofs replace the duplicate admission
induction in `KernelCarriage`; no analytic or selection premise is added.
See [the dependency record](../../docs/kernel-state-notation.md#closure-consolidation-steps-01-04).
