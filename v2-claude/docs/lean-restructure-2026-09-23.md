# Lean restructure, September 23, 2026

Implements the recommendations of
[the Lean review](lean-review-claude-2026-09-23.md). The `v2` folder is
untouched; this folder (`v2-claude`) carries the restructured build.

## Result

| | Before | After |
| --- | --- | --- |
| Implementation modules | 26 | 24 (+ `Drk/Papers/Common.lean`) |
| Lines under `Drk/Papers` (implementation modules) | 4,819 | 3,422 (2,657 after the cut; the fourth pass added `ClosedHistory`, `Covariance` and the ported `KernelBoundaryResponse`) |
| Theorems | 288 | 247 (181 after the cut) |
| Definitions | 69 | 70 |
| Check files / theorem reports | 17 / 291 | 15 / 250 |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` | same; no `sorry`, no custom axiom |

`lake build` and `make check` pass.

## What changed

### One structure for the return data

`Drk.FPL.ReturnRealization` (skew `Q`; `aI + bQ` with `b ≠ 0` returning the
kernel; a state with `Qu ≠ 0`) replaces `ScalarConclusions`,
`MetricReturn.Conclusions`, the conclusion tuple of
`joint_scalar_horizontal_restriction`, and the `F → _` argument lists of every
recursive theorem. The frequency `ω` is an explicit definition with
`ω_pos`, `ω_sq`, `quad`, `ellipse` proved about it, replacing the
existential inside `ScalarConclusions` and its `Classical.choose`
re-extraction as `C7Euler.returnFrequency`.

### One Euler algebra

`Drk.FPL.EulerAlgebra` is the former algebra section of `ConjunctiveReturn`.
It has the weakest hypotheses of the three previous versions
(`QuadraticReturn.complex_classification` needed a supplied dimension and
period; `MetricReturn.complex_classification_of_metric` needed a supplied
dimension and metric) and proves the others' `finrank = 2` as a conclusion.
The two stronger-hypothesis versions and their Euler corollaries in
`QuadraticEuler` were deleted.

### One conditional selection theorem

`ReturnRealization.fpl_conditional`: `V = ℂ·u` (C7, in the ambient complex
structure) and `dim_ℂ V = n − 1` give `n = 2`. It replaces
`Exhaustion.dimension_two` as the entry point (that lemma survives as the
arithmetic core), `JointResponse.dimension_two_of_metric_preserving_channel`,
`QuadraticEuler.dimension_two_of_cyclic_response`, and all of `C7Euler`.
`C7Euler` was deleted because it installed a second complex structure on the
response (with `i` acting as `Q/ω`) and took the CR count in that structure,
so its `n = 2` was `dimension_two` restated; see review §3.3.

### One containment lemma

`ReturnRealization.c7_of_return_containment` (through
`ResponseData.c7_of_return_identity` and `ReturnInvariant.twoTerm_inverse_identity`)
replaces `exhaustion_of_faithful_channel`, `exhaustion_of_metric_preserving_channel`,
`exhaustion_of_kernel_return`, `exhaustion_of_twoTerm_kernel_return`,
`kernel_defect_of_not_c7`, `kernel_defect_of_not_c7_twoTerm`,
`evaluated_response_c7`, `WholeStateResponse.exhaustion_of_actual_action`,
`RecursiveResponse.exhaustion_of_recursive_constraints`,
`exhaustion_of_recursive_balance`, `RecursiveJoint.cyclicity_of_recursive_constraints`,
`MetricReturn.cyclicity_of_actual_action`,
`ScalarResponse.exhaustion_of_metric_preserving_correction`. Its docstring
states that the containment premise is equivalent to C7 for this transport
(`scalar_containment_iff_c7`), so it is a reformulation, not a derivation.
The "C7 proved by contradiction" wrappers
(`c7_at_every_recursive_return`, `recursive_scalar_conclusions_with_c7`,
`recursive_evaluated_response_with_c7`,
`recursive_evaluated_c7_and_renewed_response`,
`recursive_primitive_absorber_identification`,
`recursive_c7_and_renewed_response`, `recursive_boundary_dimension_two`)
and the `SingleChannel` family were deleted with them.

### The gap in one file

`Drk.FPL.OpenObligations` states `BoundaryExhaustion` and `CRCount` as
definitions and the unstatable obligations (`IntrinsicGeneration`,
`CH2Realizes`) as predicate fields of `Obligations`. `fixed_point_law` is the
Fixed Point Law with every unproved step a named hypothesis. Adding theorems
elsewhere does not change its status until one of those hypotheses is
discharged.

Second pass, same day: C5 and C6 are now stated at the return level instead
of as an opaque predicate. `VerticalResponse G` is the real span of a set of
phase generators; C5 is `vertical_pos` (a nonzero generator), C6 is
`CanonicalAbsorber G` (the span is one real line). `commute_of_canonical`
and `not_canonical_of_not_commute` give the checkable form of "no invariant
line": two non-commuting generators refute C6, which is how the quaternionic
and octonionic phase groups fail (`FixedPointLawChecks` does this for
`ℍ[ℝ]`; mathlib has no octonions). With C6, `adjoin_eq_of_canonical` and
`phase_algebra_finrank` give the phase algebra `ℝ[Q] ≅ ℂ`: that is field
selection as a theorem about the realization. `field_of_table` is the
pincer on `{0, 1, 3, 7}` with the three exclusions as hypotheses; the
earlier `field_pincer` was removed because `omega` proved it without the
table. `BoundaryGenerated` merges C6 and C7 into one clause and implies
both. `fixed_point_law` now concludes both the field (phase algebra of real
dimension two) and `n = 2`.

Third pass, same day, after the author's remark that C5/C6 are better
stated as `∃ ω > 0, Q² = −ω²I ∧ a² + ω²b² = 1`: that formula is
`phase_invariant`, a theorem of the realization's fields (it was already
`quad` and `ellipse`). Under that reading the return has a single
generator, `canonical_singleton` gives C6 for free, and
`fixed_point_law_twoTerm` states the law with no separate C6 hypothesis.
The general `CanonicalAbsorber G` is kept for the case where a datum
supplies several phase generators, which is exactly where `ℍ` and `𝕆`
fail (`i² = −1` holds there too; the single-generator form is what
excludes them).

### Recursion kept, wrappers removed

`RecursiveResponse` keeps the orbit/transport calculus, `AdmittedVariation`,
`recursive_constraint` and `recursive_balance`.
`ReturnRealization.returns_along_orbit`, `alongOrbit` and
`response_ne_of_recursive_balance` are the only orbit-level statements; they
take their data at every admitted state and say so.

### Shared instances

`Drk/Papers/Common.lean` provides the real-scalar instances on a complex
inner product space as `scoped instance`s under `Drk.RealScalars`, replacing
three copies of two `local instance`s.

### Deleted outright

`SectionRecursion` (consequences of an idempotent action no realization
uses), `ScalarResponse` (optional Riesz route, unused), `RecursiveJoint`,
`JointResponse.Requirements` and `C7FromFullConjunction` (uninterpreted
predicates), `higher_complex_dimension_kernel_defect`,
`horizontal_phase_response_positive`, `phase_balance_requires_horizontal`,
`BoundaryTest.{phase_square, invariant_real_linear_readout_zero, Horizontal,
horizontal_complex_dimension, ch3_center_test}`,
`ReturnInvariant.{twoTerm_mul, quadratic_of_kernel_flow,
negative_quadratic_of_return, exists_defect_iff_quadratic_failure,
exists_defect_of_one_quadratic_failure, kernelDefect_twoTerm,
phase_return_iff, eigenmode_invariant, returns_mul, ellipse_multiplicative,
frequency_square_eq, returnMatrix, det_returnMatrix}`,
`WholeStateResponse.{responseSpace, response_space_finrank,
derivative_mem_of_local_increments, response_space_le_of_local_increments,
admitted_fixed_of_idempotent, response_identity_of_open_admission}`,
`RecursiveResponse.{future_failure_excludes_variation,
recursiveConstraintSpace, variation_mem_recursiveConstraintSpace,
balanced_contributions_nonzero_iff}`, `Exhaustion.{evaluated, evaluated_mem}`,
`ConjunctiveReturn.normalization_at_every_return` (compose
`FixedMeasure.scale_eq_one_of_same_measure` with `orbit_output`).

### Fourth pass: conjunctive closure and recursion

`ClosedHistory` states the conjunction on one history (exact return,
renewed admission, C7 on the produced line) with no assumption on the form
of the return. The former fields of `ReturnRealization` (skew `Q`, two-term
shape, `b ≠ 0`) become theorems: `T u = λ u`, `|λ| = 1`, and the author's
invariant with `ω = 1`. Recursion gives `Tⁿ u = λⁿ u`; closure of the
history after `N` returns gives `λᴺ = 1`; two-step closure with a
nontrivial first return gives `λ = −1`, so the Euler identity is the
statement that the history closes in two returns. `ofGramAction` and
`orbit_gramAction` tie this to an actual `ClosureProposal`.

`Covariance` formalizes DRK §5 well-posedness as covariance with the
presentation equivalences and proves Schur's lemma: covariant plus
irreducible gives a scalar return, and exact return makes it a unit phase.
This is the sense in which "well-posed and integrable" determines the
return; the irreducibility of a candidate's response space is the
per-candidate input. Integrability alone gives the kernel projection,
which is the identity on admitted sections and yields a stationary history
(the September section-state calculation), so the equivalences are needed.

`KernelBoundaryResponse` is ported from `v2` (added there the same day by
other work); it computes C7 on the Bergman chart, true in `ℂ²` and false in
`ℂ³`, which is the per-candidate computation that can replace the CR count.

`ChartDimension` makes the count a computation: on the ball kernel in
`ℂ^(m+1)` the horizontal subspace at a centered point is the orthogonal
complement of the point, of complex dimension `m`, so C7 on that chart
holds iff `m + 1 = 2`, and a `ClosedHistory` whose admitted response is
that subspace is in dimension two with no count hypothesis
(`ClosedHistory.chart_dimension`). A separate "law on a closed history" was
added and then removed as redundant with `ClosedHistory.dimension_two`.

### Fifth pass: C7 proved, the count computed

`GeneratedResponse` proves C7 on the produced line from the DRK admission
rule. Under a unit-scalar return the states closure produces from the seed
form the phase orbit; that orbit is an `AdmittedDomain` with a
`ReproductiveBranch` (generated, not supplied); its admitted variations at
the seed lie in `ℂ·u` and include `i·u`; so the closure-generated response
is `ℂ·u`. `closedHistory` therefore has no C7 field left to supply.
`selection_on_chart` combines this with `ChartDimension`: the generated
response equals the ball chart's horizontal subspace iff `m + 1 = 2`.

What remains unproved is that the candidate's kernel is a ball kernel on
some `ℂ^(m+1)`. The paper takes this from the Cartan classification once a
rank-one boundary is assumed; no theorem in either paper derives it from
the datum, and it would need a rigidity result (every DRK realization is a
rank-one symmetric space with its Bergman kernel). Irreducibility of the
presentation equivalences on the candidate's response is likewise a
per-candidate fact (classical for the unitary group), stated as a
hypothesis of `unit_scalar_of_wellPosed`.

### Sixth pass: the geometry closed from C6, nothing cited

After reviewing the April Zenodo versions (19639442 to 19779033) and the
June unified version (20497622): those versions start on the ball and cite
Cartan, Wang and Mok; v4 §12 obtains the ball from constant holomorphic
sectional curvature, completeness and simple connectedness, with constant
curvature from the assumed kernel form. `Classification` derives constant
curvature from C6 in its full form (no angular invariants,
`TwoPointHomogeneous`): every isotropy-invariant function of direction is
constant at the seed, and homogeneity, proved from generated admission
(`transitive_of_phases`), continues the constant along the admitted domain
(`constant_curvature_of_closure`). The same clause gives irreducibility
(`irreducible_of_twoPoint`), hence Schur's scalar return and the generated
C7 line. The contrapositive `not_twoPoint_of_nonconstant_curvature` is the
bidisk exclusion, checked on the bidisk's curvature profile.

Two imports were then removed. "Isometries preserve curvature" is a theorem
once curvature is a functional of the kernel (`CurvatureData.ofKernel`),
because the equivalences preserve the kernel. The space-form uniqueness
theorem is not needed: `n = 2` comes from `selection_of_jet`, the
codimension-one count of the jet-horizontal subspace on any finite-dimensional
state space with nonzero first-order response, and the endpoint
`IsComplexHyperbolicPlane` is the definition of `CH²`, whose uniqueness up
to isometry is never invoked. The remaining datum inputs are: phases among
the presentation equivalences, C6, C5's nonzero response, the negative sign
of the curvature, completeness and simple connectedness, each with v4 §12's
justification where the paper gives one.

## Old-to-new name map

| Old | New |
| --- | --- |
| `ConjunctiveReturn.ScalarConclusions Q u a b` | `ReturnRealization` (fields) |
| `ConjunctiveReturn.scalar_consequences_of_joint_return` | `ReturnRealization.ofFlow` + `response_ne_of_balance` |
| `ConjunctiveReturn.joint_recursive_consequences` | `ReturnRealization.alongOrbit`, `response_ne_of_recursive_balance`, plus the unchanged `recursive_pair_response_mem`, `transport_norm`, `recursive_balance` |
| `ConjunctiveReturn.kernel_defect_zero_at_recursive_return` | `ReturnRealization.returns_along_orbit` |
| `ConjunctiveReturn.no_kernel_defect_of_scalar_conclusions` | `ReturnRealization.defect_zero` |
| `ConjunctiveReturn.{generated_algebra_dimension, euler_half_return, ...}` | `EulerAlgebra.*` |
| `ReturnInvariant.negative_quadratic_of_return` | `ReturnInvariant.sq_lt_one_of_return` + `ReturnRealization.{ω, quad, ellipse}` |
| `JointResponse.twoTerm_return_identity` | `ReturnInvariant.twoTerm_inverse_identity` |
| `JointResponse.exhaustion_of_twoTerm_kernel_return` | `ReturnRealization.c7_of_return_containment` |
| `JointResponse.{norm_preserving_response_injective, exhaustion_of_finite_metric_channel}` | `Selection.*` (same names) |
| `Exhaustion.dimension_two` (entry) | `ReturnRealization.fpl_conditional` |
| `C7Euler.*`, `QuadraticEuler.cyclic_complex_dimension` | `ReturnRealization.line_finrank`, `fpl_conditional` |
| `QuadraticReturn.*`, `QuadraticEuler.*`, `MetricReturn.*` | `EulerAlgebra.*`, `ReturnRealization.*` |

## Not changed

The status documents under `papers/no-free-parameters/*.md` and
`docs/issues.md` describe the pre-restructure development and are kept as
history. `papers/no-free-parameters/lean.md` and
`papers/distinguished-reproducing-kernel/lean.md` were rewritten to the new
layout. Frozen manuscripts and the algebraic archive were not touched.
