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
| Check files / theorem reports | 17 / 291 | 18 / 302 |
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

### Fifth and sixth passes, corrected by review

The fifth pass claimed C7 proved from generated admission and the sixth
claimed the geometry closed with nothing cited. The September 23 review
found four substantive errors: the two-point condition was vacuous (the
basepoint and the response directions were one vector), the generated domain
was the phase circle rather than anything the recursion produces, the line
it produced was the radial/phase line through the point (C5), not the
horizontal exhaustion (C7), the final theorem carried an identification
hypothesis between unrelated objects, and the "`CH²`" predicate enforced
nothing. See [the review response](review-response-2026-09-23.md).

What stands after the correction. `GeneratedResponse`: the phase channel's
orbit is an admitted domain whose response at the seed is the phase line;
the kernel section alone has no response, so C5 forces content beyond `K`
(C1's proper carriage as a consequence). `ChartDimension`: the horizontal
subspace of any kernel has codimension one where the response is nonzero.
`Classification`: with the basepoint, response functional and horizontal
subspace separated, C6 on the horizontal subspace is satisfiable, and C7 as
a single horizontal line, natural under the isotropy, gives `dim H = 2`; C7
is not derivable from the rest (`ℂ³`). Kernel-line functionals are
equivariant and constant on horizontal unit directions under C6; no claim
about holomorphic sectional curvature or `CH²` is made.

### Seventh pass (September 24): the proof worked backwards

`CH2Model` assumes `CH²` in its centered chart with the ball kernel and
checks the clauses one by one: C2 (kernel preserved by the phase transport
and by every isometry), Euler on the geometric generator, C5 (nonzero
first-order response; horizontal subspace of dimension one; the vertical
line from the phase channel meets it only in `0`), C6 (isotropy `diag(1,c)`
transitive on horizontal unit vectors; admission natural), C7 (the
horizontal response is the single line through the seed, computed), and
the corrected dimension theorem returning `dim H = 2`. On this model the
phase transport on the horizontal line factors through one complex
amplitude, so the residue-absorption and phase-transport readings of the
return coincide: `CH²` satisfies both and cannot distinguish them. `CH³`
fails C7 with the kernel still preserved.

### Eighth pass (September 24): C4 on the ball

`BallReproduction` proves the integral reproduction
`∫_{B²} K(z,ζ) K(ζ,w) dV(ζ) = (π²/2) K(z,w)` for `K(z,w) = (1 − ⟪w,z⟫)⁻³`
under the raw volume of the unit ball of `ℂ × ℂ`, with `z, w` in the ball.
The chain is elementary and complete on mathlib: the angular integral
`∫ e^{ikθ} = 2π δ_{k0}`; a radial weight times `ζ^a ζ̄^b` in polar
coordinates; the disc moments `π R^{2a+2}/(a+1) δ_{ab}`; the Beta integral
at natural arguments from `Complex.betaIntegral` and the substitution
`u = r²`; the ball moments `π² a₁! a₂!/(a₁+a₂+2)! δ_{αβ}` by Fubini with
the second disc of radius `√(1−‖ζ₁‖²)`; the pairing moments
`δ_{kl} π² k!/(k+2)! ⟪w,z⟫^k` by the binomial expansion and
`C(k,j) j! (k−j)! = k!`; the kernel series `Σ C(k+2,2) x^k = (1−x)⁻³`,
exchanged with the integral twice using `integral_tsum_of_summable_integral_norm`
under the Cauchy–Schwarz bound `‖⟪ζ,z⟫‖ ≤ ‖z‖` on the ball; and the constant
`C(k+2,2) k!/(k+2)! = 1/2`. `CH2Model.c4` transports the result to the
chart `EuclideanSpace ℂ (Fin 2)` through `kernel_eq_ball_kernel`, the
coordinate identification of the kernel. The integral itself is stated on
`ℂ × ℂ`; the identification of the chart's own Haar volume with the product
volume is not needed for the statement and is not formalized. With this,
every clause of the datum, as formalized, holds on `CH²` in Lean: the
existence half of FPL-007 is closed. Uniqueness is a separate obligation
and is untouched by this pass. `scripts/check_ball_family.py` is now an
independent numerical check rather than the only evidence.

### Ninth pass (September 25): the balanced transport, conditionally

A reviewer's calculation: if the return generator is `diag(a, b, …, b)`
by horizontal symmetry, the whole-space quadratic return gives
`a² = b² ≠ 0`, and determinant-one transport along the Euler flow gives
`a + (n−1) b = 0`, then `n = 2` with C7 as a conclusion. `BalancedTransport`
records this as a theorem with the trace condition as a named hypothesis:
`Split.trace_add` is the trace formula, `Split.finrank_eq_two_of_quadratic`
the selection. It is not a derivation from the datum. On the model the
premise fails for the generator actually computed: `geometricGenerator_trace`
gives `tr(iκ·1) = 2iκ`. The traceless representative `diag(iκ, −iκ)`
(`balanced`) moves the basepoint identically (`balancedFlow_center`),
squares to `−κ²`, preserves the kernel along its flow (`c2_balanced`), has
the Euler half-return `−1` (`balanced_half_return`), and is the derivative
of its flow; it differs from the common phase only by conjugating the phase
on the horizontal line (`balanced_horizontal`). So the vertical orbit does
not distinguish the two, and the trace condition is the same open question
as the phase-transport versus residue-absorption reading of the return on
`W`. If the no-free-parameters principle is read as "no free overall phase
in the transport", the balanced representative is forced and `n = 2`
follows without C7 as an input; that reading is a claim about the datum,
not a theorem here.

### Tenth pass (September 25): frame reconstruction in `ℂ²`

A reviewer's route: a unit direction `ν` together with a fixed frame
determinant `δ` determines the unit horizontal partner
`m = δ(−ν̄₂, ν̄₁)` (the quaternionic `j` on `ℂ² = ℍ`), and the frame
`[ν, m]` carries the transport `diag(d, d̄)`, which is the balanced flow in
that frame. `CH2Model` records the reconstruction (`partner_unique`, with
`partner_horizontal`, `det2_partner`, `partner_norm`) and the two facts
that locate its premise. First, under the isotropy `U(2)` of the datum the
stabilizer of `ν` acts on the line `ν^⊥` by phases, so no equivariant
partner exists even in `ℂ²` (`no_invariant_partner`): the datum yields the
horizontal line (C7), not a vector in it. Second, the frame determinant is
scaled by `c` under the isotropy element `diag(1, c)` (`diagIso_det2`),
preserved by the balanced flow (`balancedFlow_det`), and scaled by
`e^{2iκt}` under the common phase (`geometricFlow_det`). So "one direction
plus a fixed determinant" is the unimodular reading of the ninth pass: the
determinant removes the free overall phase, which is what turns the line
into a frame. The `n ≥ 3` obstruction in the reviewer's note is the
naturality argument already in `Classification` and does not need the
determinant. The connection to the DRK operator's actual response is
unchanged (V2-025, V2-027).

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
