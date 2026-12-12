# Exact return, whole-state geometry, and the same measure

September 30, 2026. Status: **proved-conditional**.

The Lean connection is in
[`KernelGeometryMeasure.lean`](../../Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean).
It uses the existing admitted states, actual successor, internal kernel,
realization and recursive orbit. No data structure or axiom was added.

## What is connected

The important distinction in “Σ carries K” is between reading K out of a
field and having K determine the geometry of the admitted whole states.
`KernelCarriage` already handles the internal reading. The existing
`MetricFromKernel` formula handles the latter, when its evaluation domain
is the admitted whole-state subtype. The new theorem uses both together;
it does not silently strengthen the uninterpreted `properlyCarries` predicate.

The actual return is denoted by F below, with Fⁿ its n-fold iterate. K(x,y)
is the evaluation of the same maintained kernel at admitted states x,y,
written `R.value x y` in Lean. It is not another kernel object.

| Step | Logical statement | English and Lean connection |
| --- | --- | --- |
| 1 | ∀x,y, K(Fx,Fy) = K(x,y) | The existing scalar-return result and verified section/action formula give exact comparisons for the actual update. `maintained_kernel_return`. |
| 2 | ∀y, ∃x, F(x) = y | The datum's admitted predecessor clause supplies surjectivity. Existing `admittedReturn_surjective`. |
| 3 | ∀x,y, dist(Fx,Fy) = dist(x,y) | The existing fixed readout of the four kernel values supplies the whole admitted-state metric. Exact comparisons preserve it. Existing `isometry_of_exact_kernel`. |
| 4 | ∀B measurable, μ(F⁻¹B) = μ(B) | An onto isometry preserves the metric's Hausdorff measure. A fixed weight read from K(x,x) is preserved by Step 1. `weighted_measurePreserving_of_exact_kernel`. |
| 5 | ∀n,x,y, K(Fⁿx,Fⁿy) = K(x,y) | The same comparisons remain exact through the actual recursive history. `admitted_kernel_iterate`; `admitted_iterate_val` identifies it with the pre-existing orbit. |
| 6 | ∀n, Isometry(Fⁿ) ∧ MeasurePreserving(Fⁿ,μ,μ) | The metric and the same fixed measure return at every iteration. `admitted_recursive_metric_measure`. |
| 7 | ∀x,y, section(x) = section(y) ⇒ x = y | If K determines the whole admitted-state metric, identical evaluation sections cannot hide distinct whole states. `state_eq_of_section_eq`. |

`recursive_maintained_geometry` combines these connections with the existing
internal carriage and exact pair output. At every actual return the state
carries the same K, and the action produces (K, next state). This does not
assert either Σ′ = Σ or Σ′ ≠ Σ.

## Which measure is proved preserved

The implemented prescription is

μ(B) = ∫ over B ρ(K(x,x)) dHᵈ(x),

where Hᵈ is Hausdorff measure for the kernel-determined metric, d is fixed,
and ρ is a fixed measurable diagonal-weight prescription. The unweighted
case is also proved directly. Neither d nor ρ changes between returns.
A fixed normalization can be part of ρ; there is no corrective normalization
at a later evaluation.

This is a concrete sufficient prescription, not a proof that every measure
is fixed by kernel symmetry. Identifying the prescribed DRK measure with
this construction remains a realization obligation. In particular, no
identity with the thermodynamic density Cμ(1−‖z‖²)⁻⁴ relative to its stated
reference measure has been proved here. Hausdorff measure has not simply
been renamed that density.

## Exact normalization after transport

`scale_eq_one_after_measure_transport` connects to the existing fixed-measure
integral theorem. If nonzero K reproduces with this same μ, and nonzero cK
reproduces with its transported measure F_*μ, then preservation gives
F_*μ = μ and the existing theorem gives c = 1.

The check file explicitly supplies measure preservation from the new
kernel/metric bridge. It does not assume it as another condition in that
composition. Integrability and the integral reproduction identity remain
explicit: preservation alone does not prove that K reproduces under μ.

## Remaining inputs and scope

| Input | Source or remaining obligation |
| --- | --- |
| Existing proposal, admitted domain and reproductive branch | The existing DRK structural interfaces; not a new state or admission set. |
| Internal kernel and its agreement with proper carriage | Existing `KernelCarriage`; supplies internal K along the actual orbit. |
| Positive complex RKHS realization and scalar conclusions | Existing `KernelRealization` and scalar-return results. Their intrinsic physical realization is not constructed by this bridge. |
| Section/action formula | Must identify the actual state update with the already verified section transport. Used, not discarded. |
| Fixed whole-state metric readout | The existing `MetricFromKernel` identity, applied on the full admitted-state domain. It is not inferred from a kernel storage field. |
| Metric Borel structure and measurable fixed weight | Analytic data needed to state and prove this measure result. |
| Isometry and measure preservation | Conclusions, not independent inputs to the main theorem. |
| Surjectivity at every return | Derived from admitted predecessors and iteration. |
| Particular measure, normalization and analytic reproduction | Must be identified and verified for the same intended realization. |

This closes a metric-to-measure transport bridge. It does not establish the
full symmetry-to-carriage converse, a geometric classification, or CH²
uniqueness. The check includes a changing state with a nonconstant weight;
it also proves that a constant comparison function K(x,y) = 1 cannot
determine the ordinary real-line metric. A maintained kernel object staying
fixed does not mean that its comparison function is constant in x,y. The updated review PDF includes this connection as Step 37 on pages 45-46,
with each logical statement followed by its English reading.

## Verification

See [the verification log](../../docs/verification.md) and
[the machine-readable record](../../checks/kernel-metric-measure-verification.json).
