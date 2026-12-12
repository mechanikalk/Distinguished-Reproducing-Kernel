-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.KernelGeometryBridge
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
Preserve the metric and its fixed kernel-weighted measure through the SAME
actual admitted-state return. No new state, admission predicate, kernel
object or measure-preservation field is introduced.

Exact comparison of the whole admitted states gives the existing metric
isometry. The datum's predecessors give surjectivity. Those conclusions
preserve Hausdorff measure; a fixed weight read from the same kernel diagonal
is also preserved. The construction and its normalization are held fixed
at every iterate, never adjusted to repair a failed return.

This is a concrete measure-preservation bridge, not a claim that every DRK
measure is a weighted Hausdorff measure or that this measure automatically
reproduces K. Its metric readout and section/action identification are the
existing realization obligations. Analytic reproduction with this same
measure is a separate statement, connected to the no-rescaling result below.
-/

noncomputable section
namespace Drk.FPL.KernelGeometryMeasure

open Drk.DRK KernelGeometryCover KernelGeometryBridge MeasureTheory
open scoped ENNReal

section WeightedMeasure

variable {X : Type*} [MeasurableSpace X]

/-- A fixed invariant weight does not require a second measure-preservation
assumption. No finiteness or probability normalization is used. -/
-- Review role: SUPPORT | KernelGeometryMeasure.measurePreserving_withDensity_of_invariant
theorem measurePreserving_withDensity_of_invariant {f : X → X} {μ : Measure X}
    (hf : MeasurePreserving f μ μ) {w : X → ℝ≥0∞}
    (hw : Measurable w) (hinvariant : ∀ x, w (f x) = w x) :
    MeasurePreserving f (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨hf.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs,
    withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs]
  simpa only [hinvariant] using (hf.restrict_preimage hs).lintegral_comp hw

end WeightedMeasure

section ExactGeometry

variable {X V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The fixed metric readout and exact kernel comparison give the isometry;
onto-ness makes its metric Hausdorff measure return exactly as well. -/
-- Review role: SUPPORT | KernelGeometryMeasure.measurePreserving_of_exact_kernel
theorem measurePreserving_of_exact_kernel
    (K : X → X → V) (readout : V → V → V → V → ℝ)
    (hmetric : MetricFromKernel K readout) (f : X → X)
    (hK : ∀ x y, K (f x) (f y) = K x y) (hsurj : Function.Surjective f) (d : ℝ) :
    MeasurePreserving f (Measure.hausdorffMeasure d) (Measure.hausdorffMeasure d) := by
  have hi := isometry_of_exact_kernel K K readout hmetric hmetric f hK
  refine ⟨hi.continuous.measurable, ?_⟩
  rw [hi.map_hausdorffMeasure (Or.inr hsurj), hsurj.range_eq, Measure.restrict_univ]

/-- A weight is read from the SAME kernel diagonal, so its invariance is
proved from exact kernel return rather than supplied independently.
The fixed d and rho describe a measure prescription, not a selected dimension. -/
-- Review role: SUPPORT | KernelGeometryMeasure.weighted_measurePreserving_of_exact_kernel
theorem weighted_measurePreserving_of_exact_kernel
    (K : X → X → V) (readout : V → V → V → V → ℝ)
    (hmetric : MetricFromKernel K readout) (f : X → X)
    (hK : ∀ x y, K (f x) (f y) = K x y) (hsurj : Function.Surjective f)
    (d : ℝ) (ρ : V → ℝ≥0∞) (hweight : Measurable (fun x => ρ (K x x))) :
    MeasurePreserving f
      ((Measure.hausdorffMeasure d).withDensity (fun x => ρ (K x x)))
      ((Measure.hausdorffMeasure d).withDensity (fun x => ρ (K x x))) :=
  measurePreserving_withDensity_of_invariant
    (measurePreserving_of_exact_kernel K readout hmetric f hK hsurj d)
    hweight (fun x => congrArg ρ (hK x x))

end ExactGeometry

section ActualRecursion

variable {Kernel E V : Type*} [Zero Kernel] [NormedAddCommGroup E]
    (P : ClosureProposal Kernel E) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)

/-- The admitted-map iteration is precisely the existing whole-state orbit. -/
-- Review role: SUPPORT | KernelGeometryMeasure.admitted_iterate_val
theorem admitted_iterate_val (n : ℕ) (s : {s : E // D.admitted s}) :
    (((admittedReturn P D B)^[n]) s).val = RecursiveResponse.orbit P n s.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', RecursiveResponse.orbit,
      Function.iterate_succ_apply']
    change P.successor (((admittedReturn P D B)^[n]) s).val = _
    rw [ih]
    rfl

/-- Reproduction preserves every pair of admitted evaluations at every
actual iterate. No fresh map or orbit is selected at later returns. -/
-- Review role: SUPPORT | KernelGeometryMeasure.admitted_kernel_iterate
theorem admitted_kernel_iterate
    (K : {s : E // D.admitted s} → {s : E // D.admitted s} → V)
    (hK : ∀ x y, K (admittedReturn P D B x) (admittedReturn P D B y) = K x y)
    (n : ℕ) (x y : {s : E // D.admitted s}) :
    K (((admittedReturn P D B)^[n]) x) (((admittedReturn P D B)^[n]) y) = K x y := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply', hK] using ih

variable [MeasurableSpace E] [BorelSpace E]

/-- Joint metric and measure preservation on the EXISTING admitted domain.
Predecessors supply onto-ness; neither isometry nor measure preservation is
an input. The admitted subset need not be open or complete. -/
-- Review role: BRIDGE | KernelGeometryMeasure.admitted_recursive_metric_measure
theorem admitted_recursive_metric_measure
    (K : {s : E // D.admitted s} → {s : E // D.admitted s} → V)
    (readout : V → V → V → V → ℝ) (hmetric : MetricFromKernel K readout)
    (hK : ∀ x y, K (admittedReturn P D B x) (admittedReturn P D B y) = K x y)
    (d : ℝ) (ρ : V → ℝ≥0∞) (hweight : Measurable (fun x => ρ (K x x))) (n : ℕ) :
    Isometry ((admittedReturn P D B)^[n]) ∧
      MeasurePreserving ((admittedReturn P D B)^[n])
        ((Measure.hausdorffMeasure d).withDensity (fun x => ρ (K x x)))
        ((Measure.hausdorffMeasure d).withDensity (fun x => ρ (K x x))) := by
  have hk := admitted_kernel_iterate P D B K hK n
  have hs := (admittedReturn_surjective P D B).iterate n
  exact ⟨isometry_of_exact_kernel K K readout hmetric hmetric _ hk,
    weighted_measurePreserving_of_exact_kernel K readout hmetric _ hk hs d ρ hweight⟩

end ActualRecursion

section MaintainedRealization

variable {Kernel E H : Type*} [Zero Kernel] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ClosureProposal Kernel E) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    [RKHS ℂ H {s : E // D.admitted s} ℂ]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The existing section/action identification and scalar-return theorem
supply pointwise kernel preservation for the SAME maintained kernel. -/
-- Review role: BRIDGE | KernelGeometryMeasure.maintained_kernel_return
theorem maintained_kernel_return
    (R : KernelRealization P H {s : E // D.admitted s})
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (hpoint : ∀ x, R.sectionAt (admittedReturn P D B x) =
      ReturnInvariant.twoTerm Q a b (R.sectionAt x)) :
    ∀ x y, R.value (admittedReturn P D B x) (admittedReturn P D B y) = R.value x y := by
  intro x y
  simpa only [R.value_eq] using point_kernel_return_of_scalar_conclusions h _ hpoint x y

omit [MeasurableSpace E] [BorelSpace E] in
/-- The kernel comparisons determine the whole admitted-state metric.
Consequently identical evaluation sections cannot hide distinct whole states.
This is a consequence of the existing full metric readout, not a new field. -/
-- Review role: SUPPORT | KernelGeometryMeasure.state_eq_of_section_eq
theorem state_eq_of_section_eq
    (R : KernelRealization P H {s : E // D.admitted s})
    (readout : ℂ → ℂ → ℂ → ℂ → ℝ) (hmetric : MetricFromKernel R.value readout)
    {x y : {s : E // D.admitted s}} (hxy : R.sectionAt x = R.sectionAt y) : x = y := by
  apply dist_eq_zero.mp
  calc
    dist x y = dist y y := by
      rw [hmetric x y, hmetric y y]
      simp only [← R.section_inner, hxy]
    _ = 0 := dist_self y

/-- Carry the kernel, exact pair output, all evaluated comparisons, metric
and the fixed weighted measure through one and the SAME recursive history.
The scalar and section formulas are consumed from the existing bridge;
the measure-preservation conclusion is new and is not a supplied premise. -/
-- Review role: BRIDGE | KernelGeometryMeasure.recursive_maintained_geometry
theorem recursive_maintained_geometry
    (C : KernelCarriage P) (R : KernelRealization P H {s : E // D.admitted s})
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (hpoint : ∀ x, R.sectionAt (admittedReturn P D B x) =
      ReturnInvariant.twoTerm Q a b (R.sectionAt x))
    (readout : ℂ → ℂ → ℂ → ℂ → ℝ) (hmetric : MetricFromKernel R.value readout)
    (d : ℝ) (ρ : ℂ → ℝ≥0∞) (hweight : Measurable (fun x => ρ (R.value x x)))
    (n : ℕ) :
    (∀ s : {s : E // D.admitted s},
      C.kernelIn (RecursiveResponse.orbit P n s.val) = P.kernel ∧
      P.action (RecursiveResponse.orbit P n s.val) =
        some (P.kernel, RecursiveResponse.orbit P (n + 1) s.val)) ∧
    (∀ x y, R.value (((admittedReturn P D B)^[n]) x)
      (((admittedReturn P D B)^[n]) y) = R.value x y) ∧
    Isometry ((admittedReturn P D B)^[n]) ∧
    MeasurePreserving ((admittedReturn P D B)^[n])
      ((Measure.hausdorffMeasure d).withDensity (fun x => ρ (R.value x x)))
      ((Measure.hausdorffMeasure d).withDensity (fun x => ρ (R.value x x))) := by
  have hk := maintained_kernel_return P D B R h hpoint
  exact ⟨fun s => ⟨C.orbit_kernelIn D B s.property n,
      RecursiveResponse.orbit_output P D B s.property n⟩,
    admitted_kernel_iterate P D B R.value hk n,
    admitted_recursive_metric_measure P D B R.value readout hmetric hk d ρ hweight n⟩

end MaintainedRealization

section ExactNormalization

variable {X : Type*} [MeasurableSpace X]

/-- Once the SAME realized measure has been proved preserved, the existing
nonprojective theorem rules out repairing a scaled return on its transported
measure. Reproduction/integrability themselves remain explicit. -/
-- Review role: BRIDGE | KernelGeometryMeasure.scale_eq_one_after_measure_transport
theorem scale_eq_one_after_measure_transport
    {f : X → X} {μ : Measure X} (hf : MeasurePreserving f μ μ)
    (K : X → X → ℂ) (hK : FixedMeasure.ReproducesWith μ K)
    (hne : ∃ z w, K z w ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (hscaled : FixedMeasure.ReproducesWith (Measure.map f μ) (fun z w => c * K z w)) :
    c = 1 := by
  rw [hf.map_eq] at hscaled
  exact FixedMeasure.scale_eq_one_of_same_measure μ K hK hne c hc hscaled

end ExactNormalization
end Drk.FPL.KernelGeometryMeasure
