import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Drk.Papers.DistinguishedReproducingKernel.Analytic

/-!
The literal REAL homogeneous cubic kernel cannot reproduce by evaluating
point-section products with one linear functional, even through regularized
limits. Four evaluation vectors suffice. Sampling labels are unrestricted,
and no uncut integral or limiting measure is required. Ordinary point-integral
convolution is also excluded. The defect is a repeated real monomial, not an
assumed primitive-response requirement.

This concerns the cubic kernel itself. It does not exclude real RKHS kernels
of other degrees, nor establish that every real DRK candidate has this kernel.
Homogeneous expressions are section representatives; no scalar descent to
real projective points is asserted.
-/

noncomputable section
namespace Drk.FPL.RealHomogeneousCubicObstruction

open MeasureTheory
open Filter Topology
open scoped BigOperators

-- Review role: SUPPORT | RealHomogeneousCubicObstruction.kernel
def kernel (x y : Fin 2 → ℝ) : ℝ := (x 0 * y 0 + x 1 * y 1) ^ 3

-- Review role: SUPPORT | RealHomogeneousCubicObstruction.probe
def probe : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

private def row : Fin 9 → Fin 4 := ![2, 3, 1, 2, 2, 3, 0, 0, 0]
private def col : Fin 9 → Fin 4 := ![2, 3, 1, 3, 1, 1, 2, 3, 0]
private def weight : Fin 9 → ℝ := ![1, 1, 4, -2, -4, 4, -6, -6, 12]

/-- The two real products x₀³(x₀x₁²) and (x₀²x₁)² coincide. Expressing
both through the four cubic sections produces this exact finite identity. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.section_product_identity
theorem section_product_identity (z : Fin 2 → ℝ) :
    ∑ k : Fin 9, weight k * (kernel (probe (row k)) z *
      kernel z (probe (col k))) = 0 := by
  norm_num [Fin.sum_univ_succ, row, col, weight, probe, kernel,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  ring

/-- Replacing those same products by their purported reproductions gives
12, contradicting the pointwise identity before any limiting operation. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.reproduced_product_defect
theorem reproduced_product_defect :
    ∑ k : Fin 9, weight k * kernel (probe (row k)) (probe (col k)) = 12 := by
  norm_num [Fin.sum_univ_succ, row, col, weight, probe, kernel,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- The obstruction is already present for a common linear sampling rule.
No positive measure, integrability or continuity of this rule is needed. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.linear_sampling_zero
theorem linear_sampling_zero {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (label : Ω → Fin 2 → ℝ) :
    ∑ k : Fin 9, weight k * L (fun z => kernel (probe (row k)) (label z) *
      kernel (label z) (probe (col k))) = 0 := by
  have heq : (∑ k : Fin 9, weight k • (fun z =>
      kernel (probe (row k)) (label z) * kernel (label z) (probe (col k)))) = 0 := by
    funext z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      section_product_identity (label z)
  have h := congrArg L heq
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using h

/-- Common linear regularizations cannot converge to the required returned
values. Cutoffs, signed weights and common scalar normalizations can all be
absorbed into L. There need not be any limiting measure or uncut integral. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.no_linear_reproduction_limits
theorem no_linear_reproduction_limits {Ω I : Type*} (l : Filter I) [NeBot l]
    (L : I → (Ω → ℝ) →ₗ[ℝ] ℝ) (label : I → Ω → Fin 2 → ℝ)
    (hlim : ∀ a b : Fin 4, Tendsto (fun j => L j (fun z =>
      kernel (probe a) (label j z) * kernel (label j z) (probe b))) l
        (𝓝 (kernel (probe a) (probe b)))) : False := by
  have hsum := tendsto_finset_sum Finset.univ (fun k _ =>
    (hlim (row k) (col k)).const_mul (weight k))
  have hz : (fun j => ∑ k : Fin 9, weight k * L j (fun z =>
      kernel (probe (row k)) (label j z) * kernel (label j z) (probe (col k)))) =
      (fun _ => (0 : ℝ)) := by
    funext j
    exact linear_sampling_zero (L j) (label j)
  rw [hz, reproduced_product_defect] at hsum
  have h : (0 : ℝ) = 12 := tendsto_nhds_unique tendsto_const_nhds hsum
  norm_num at h

/-- No point-sampling measure reproduces the same real homogeneous cubic.
Only products at four fixed probes are required to be integrable. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.no_reproducing_measure
theorem no_reproducing_measure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 2 → ℝ)
    (hint : ∀ a b : Fin 4,
      Integrable (fun z => kernel (probe a) (label z) * kernel (label z) (probe b)) μ)
    (hrep : ∀ a b : Fin 4,
      (∫ z, kernel (probe a) (label z) * kernel (label z) (probe b) ∂μ) =
        kernel (probe a) (probe b)) : False := by
  have hzero : (∫ z, ∑ k : Fin 9, weight k *
      (kernel (probe (row k)) (label z) * kernel (label z) (probe (col k))) ∂μ) = 0 := by
    simp only [section_product_identity, integral_zero]
  rw [integral_finset_sum Finset.univ (fun k _ =>
    (hint (row k) (col k)).const_mul (weight k))] at hzero
  simp_rw [integral_const_mul, hrep] at hzero
  rw [reproduced_product_defect] at hzero
  norm_num at hzero

/-- Stage-varying cutoff measures and arbitrary real common normalizations
cannot repair the defect. Each stage needs integrability only for the
displayed products. No limiting measure or globally linear total integral
is assumed. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.no_regularized_integral_reproduction_limits
theorem no_regularized_integral_reproduction_limits
    {Ω I : Type*} [MeasurableSpace Ω] (l : Filter I) [NeBot l]
    (μ : I → Measure Ω) (c : I → ℝ) (label : I → Ω → Fin 2 → ℝ)
    (hint : ∀ j (a b : Fin 4), Integrable (fun z =>
      kernel (probe a) (label j z) * kernel (label j z) (probe b)) (μ j))
    (hlim : ∀ a b : Fin 4, Tendsto (fun j => c j * ∫ z,
      kernel (probe a) (label j z) * kernel (label j z) (probe b) ∂μ j) l
        (𝓝 (kernel (probe a) (probe b)))) : False := by
  have hstage (j : I) : (∑ k : Fin 9, weight k * (c j * ∫ z,
      kernel (probe (row k)) (label j z) * kernel (label j z) (probe (col k)) ∂μ j)) = 0 := by
    have hzero : (∫ z, ∑ k : Fin 9, weight k *
        (kernel (probe (row k)) (label j z) *
          kernel (label j z) (probe (col k))) ∂μ j) = 0 := by
      simp only [section_product_identity, integral_zero]
    rw [integral_finset_sum Finset.univ (fun k _ =>
      (hint j (row k) (col k)).const_mul (weight k))] at hzero
    simp_rw [integral_const_mul] at hzero
    calc
      _ = c j * ∑ k : Fin 9, weight k * (∫ z,
          kernel (probe (row k)) (label j z) *
            kernel (label j z) (probe (col k)) ∂μ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [hzero, mul_zero]
  have hsum := tendsto_finset_sum Finset.univ (fun k _ =>
    (hlim (row k) (col k)).const_mul (weight k))
  have hz : (fun j => ∑ k : Fin 9, weight k * (c j * ∫ z,
      kernel (probe (row k)) (label j z) * kernel (label j z) (probe (col k)) ∂μ j)) =
      (fun _ => (0 : ℝ)) := funext hstage
  rw [hz, reproduced_product_defect] at hsum
  have h : (0 : ℝ) = 12 := tendsto_nhds_unique tendsto_const_nhds hsum
  norm_num at h

section Ambient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Review role: SUPPORT | RealHomogeneousCubicObstruction.ambientKernel
def ambientKernel (x y : ι → ℝ) : ℝ := (∑ k, x k * y k) ^ 3

-- Review role: SUPPORT | RealHomogeneousCubicObstruction.coordinateProbe
def coordinateProbe (i j : ι) (a : Fin 4) : ι → ℝ :=
  Pi.single i (probe a 0) + Pi.single j (probe a 1)

private theorem coordinateProbe_left (i j : ι) (a : Fin 4) (y : ι → ℝ) :
    ambientKernel (coordinateProbe i j a) y = kernel (probe a) ![y i, y j] := by
  simp [ambientKernel, coordinateProbe, kernel, add_mul, Finset.sum_add_distrib,
    Pi.single_apply, ite_mul]

private theorem coordinateProbe_right (i j : ι) (a : Fin 4) (y : ι → ℝ) :
    ambientKernel y (coordinateProbe i j a) = kernel ![y i, y j] (probe a) := by
  simp [ambientKernel, coordinateProbe, kernel, mul_add, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite]

omit [Fintype ι] in
private theorem coordinateProbe_eval (i j : ι) (hij : i ≠ j) (a : Fin 4) :
    ![coordinateProbe i j a i, coordinateProbe i j a j] = probe a := by
  ext k
  fin_cases k <;> simp [coordinateProbe, hij, hij.symm]

/-- The same defect occurs in every real carrier containing two distinct
coordinates. Sampling labels may use all the other coordinates freely. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.no_ambient_reproducing_measure
theorem no_ambient_reproducing_measure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → ι → ℝ)
    (i j : ι) (hij : i ≠ j)
    (hint : ∀ a b : Fin 4,
      Integrable (fun z => ambientKernel (coordinateProbe i j a) (label z) *
        ambientKernel (label z) (coordinateProbe i j b)) μ)
    (hrep : ∀ a b : Fin 4,
      (∫ z, ambientKernel (coordinateProbe i j a) (label z) *
        ambientKernel (label z) (coordinateProbe i j b) ∂μ) =
        ambientKernel (coordinateProbe i j a) (coordinateProbe i j b)) : False := by
  apply no_reproducing_measure μ (fun z => ![label z i, label z j])
  · intro a b
    simpa only [coordinateProbe_left, coordinateProbe_right] using hint a b
  · intro a b
    simpa only [coordinateProbe_left, coordinateProbe_right, coordinateProbe_eval i j hij]
      using hrep a b

/-- The regularized obstruction also applies to any larger finite real
carrier: two coordinates suffice, and all sampling labels remain free. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.no_ambient_linear_reproduction_limits
theorem no_ambient_linear_reproduction_limits {Ω I : Type*}
    (l : Filter I) [NeBot l] (L : I → (Ω → ℝ) →ₗ[ℝ] ℝ)
    (label : I → Ω → ι → ℝ) (i j : ι) (hij : i ≠ j)
    (hlim : ∀ a b : Fin 4, Tendsto (fun k => L k (fun z =>
      ambientKernel (coordinateProbe i j a) (label k z) *
        ambientKernel (label k z) (coordinateProbe i j b))) l
      (𝓝 (ambientKernel (coordinateProbe i j a) (coordinateProbe i j b)))) : False := by
  apply no_linear_reproduction_limits l L (fun k z => ![label k z i, label k z j])
  intro a b
  simpa only [coordinateProbe_left, coordinateProbe_right, coordinateProbe_eval i j hij]
    using hlim a b

end Ambient

section Presentations

open Drk.DRK

variable {ι Ω S I : Type*} [Fintype ι] [DecidableEq ι]

/-- Generate finite readouts by applying the same linear evaluation to the
point-section products. The presentation family and successor fields are
retained. This definition does not claim every allowed family has this form. -/
-- Review role: SUPPORT | RealHomogeneousCubicObstruction.evaluationPresentations
def evaluationPresentations
    (A : Analytic.Presentations S (((Ω → ℝ) →ₗ[ℝ] ℝ) × (Ω → ι → ℝ) × S) I) :
    Analytic.Presentations S (((ι → ℝ) → (ι → ℝ) → ℝ) × S) I where
  presentation := A.presentation
  nonempty := A.nonempty
  value s p j := ((fun x y => (A.value s p j).1 (fun z =>
    ambientKernel x ((A.value s p j).2.1 z) *
      ambientKernel ((A.value s p j).2.1 z) y)), (A.value s p j).2.2)

/-- Realizes supplies the pointwise limits of these actual finite readouts;
their calculated relation prevents a literal cubic output in any dimension
with two coordinates. No separate stage-identity premise is needed. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.no_literal_output
theorem no_literal_output [TopologicalSpace S]
    (P : ClosureProposal ((ι → ℝ) → (ι → ℝ) → ℝ) S)
    (A : Analytic.Presentations S (((Ω → ℝ) →ₗ[ℝ] ℝ) × (Ω → ι → ℝ) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    (i j : ι) (hij : i ≠ j) (s t : S) : P.action s ≠ some (ambientKernel, t) := by
  intro hout
  obtain ⟨p⟩ := A.nonempty s
  apply no_ambient_linear_reproduction_limits l
    (fun k => (A.value s p k).1) (fun k => (A.value s p k).2.1) i j hij
  intro a b
  have hv := ((hreal s (ambientKernel, t)).mp hout) p
  have hf := (continuous_fst.tendsto (ambientKernel, t)).comp hv
  exact ((continuous_apply (coordinateProbe i j b)).tendsto _).comp
    (((continuous_apply (coordinateProbe i j a)).tendsto _).comp hf)

/-- Admission supplies an exact predecessor output. Hence these realized
linear product presentations cannot carry the literal homogeneous cubic. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.admitted_kernel_ne_literal
theorem admitted_kernel_ne_literal [TopologicalSpace S]
    (P : ClosureProposal ((ι → ℝ) → (ι → ℝ) → ℝ) S) (D : P.AdmittedDomain)
    (A : Analytic.Presentations S (((Ω → ℝ) →ₗ[ℝ] ℝ) × (Ω → ι → ℝ) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    (i j : ι) (hij : i ≠ j) {s : S} (hs : D.admitted s) :
    P.kernel ≠ ambientKernel := by
  intro hk
  obtain ⟨p, _, hout⟩ := D.prior hs
  change P.action p = some (P.kernel, s) at hout
  rw [hk] at hout
  exact no_literal_output P A l hreal i j hij p s hout

end Presentations

section Convolution

open Drk.DRK

variable {ι Ω State : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- A coordinate section detects the nonzero maintained kernel directly. -/
-- Review role: SUPPORT | RealHomogeneousCubicObstruction.ambientKernel_ne_zero
theorem ambientKernel_ne_zero (i : ι) :
    (ambientKernel : (ι → ℝ) → (ι → ℝ) → ℝ) ≠ 0 := by
  intro h
  have hi := congrFun (congrFun h (Pi.single i 1)) (Pi.single i 1)
  norm_num [ambientKernel, Pi.single_apply] at hi

/-- This action evaluates the SAME real homogeneous kernel carried by the
input. The remaining state update is unrestricted. The coordinate i is used
only to prove that the fixed maintained kernel is nonzero. -/
-- Review role: BRIDGE | RealHomogeneousCubicObstruction.proposal
def proposal (i : ι) (μ : Measure Ω) (label : Ω → ι → ℝ)
    (kernelIn : State → (ι → ℝ) → (ι → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State) :
    ClosureProposal ((ι → ℝ) → (ι → ℝ) → ℝ) State :=
  CarriedKernelConvolution.proposal ambientKernel (ambientKernel_ne_zero i)
    μ label (fun a b => a * b) kernelIn extra next

variable (i j : ι) (hij : i ≠ j) (μ : Measure Ω) (label : Ω → ι → ℝ)
    (kernelIn : State → (ι → ℝ) → (ι → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)

include hij

/-- The actual admitted transition supplies the integral premises of the
four-probe contradiction; no response or exhaustion premise is needed. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.no_transition
theorem no_transition (D : (proposal i μ label kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    ambientKernel (ambientKernel_ne_zero i) μ label (fun a b => a * b)
    kernelIn extra next D h
  apply no_ambient_reproducing_measure μ label i j hij
  · intro a b
    exact hi (coordinateProbe i j a) (coordinateProbe i j b)
  · intro a b
    exact congrFun (congrFun hr (coordinateProbe i j a)) (coordinateProbe i j b)

/-- No branch of this same-kernel convolution construction exists on a real
carrier with two coordinates, independently of its remaining state update. -/
-- Review role: MAIN | RealHomogeneousCubicObstruction.no_branch
theorem no_branch (D : (proposal i μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition i j hij μ label kernelIn extra next D s t ht

end Convolution
end Drk.FPL.RealHomogeneousCubicObstruction
