import Drk.Papers.NoFreeParameters.RealHomogeneousCubicObstruction

noncomputable section
open MeasureTheory
open Filter Topology
open scoped BigOperators
open Drk.FPL.RealHomogeneousCubicObstruction

-- The probes are actual nonzero homogeneous vectors; the mixed sections
-- carry the cubic cross terms responsible for the repeated moment.
example : kernel (probe 2) (probe 2) = 8 ∧
    kernel (probe 2) (probe 3) = 0 := by
  norm_num [kernel, probe, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]

example (z : Fin 2 → ℝ) :
    ((z 0 + z 1) ^ 3 - (z 0 - z 1) ^ 3 - 2 * z 1 ^ 3) ^ 2 =
      6 * z 0 ^ 3 * ((z 0 + z 1) ^ 3 + (z 0 - z 1) ^ 3 - 2 * z 0 ^ 3) := by
  ring

-- The full three-coordinate real homogeneous carrier is rejected without
-- restricting its sampling labels to the selected coordinate plane.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (label : Ω → Fin 3 → ℝ)
    (hint : ∀ x y : Fin 3 → ℝ,
      Integrable (fun z => ambientKernel x (label z) * ambientKernel (label z) y) μ)
    (hrep : ∀ x y : Fin 3 → ℝ,
      (∫ z, ambientKernel x (label z) * ambientKernel (label z) y ∂μ) =
        ambientKernel x y) : False := by
  exact no_ambient_reproducing_measure μ label (0 : Fin 3) 1 (by decide)
    (fun a b => hint _ _) (fun a b => hrep _ _)

-- The native carried-kernel action itself discharges both integral inputs.
example {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (label : Ω → Fin 3 → ℝ)
    (kernelIn : S → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (extra : S → Prop) (next : S → S)
    (D : (proposal (0 : Fin 3) μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch :=
  no_branch (0 : Fin 3) 1 (by decide) μ label kernelIn extra next D

-- Arbitrary signed finite quadratures and common stage normalizations cannot
-- remove the defect. No limiting measure or boundedness hypothesis occurs.
example {I Ω : Type*} [Fintype Ω] (l : Filter I) [NeBot l]
    (c : I → Ω → ℝ) (label : I → Ω → Fin 3 → ℝ)
    (hlim : ∀ a b : Fin 4, Tendsto (fun k => ∑ z : Ω,
      c k z * (ambientKernel (coordinateProbe (0 : Fin 3) 1 a) (label k z) *
        ambientKernel (label k z) (coordinateProbe (0 : Fin 3) 1 b))) l
      (𝓝 (ambientKernel (coordinateProbe (0 : Fin 3) 1 a)
        (coordinateProbe (0 : Fin 3) 1 b)))) : False := by
  let L : I → (Ω → ℝ) →ₗ[ℝ] ℝ := fun k =>
    { toFun := fun f => ∑ z, c k z * f z
      map_add' := by intro f g; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a f
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring }
  exact no_ambient_linear_reproduction_limits l L label (0 : Fin 3) 1 (by decide) hlim

-- Actual admission feeds the same generated presentation family; a separate
-- equality between the action and a convolution is unnecessary.
example {Ω S I : Type*} [TopologicalSpace S]
    (P : Drk.DRK.ClosureProposal ((Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) S)
    (D : P.AdmittedDomain)
    (A : Drk.DRK.Analytic.Presentations S
      (((Ω → ℝ) →ₗ[ℝ] ℝ) × (Ω → Fin 3 → ℝ) × S) I)
    (l : Filter I) [NeBot l]
    (hreal : Drk.DRK.Analytic.Realizes (evaluationPresentations A) l P)
    {s : S} (hs : D.admitted s) : P.kernel ≠ ambientKernel :=
  admitted_kernel_ne_literal P D A l hreal (0 : Fin 3) 1 (by decide) hs

-- Actual integrals with changing cutoff measures are covered directly,
-- including divergent and sign-changing common normalization factors.
example {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (label : ℕ → Ω → Fin 2 → ℝ)
    (hint : ∀ j (a b : Fin 4), Integrable (fun z =>
      kernel (probe a) (label j z) * kernel (label j z) (probe b)) (μ j))
    (hlim : ∀ a b : Fin 4, Tendsto (fun (j : ℕ) => ((-1 : ℝ)^j * ((j : ℝ) + 1)) * ∫ z,
      kernel (probe a) (label j z) * kernel (label j z) (probe b) ∂μ j) atTop
        (𝓝 (kernel (probe a) (probe b)))) : False :=
  no_regularized_integral_reproduction_limits atTop μ
    (fun j => (-1 : ℝ)^j * ((j : ℝ) + 1)) label hint hlim

#print axioms section_product_identity
#print axioms reproduced_product_defect
#print axioms no_reproducing_measure
#print axioms no_ambient_reproducing_measure
#print axioms ambientKernel_ne_zero
#print axioms no_transition
#print axioms no_branch
#print axioms linear_sampling_zero
#print axioms no_linear_reproduction_limits
#print axioms no_ambient_linear_reproduction_limits
#print axioms no_literal_output
#print axioms admitted_kernel_ne_literal
#print axioms no_regularized_integral_reproduction_limits
