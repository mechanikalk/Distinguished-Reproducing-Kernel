import Drk.Papers.NoFreeParameters.OctonionicCubicEndpointFiniteObstruction

/-! The obstruction uses the real Gram of full octonionic sections, rather
than scalar convolution of real parts. Sampling labels are unrestricted. -/
noncomputable section
open MeasureTheory
open Drk.FPL.OctonionicBoundaryObstruction
open Drk.FPL.OctonionicCubicEndpoint
open Drk.FPL.OctonionicCubicEndpointFiniteObstruction
open scoped BigOperators

-- The SAME packet cancels its constant and first-coordinate contributions.
example : (∑ a : Packet, coefficient a) = 0 ∧
    (∑ a : Packet, coefficient a • probe a) = 0 := by
  constructor
  · norm_num [coefficient, Fintype.sum_option]
  · simp [coefficient, probe, Fintype.sum_option, Fintype.sum_prod_type,
      marker, signRadius]
    apply Finset.sum_eq_zero
    intro a _
    rw [← add_smul]
    norm_num

-- Opposite and transverse labels have different exact pair values.
-- The negative packet therefore retains the off-diagonal data.
example :
    (kernel (probe (some (0, true))) (probe (some (0, false)))).1 = 64/125 ∧
    (kernel (probe (some (0, true))) (probe (some (1, true)))).1 = 256/289 := by
  constructor <;> norm_num [signed_axis_pair]

-- Only reproduction at strictly interior source labels is necessary.
-- The arbitrary sampling map is NOT constrained to the ball or its boundary.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (hInt : ∀ p q : Horizontal, normSq p < 1 → normSq q < 1 →
      Integrable (fun x => octMul (kernel p (label x)) (kernel (label x) q)) μ)
    (hrep : ∀ p q : Horizontal, normSq p < 1 → normSq q < 1 →
      (∫ x, octMul (kernel p (label x)) (kernel (label x) q) ∂μ) = kernel p q) : False := by
  apply no_positive_reproducing_measure μ label
  · intro a b
    exact hInt (probe a) (probe b) (probes_inside a) (probes_inside b)
  · intro a b
    exact hrep (probe a) (probe b) (probes_inside a) (probes_inside b)

#print axioms signed_axis_pair
#print axioms probes_inside
#print axioms negative_energy
#print axioms no_gram_realization
#print axioms no_positive_reproducing_measure
