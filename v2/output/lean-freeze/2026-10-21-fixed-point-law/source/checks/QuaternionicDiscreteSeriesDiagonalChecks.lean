-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicDiscreteSeriesDiagonal
import Drk.Papers.NoFreeParameters.QuaternionicEndpointMeasure

/-! Tests of the actual radial cocycle and its evaluation diagonal. The
interior degree condition remains explicit; no off-diagonal kernel is used. -/

noncomputable section
open Drk.FPL.QuaternionicDiscreteSeriesDiagonal

-- The identity element retains the same origin normalization at every degree.
example (l : ℕ) : bundleWeight l 0 = 1 := by
  norm_num [bundleWeight, cocycle, boost, radial]

-- Degree one is the cubic endpoint; degree three has diagonal exponent five.
example : bundleWeight 1 (Real.sqrt (1 / 2)) ^ 2 = 8 ∧
    bundleWeight 2 (Real.sqrt (1 / 2)) ^ 2 = 16 ∧
    bundleWeight 3 (Real.sqrt (1 / 2)) ^ 2 = 32 := by
  rw [bundleWeight_sq_half 1, bundleWeight_sq_half 2, bundleWeight_sq_half 3]
  norm_num

-- A different interior radius tests the actual denominator, not just powers of two.
example : bundleWeight 2 (3 / 5) ^ 2 = (25 / 16 : ℝ) ^ 4 := by
  rw [bundleWeight_sq 2 _ (by norm_num [radial])]
  norm_num [radial]

-- The inverse uses the negative boost parameter, with the same origin label.
example : boost (3 / 5) * boost (-(3 / 5)) = 1 ∧
    boost (3 / 5) 0 1 / boost (3 / 5) 1 1 = (3 / 5 : ℝ) := by
  constructor
  · exact (boost_inverse _ (by norm_num [radial])).1
  · exact boost_zero _ (by norm_num [radial])

-- For the displayed higher-dimensional range l≥2d, the same radial action
-- imposes p≥2d+2; no assertion about a datum's required exponent is inserted.
example (d l p : ℕ) (hl : 2 * d ≤ l)
    (h : bundleWeight l (Real.sqrt (1 / 2)) ^ 2 = (2 : ℝ) ^ p) :
    2 * d + 2 ≤ p := by
  have := diagonal_exponent l p h
  omega

example (l : ℕ) (hl : 2 ≤ l)
    (h : bundleWeight l (Real.sqrt (1 / 2)) ^ 2 = 8) : False :=
  no_cubic_interior_degree l hl h

-- The diagonal belongs to the same evaluation map transported by U.
example {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (E0 Et : H →L[ℝ] V) (U : H ≃ₗᵢ[ℝ] H)
    (htransport : ∀ f, Et (U f) = bundleWeight 3 (Real.sqrt (1 / 2)) • E0 f)
    (hzero : ∀ v, E0 (E0.adjoint v) = v) (v : V) :
    Et (Et.adjoint v) = (32 : ℝ) • v := by
  have h := evaluation_diagonal 3 (Real.sqrt (1 / 2))
    (by norm_num [radial, Real.sq_sqrt]) E0 Et U htransport hzero v
  norm_num [radial, Real.sq_sqrt] at h
  exact h

-- Within the same specified model, the cubic diagonal selects the divergent
-- radial endpoint. This does not identify arbitrary candidate section norms.
example (l : ℕ) (h : bundleWeight l (Real.sqrt (1 / 2)) ^ 2 = 8) :
    ¬ MeasureTheory.IntegrableOn
      (Drk.FPL.QuaternionicEndpointMeasure.radialDensity l) (Set.Ioo (0 : ℝ) 1) := by
  rw [degree_one_of_cubic_diagonal l h]
  exact Drk.FPL.QuaternionicEndpointMeasure.degree_one_not_integrable

#print axioms boost_inverse
#print axioms boost_zero
#print axioms cocycle_eq_sqrt
#print axioms bundleWeight_sq
#print axioms bundleWeight_sq_half
#print axioms diagonal_exponent
#print axioms degree_one_of_cubic_diagonal
#print axioms no_cubic_interior_degree
#print axioms evaluation_diagonal
