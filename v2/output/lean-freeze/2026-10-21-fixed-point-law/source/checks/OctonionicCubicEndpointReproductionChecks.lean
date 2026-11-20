import Drk.Papers.NoFreeParameters.OctonionicCubicEndpointReproduction

/-! The checks use full eight-component values and parenthesized octonion
products. The actual two-section norm is derived before any limiting jet is
considered; scalar probability and jet norms are not extra assumptions. -/

noncomputable section
open MeasureTheory Drk.FPL
open OctonionicBoundaryObstruction OctonionicCubicEndpoint
open OctonionicCubicEndpointReproduction

-- Normalized origin-only reproduction is consistent.
example :
    Integrable (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) ∧
      (∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()) = 1 := by
  apply mass_of_origin (Measure.dirac ()) (fun _ : Unit => (0 : Horizontal))
  · simp only [kernel_zero_left, OctonionicCubicEndpoint.one_mul]
    exact integrable_const _
  · simp [kernel_zero_left, OctonionicCubicEndpoint.one_mul]

-- Totalized inversion does not make the finite difference at zero a jet.
example (a : Fin 8) (q : Horizontal) : sectionDifference a 0 q = 0 := by
  simp [sectionDifference]

-- The same finite Gram products at half radius yield 148/27, not 3.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (a : Fin 8)
    (hInt : ∀ i j : Fin 2,
      Integrable (fun x => octMul (kernel (probe a (1 / 2) i) (label x))
        (kernel (label x) (probe a (1 / 2) j))) μ)
    (hrep : ∀ i j : Fin 2,
      (∫ x, octMul (kernel (probe a (1 / 2) i) (label x))
        (kernel (label x) (probe a (1 / 2) j)) ∂μ) =
          kernel (probe a (1 / 2) i) (probe a (1 / 2) j)) :
    (∫ x, normSq (sectionDifference a (1 / 2) (label x)) ∂μ) =
      (148 / 27 : ℝ) := by
  have h := section_difference_norm_integral μ label a (1 / 2)
    (by norm_num) (by norm_num) hInt hrep
  norm_num at h
  exact h.2

-- The origin point mass fails the same positive-radius diagonal.
example (a : Fin 8) :
    (∫ _ : Unit, octMul (kernel (marker a (1 / 2)) 0)
      (kernel 0 (marker a (1 / 2))) ∂Measure.dirac ()) ≠
        kernel (marker a (1 / 2)) (marker a (1 / 2)) := by
  rw [axis_diagonal a (1 / 2) (by norm_num)]
  simp only [kernel_zero_left, kernel_zero_right, OctonionicCubicEndpoint.one_mul, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  intro h
  have hr := congrArg (fun q : Horizontal => q.1) h
  norm_num [OctonionicCubicEndpoint.one] at hr

-- The generic identity has a consistent constant-section instance.
example (t : ℝ) :
    Integrable (fun _ : Unit => normSq (t⁻¹ • (OctonionicCubicEndpoint.one - OctonionicCubicEndpoint.one))) (Measure.dirac ()) ∧
      (∫ _ : Unit, normSq (t⁻¹ • (OctonionicCubicEndpoint.one - OctonionicCubicEndpoint.one)) ∂Measure.dirac ()) = 0 := by
  have hprod : octMul (octConj OctonionicCubicEndpoint.one) OctonionicCubicEndpoint.one =
      OctonionicCubicEndpoint.one := by
    simp [conj_mul_self, normSq, OctonionicCubicEndpoint.one, gram]
  have h := two_section_norm_integral (Measure.dirac ()) (fun _ : Unit => OctonionicCubicEndpoint.one)
    OctonionicCubicEndpoint.one t (integrable_const _) (integrable_const _) (by
      simpa only [hprod] using integrable_const OctonionicCubicEndpoint.one)
    (by simp) (by simp) (by simp only [hprod]; simp)
  exact ⟨h.1, by simpa only [OctonionicCubicEndpoint.one, sub_self, mul_zero] using h.2⟩

-- A full imaginary component contributes to the real product even though
-- its individual real component is zero.
example :
    (octMul (octConj (0, ![1, 0, 0, 0, 0, 0, 0]))
      (0, ![1, 0, 0, 0, 0, 0, 0])).1 = (1 : ℝ) ∧
      ((0, ![1, 0, 0, 0, 0, 0, 0]) : Horizontal).1 ^ 2 = 0 := by
  norm_num [octMul, octConj, gram, Fin.sum_univ_succ]

#print axioms two_section_norm_integral
#print axioms mass_of_origin
#print axioms section_difference_norm_integral
