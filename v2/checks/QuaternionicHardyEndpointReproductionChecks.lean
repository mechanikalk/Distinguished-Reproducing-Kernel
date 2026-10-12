import Drk.Papers.NoFreeParameters.QuaternionicHardyEndpointReproduction

/-! The actual finite products determine the finite-difference norm. These
controls neither postulate its limiting jet norm nor replace a quaternionic
product by a product of real parts. -/

noncomputable section
open Quaternion MeasureTheory Drk.FPL
open QuaternionicHardyEndpoint QuaternionicHardyEndpointReproduction

-- A genuine normalized origin row is consistent with unit point mass.
example :
    Integrable (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) ∧
      (∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()) = 1 := by
  apply mass_of_origin (Measure.dirac ()) (fun _ : Unit => (0 : ℍ))
  · simp only [kernel_zero_left, one_mul]
    exact integrable_const _
  · simp [kernel_zero_left]

-- The zero difference is zero at t=0; the rational limit formula requires
-- the explicitly stated nonzero parameter, rather than totalized division.
example (a : Fin 4) (q : ℍ) : sectionDifference a 0 q = 0 := by
  simp [sectionDifference]

-- Exact reproduction of the same two finite labels fixes a nontrivial
-- norm value. At t=1/2 the result is 148/27, not its limiting value 3.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (a : Fin 4)
    (hInt : ∀ i j : Fin 2,
      Integrable (fun x => kernel (probe a (1 / 2) i) (label x) *
        kernel (label x) (probe a (1 / 2) j)) μ)
    (hrep : ∀ i j : Fin 2,
      (∫ x, kernel (probe a (1 / 2) i) (label x) *
        kernel (label x) (probe a (1 / 2) j) ∂μ) =
          kernel (probe a (1 / 2) i) (probe a (1 / 2) j)) :
    (∫ x, normSq (sectionDifference a (1 / 2) (label x)) ∂μ) =
      (148 / 27 : ℝ) := by
  have h := section_difference_norm_integral μ label a (1 / 2)
    (by norm_num) (by norm_num) hInt hrep
  norm_num at h
  exact h.2

-- Unit point mass reproduces the origin row but cannot reproduce the
-- same positive-radius diagonal.
example (a : Fin 4) :
    (∫ _ : Unit, kernel (marker a (1 / 2)) 0 *
      kernel 0 (marker a (1 / 2)) ∂Measure.dirac ()) ≠
        kernel (marker a (1 / 2)) (marker a (1 / 2)) := by
  rw [axis_diagonal a (1 / 2) (by norm_num)]
  simp only [kernel_zero_left, kernel_zero_right, one_mul, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  intro h
  have hr := congrArg (fun q : ℍ => q.re) h
  simp only [Quaternion.re_coe, Quaternion.re_one] at hr
  norm_num at hr

-- The generic Gram identity has a consistent constant-section instance.
example (t : ℝ) :
    Integrable (fun _ : Unit => normSq (t⁻¹ • ((1 : ℍ) - 1))) (Measure.dirac ()) ∧
      (∫ _ : Unit, normSq (t⁻¹ • ((1 : ℍ) - 1)) ∂Measure.dirac ()) = 0 := by
  have h := two_section_norm_integral (Measure.dirac ()) (fun _ : Unit => (1 : ℍ))
    1 t (integrable_const _) (integrable_const _) (by simp)
    (by simp) (by simp) (by simp)
  exact ⟨h.1, by simpa only [Quaternion.re_one, sub_self, mul_zero] using h.2⟩

-- Retaining the full product is essential even in a single imaginary
-- direction; its real-part square would lose this contribution.
example :
    (star (⟨0, 1, 0, 0⟩ : ℍ) * (⟨0, 1, 0, 0⟩ : ℍ)).re = 1 ∧
      (⟨0, 1, 0, 0⟩ : ℍ).re ^ 2 = 0 := by norm_num

#print axioms two_section_norm_integral
#print axioms mass_of_origin
#print axioms section_difference_norm_integral
