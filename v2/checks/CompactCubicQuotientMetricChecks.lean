import Drk.Papers.NoFreeParameters.CompactCubicQuotientMetric

noncomputable section
open Drk.FPL.CompactCubicQuotientMetric Drk.FPL.CompactCubicSections
open Drk.FPL.CompactCubicEvaluationFiber Drk.FPL.KernelJetCarrier
open scoped InnerProductSpace

-- The full feature pairing evaluates the literal original compact kernel.
-- Orthogonal axis labels have comparison 1, not an arbitrary renormalization.
example : inner ℂ (feature (kernelCoefficients ![1, 0]))
    (feature (kernelCoefficients ![0, 1])) = 1 := by
  rw [feature_kernel_gram]
  norm_num [kernel, overlap, Fin.sum_univ_two]

-- The weights really are the multinomial kernel weights. The linear monomial
-- has energy 1/3 while the constant monomial has energy 1.
example : coefficientEnergy (Pi.single 1 1) = 1 / 3 ∧
    coefficientEnergy (Pi.single 0 1) = 1 := by
  have h (i : Fin 10) : coefficientEnergy (Pi.single i 1) = 1 / (weights i).re := by
    classical
    rw [coefficientEnergy_formula, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  constructor <;> rw [h] <;> norm_num [weights]

-- The actual origin kernel section is the minimizing section for value 1.
example : synthesis (kernelCoefficients (0 : Vec)) 0 = 1 ∧
    coefficientEnergy (kernelCoefficients (0 : Vec)) = 1 := by
  have h := scaled_kernel_attains (0 : Vec) 1
  simpa [diagonal, quotientEnergy] using h

-- This is an attained minimum over every actual section, not merely a
-- norm assigned to a previously chosen two-dimensional value space.
example (a : ℂ) : ∃ f : sectionSpace, evaluation 0 f = a ∧
    coefficientEnergy (coordinateEquiv.symm f) = Complex.normSq a ∧
    ∀ g : sectionSpace, evaluation 0 g = a →
      Complex.normSq a ≤ coefficientEnergy (coordinateEquiv.symm g) := by
  simpa [quotientEnergy, diagonal] using section_quotient_minimum (0 : Vec) a

-- The second chart's origin is evaluated independently by the homogeneous
-- Z1^3 coefficient; it has the same calculated minimum metric formula.
example (a : ℂ) : ∃ f : sectionSpace, secondEvaluation 0 f = a ∧
    coefficientEnergy (coordinateEquiv.symm f) = Complex.normSq a ∧
    ∀ g : sectionSpace, secondEvaluation 0 g = a →
      Complex.normSq a ≤ coefficientEnergy (coordinateEquiv.symm g) := by
  simpa [quotientEnergy, diagonal] using second_section_quotient_minimum 0 a

-- Away from the unit circle the raw multiplier changes ordinary scalar
-- norms, but it preserves the kernel-induced evaluation quotient metric.
example : chartTransition 2 (by norm_num) 1 = 8 ∧
    quotientEnergy ![2, 0] 8 = 64 / 125 ∧
    quotientEnergy ![(2 : ℂ)⁻¹, 0] 1 = 64 / 125 := by
  norm_num [chartTransition_apply, quotientEnergy, diagonal, Complex.normSq_apply]

-- Unit metric coordinates remove radial size and retain phase: a positive
-- radial chart change has unit factor, and the quarter phase has cubic -i.
example : unitTransition 2 = 1 ∧ unitTransition Complex.I = -Complex.I := by
  norm_num [unitTransition, pow_succ]

-- The exact cubic phase survives metric normalization on the entire equator.
example (t : ℝ) : unitTransition (Complex.exp ((t : ℂ) * Complex.I)) =
    Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) := unitTransition_circle t

-- The isometry law retains the denominator produced by the SAME preserving
-- homogeneous matrix; no independent scalar correction is given.
example (g : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)
    (hg : Drk.FPL.ProjectiveKernelTransport.PreservesForm true g) (z : Vec)
    (hz : Drk.FPL.ProjectiveKernelTransport.denominator g z ≠ 0) (a : ℂ) :
    quotientEnergy z ((Drk.FPL.ProjectiveKernelTransport.denominator g z) ^ 3 * a) =
      quotientEnergy (Drk.FPL.ProjectiveKernelTransport.projective g z) a :=
  projective_quotient_isometry g hg z hz a

#print axioms coefficientEnergy_formula
#print axioms feature_reproducing
#print axioms feature_kernel_gram
#print axioms kernel_diagonal
#print axioms evaluation_energy_lower_bound
#print axioms scaled_kernel_attains
#print axioms section_quotient_minimum
#print axioms second_section_quotient_minimum
#print axioms chart_diagonal
#print axioms chart_quotient_isometry
#print axioms projective_quotient_isometry
#print axioms normalized_chart_transition
#print axioms unitTransition_norm
#print axioms unitTransition_circle
