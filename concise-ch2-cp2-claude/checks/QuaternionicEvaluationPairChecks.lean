import Drk.Papers.NoFreeParameters.QuaternionicEvaluationPair

/-! Concrete real-adjoint tests, retaining all quaternionic coefficient
directions. These are a degree-one evaluation model and do not assert
reproductive closure, the cubic kernel, or H/O admission. -/

noncomputable section
open Drk.FPL Quaternion QuaternionicEvaluationPair QuaternionicGeneratorContraction
open CanonicalKernelPairMetric QuaternionicInverterSquare
open scoped RealInnerProductSpace

-- The two actual probes have different quaternionic contractions, even
-- though their squared norms agree. No imaginary component is discarded.
example :
    evaluation (scalarSlice inputProbe)
      ((evaluation (scalarSlice realProbe)).adjoint 1) = 1 + (1 / 4 : ℝ) • iUnit ∧
    evaluation (scalarSlice rootProbe)
      ((evaluation (scalarSlice realProbe)).adjoint 1) = 1 - (1 / 4 : ℝ) • kUnit := by
  constructor <;> rw [evaluation_contraction] <;> apply Quaternion.ext <;>
    norm_num [scalarSlice, inputProbe, realProbe, rootProbe, iUnit, kUnit,
      Complex.div_re, Complex.div_im]

-- The local diagonal acts on every quaternionic value with the same metric.
example (v : ℍ) :
    evaluation (scalarSlice inputProbe)
      ((evaluation (scalarSlice inputProbe)).adjoint v) = (5 / 4 : ℝ) • v := by
  rw [evaluation_diagonal]
  congr 1
  norm_num [scalarSlice, inputProbe, Quaternion.normSq_def', Complex.div_re,
    Complex.div_im]

-- The four-dimensional quotient follows from surjective evaluation on
-- the actual coefficient carrier, including at the normalized origin.
example : Module.finrank ℝ (Carrier ⧸ (evaluation 0).ker) = 4 :=
  evaluation_fiber_finrank 0

-- Both sides use the SAME real isometry induced by the inverter root.
example (q : ℍ) (v : Carrier) :
    ‖evaluation (rootValue q) (rootCarrier v)‖ = ‖evaluation q v‖ ∧
    (evaluation q v = 0 ↔ evaluation (rootValue q) (rootCarrier v) = 0) := by
  refine ⟨?_, root_zero_fiber q v⟩
  rw [root_evaluation, rootValue.norm_map]

-- Noncommuting labels and nonreal coefficients enter one genuine positive
-- finite Gram contraction. This is not a test limited to real coefficients.
example :
    (∑ i : Fin 2, ∑ j : Fin 2, inner ℝ (![jUnit, kUnit] i)
      ((1 + ![iUnit, jUnit] i * star (![iUnit, jUnit] j)) *
        ![jUnit, kUnit] j)) = 4 := by
  norm_num [Fin.sum_univ_two, Quaternion.inner_def, iUnit, jUnit, kUnit]

#print axioms evaluation_adjoint
#print axioms evaluation_contraction
#print axioms evaluation_diagonal
#print axioms evaluation_surjective
#print axioms evaluation_fiber_finrank
#print axioms finite_gram_identity
#print axioms finite_gram_nonnegative
#print axioms root_evaluation
#print axioms root_zero_fiber
