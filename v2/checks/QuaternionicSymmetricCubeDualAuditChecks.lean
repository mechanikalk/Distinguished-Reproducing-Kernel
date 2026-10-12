import Drk.Papers.NoFreeParameters.QuaternionicSymmetricCubeDualAudit
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Same-representation checks for the compact cubic and its proposed full
quaternionic inverse partner. A fixed value-vector Gram test does not require
that its line be invariant under the matrix-valued kernel or transports. -/

noncomputable section
open Quaternion
open Drk.FPL QuaternionicSymmetricCubeDualAudit QuaternionicGeneratorContraction

-- The matrix convention retains quaternionic multiplication order.
example : fundamental jUnit * fundamental iUnit = fundamental (-kUnit) := by
  rw [← fundamental_mul]
  congr 1
  apply Quaternion.ext <;> norm_num [iUnit, jUnit, kUnit]

-- A highest-coordinate readout need not be a unit-modulus scalar action:
-- j moves the highest vector. No invariant phase line is claimed.
example : cubicCoefficient (fundamental iUnit) = -Complex.I ∧
    cubicCoefficient (fundamental jUnit) = 0 := by
  simp only [cubic_coefficient]
  constructor <;> apply Complex.ext <;> norm_num [fundamental, iUnit, jUnit, pow_succ]

-- Every actual inverse used by the finite test has a nonzero denominator.
example (a b : Fin 9) : (1 : ℍ) - probe a * star (probe b) ≠ 0 := by
  intro h
  have hp : probe a * star (probe b) = 1 := (sub_eq_zero.mp h).symm
  have hn := congrArg Quaternion.normSq hp
  simp only [map_mul, Quaternion.normSq_star, map_one] at hn
  have hmul := mul_nonneg (Quaternion.normSq_nonneg (a := probe a))
    (le_of_lt (sub_pos.mpr (probes_inside b)))
  nlinarith [probes_inside a]

-- Compact corners agree with canonical C², but the full-H inverse couples
-- the off-diagonal quaternionic coordinate and is a different noncompact kernel.
example :
    readout true (probe 1) (probe 5) = 1 ∧
    readout false (probe 1) (probe 5) = (4096 / 4913 : ℂ) ∧
    KernelJetCarrier.kernel false 3 (complexCoordinates (probe 1))
      (complexCoordinates (probe 5)) = 1 := by
  have h1 : probe 1 = (⟨1 / 2, 0, 0, 0⟩ : ℍ) := rfl
  have h5 : probe 5 = (⟨0, 0, 1 / 2, 0⟩ : ℍ) := by
    change (1 / 2 : ℝ) • jUnit = _
    apply Quaternion.ext <;> norm_num [jUnit]
  rw [h1, h5]
  simp only [readout, cubic_coefficient]
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    norm_num [fundamental, Quaternion.inv_def,
    Quaternion.normSq_def', Complex.normSq_apply, complexCoordinates, KernelJetCarrier.kernel,
    KernelJetCarrier.overlap, Fin.sum_univ_two, pow_succ]

-- The origin row is normalized on both branches, including in the failed one.
example (q : ℍ) : readout true q 0 = 1 ∧ readout false q 0 = 1 := by
  constructor <;> rw [readout, cubic_coefficient] <;> apply Complex.ext <;>
    norm_num [fundamental, pow_succ]

-- Whole operator-valued evaluation positivity fails through ONE fixed value
-- vector, with arbitrary real value-space dimension and no scalar category.
example {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (E : Fin 9 → H →L[ℝ] V) (c : V)
    (hentry : ∀ a b, inner ℝ c (E a ((E b).adjoint c)) =
      (readout false (probe a) (probe b)).re) : False := by
  apply no_noncompact_gram (fun a => (E a).adjoint c)
  intro a b
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact hentry a b

#print axioms fundamental_mul
#print axioms fundamental_star
#print axioms cubic_coefficient
#print axioms compact_readout_eq_canonical
#print axioms probes_inside
#print axioms compact_energy
#print axioms noncompact_energy
#print axioms no_noncompact_gram
