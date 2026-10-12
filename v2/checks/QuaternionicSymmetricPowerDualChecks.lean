import Drk.Papers.NoFreeParameters.QuaternionicSymmetricPowerDual
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Same-kernel controls for arbitrary degree, including the radial correction.
The obstruction is a fixed-value-vector Gram test; its line need not be preserved.
-/

noncomputable section
open Quaternion
open scoped RealInnerProductSpace
open Drk.FPL QuaternionicSymmetricPowerDual

-- Degree zero has the constant positive kernel and zero energy.
example (r : ℝ) (hr : r^2 < 1) : energy 0 0 r = 0 := by
  rw [energy_eq_scalar 0 0 r hr]
  norm_num [RadialSymmetricPowerEnergy.scalarEnergy, RadialSymmetricPowerEnergy.radial,
    RadialSymmetricPowerEnergy.phase]

-- Strictly interior variable-radius probes never invoke totalized zero inversion.
example (r : ℝ) (hr : r^2 < 1) (i j : Fin 9) :
    (1 : ℍ) - probe r i * star (probe r j) ≠ 0 := by
  intro h
  have hp : probe r i * star (probe r j) = 1 := (sub_eq_zero.mp h).symm
  have hn := congrArg Quaternion.normSq hp
  simp only [map_mul, Quaternion.normSq_star, map_one] at hn
  have hmul := mul_nonneg (Quaternion.normSq_nonneg (a := probe r i))
    (le_of_lt (sub_pos.mpr (probes_inside r hr j)))
  nlinarith [probes_inside r hr i]

-- The first symmetric power already fails in the unweighted noncompact branch.
example : energy 1 0 (1/2) = -(448/255:ℝ) := by
  rw [energy_formula 1 0 (1/2) (by norm_num)]
  norm_num [Real.rpow_neg_natCast, Complex.normSq_apply]

-- This genuinely generalizes the exact previous nine-probe cubic witness.
example : energy 3 0 (1/2) = -(56778688/16581375:ℝ) := by
  rw [energy_formula 3 0 (1/2) (by norm_num)]
  norm_num [Real.rpow_neg_natCast, Complex.normSq_apply, pow_succ]

-- Every degree with the stated radial factor retains the SAME cubic diagonal.
example (m : ℕ) : readout m (((m:ℝ)-3)/2) (⟨1/2,0,0,0⟩:ℍ)
    (⟨1/2,0,0,0⟩:ℍ) = (64/27:ℂ) := by
  rw [cubic_diagonal m _ (by norm_num [Quaternion.normSq_def'])]
  norm_num [Quaternion.normSq_def']

-- The degree-one cubic-diagonal exception is not silently excluded: this
-- fixed probe radius has positive energy for that corrected kernel.
example : energy 1 (-1) (1/2) = (1539136/975375:ℝ) := by
  rw [energy_formula 1 (-1) (1/2) (by norm_num)]
  norm_num [Real.rpow_neg_natCast, Complex.normSq_apply, pow_succ]

-- The calculated local negativity excludes corrected degree two without a
-- preselected radius or an assumed spatial complex structure on the carrier.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : {q : ℍ // normSq q < 1} → H)
    (hgram : ∀ q w, inner ℝ (v q) (v w) = (readout 2 (-1/2) q w).re) : False := by
  apply no_cubic_diagonal_gram 2 (by norm_num) v
  simpa only [Nat.cast_ofNat, show ((2:ℝ)-3)/2 = -1/2 by norm_num] using hgram

-- A full operator-valued Gram kernel must pass this same fixed-vector test,
-- regardless of the value-space dimension and without line invariance.
example {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (m : ℕ) (hm : 0 < m)
    (E : {q : ℍ // normSq q < 1} → H →L[ℝ] V) (c : V)
    (hentry : ∀ q w, inner ℝ c (E q ((E w).adjoint c)) = (readout m 0 q w).re) :
    False := by
  apply no_unweighted_gram m hm (fun q => (E q).adjoint c)
  intro q w
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact hentry q w

#print axioms highest_coefficient
#print axioms readout_diagonal
#print axioms cubic_diagonal
#print axioms energy_formula
#print axioms probes_inside
#print axioms no_gram_of_negative
#print axioms energy_eq_scalar
#print axioms exists_negative_energy
#print axioms no_radial_gram
#print axioms no_unweighted_gram
#print axioms no_cubic_diagonal_gram
