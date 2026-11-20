import Drk.Papers.NoFreeParameters.OctonionicCubicPositivity

/-! The probes live in the genuine Fano octonion product. The exact negative
energy excludes the literal compact full-coefficient cubic; this check does
not identify every possible H/O candidate kernel with that formula. -/

noncomputable section
open Drk.FPL Drk.FPL.OctonionicCubicPositivity
open Drk.FPL.OctonionicBoundaryObstruction Drk.FPL.OctonionicCircleContraction
open scoped InnerProductSpace

-- The Fano triple used by the test is oriented i*j=k, not an arbitrary slice.
example : octMul (quaternionSlice QuaternionicGeneratorContraction.iUnit)
    (quaternionSlice QuaternionicGeneratorContraction.jUnit) =
      quaternionSlice QuaternionicGeneratorContraction.kUnit := by
  rw [quaternionSlice_product]
  congr 1
  ext <;> norm_num [QuaternionicGeneratorContraction.iUnit,
    QuaternionicGeneratorContraction.jUnit, QuaternionicGeneratorContraction.kUnit]

example (a : Fin 7) : (probe a).1 ^ 2 + gram (probe a).2 (probe a).2 < 1 :=
  probes_inside a

-- Noncommuting probe directions still have a perfectly explicit real pairing.
example : (powerKernel 3 (probe 1) (probe 3)).1 = (13 / 16 : ℝ) := by
  rw [probe, probe, kernel_quaternionSlice]
  change (QuaternionicCubicPositivity.powerKernel 3
    ((1 / 2 : ℝ) • QuaternionicGeneratorContraction.iUnit)
    ((1 / 2 : ℝ) • QuaternionicGeneratorContraction.jUnit)).re = 13 / 16
  norm_num [QuaternionicCubicPositivity.powerKernel,
    QuaternionicGeneratorContraction.iUnit, QuaternionicGeneratorContraction.jUnit,
    pow_succ, Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one]

-- The SAME finite coefficients have zero energy before taking the cube.
example : energy 1 = 0 ∧ energy 3 < 0 := by
  rw [linear_energy, cubic_energy]
  norm_num

example : energy 3 = -(9 / 4 : ℝ) := cubic_energy

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (sections : Fin 7 → E)
    (h : ∀ a b, ⟪sections a, sections b⟫_ℝ =
      (powerKernel 3 (probe a) (probe b)).1) : False :=
  no_gram_realization sections h

#print axioms quaternionSlice_product
#print axioms quaternionSlice_conj
#print axioms power_quaternionSlice
#print axioms kernel_quaternionSlice
#print axioms quaternionSlice_normSq
#print axioms probes_inside
#print axioms energy_eq_quaternionic
#print axioms linear_energy
#print axioms cubic_energy
#print axioms no_gram_realization
