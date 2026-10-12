import Drk.Papers.NoFreeParameters.QuaternionicGeneratorContraction
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
An exact obstruction to extending the usual complex circle weight to the
quaternionic unit group with values in a commutative scalar phase algebra.
The genuine unit quaternions i and j satisfy j i j⁻¹ = i⁻¹ = -i. Every
commutative character is invariant under conjugation, so its value at i has
square one and cannot be Complex.I.
More generally, along a supplied identity-base curve conjugate to its inverse,
every differentiable complex character readout has zero first variation.

The trivial character still exists. Thus existence or multiplicativity of
a scalar character alone does not exclude quaternionic geometry. Applying
this obstruction to the reproductive rule requires an actual supplier of
the asserted standard nontrivial circle weight. No such supplier, a full
DRK exclusion, or a field-neutral choice of imaginary unit is claimed here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicPhaseCharacter

open Quaternion QuaternionicGeneratorContraction Filter Topology

local notation "ℍ" => Quaternion ℝ

/-- The actual quaternionic unit group, with inverse given by quaternion star. -/
-- Review role: SUPPORT | QuaternionicPhaseCharacter.PhaseGroup
abbrev PhaseGroup := unitary ℍ

/-- The existing quaternion i, now with its calculated unitary membership. -/
-- Review role: SUPPORT | QuaternionicPhaseCharacter.iPhase
def iPhase : PhaseGroup := ⟨iUnit, by
  change star iUnit * iUnit = 1 ∧ iUnit * star iUnit = 1
  constructor <;> apply Quaternion.ext <;> norm_num [iUnit]⟩

/-- The existing quaternion j, with the same unitary membership condition. -/
-- Review role: SUPPORT | QuaternionicPhaseCharacter.jPhase
def jPhase : PhaseGroup := ⟨jUnit, by
  change star jUnit * jUnit = 1 ∧ jUnit * star jUnit = 1
  constructor <;> apply Quaternion.ext <;> norm_num [jUnit]⟩

/-- Commutative character values cannot distinguish conjugate group elements.
The target need only be a commutative monoid, so the statement also applies
directly to complex-valued multiplicative characters. -/
-- Review role: BRIDGE | QuaternionicPhaseCharacter.character_conjugation
theorem character_conjugation {G A : Type*} [Group G] [CommMonoid A]
    (χ : G →* A) (g x : G) : χ (g * x * g⁻¹) = χ x := by
  calc
    χ (g * x * g⁻¹) = χ x * (χ g * χ g⁻¹) := by
      simp only [map_mul]
      ac_rfl
    _ = χ x := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]

/-- In quaternion coordinates, the unit inverse of i is -i. -/
-- Review role: SUPPORT | QuaternionicPhaseCharacter.iPhase_inverse_eq_neg
theorem iPhase_inverse_eq_neg : ((iPhase⁻¹ : PhaseGroup) : ℍ) = -iUnit := by
  change star iUnit = -iUnit
  apply Quaternion.ext <;> norm_num [iUnit]

/-- A calculated conjugacy relation inside the genuine quaternionic unit group. -/
-- Review role: MAIN | QuaternionicPhaseCharacter.j_conjugates_i_to_inverse
theorem j_conjugates_i_to_inverse : jPhase * iPhase * jPhase⁻¹ = iPhase⁻¹ := by
  apply Subtype.ext
  change jUnit * iUnit * star jUnit = star iUnit
  apply Quaternion.ext <;> norm_num [iUnit, jUnit]

/-- Every commutative character identifies the two opposite quarter phases. -/
-- Review role: BRIDGE | QuaternionicPhaseCharacter.character_i_eq_inverse
theorem character_i_eq_inverse {A : Type*} [CommMonoid A]
    (χ : PhaseGroup →* A) : χ iPhase = χ iPhase⁻¹ := by
  have h := character_conjugation χ jPhase iPhase
  rw [j_conjugates_i_to_inverse] at h
  exact h.symm

/-- The quaternionic conjugacy forces the character's quarter-phase value
to have square one, independently of any continuity hypothesis. -/
-- Review role: MAIN | QuaternionicPhaseCharacter.character_i_square
theorem character_i_square {A : Type*} [CommMonoid A]
    (χ : PhaseGroup →* A) : χ iPhase * χ iPhase = 1 := by
  calc
    χ iPhase * χ iPhase = χ iPhase * χ iPhase⁻¹ := by
      rw [← character_i_eq_inverse χ]
    _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

/-- A scalar character on the full quaternionic unit group cannot carry the
usual weight-one complex circle value at i. This weight is an explicit test,
not an assertion that the recursive rule has already supplied it. -/
-- Review role: MAIN | QuaternionicPhaseCharacter.no_standard_phase_weight
theorem no_standard_phase_weight (χ : PhaseGroup →* ℂ) : χ iPhase ≠ Complex.I := by
  intro h
  have hs := character_i_square χ
  rw [h, Complex.I_mul_I] at hs
  norm_num at hs

/-- Multiplicativity by itself remains consistent: the trivial scalar
character exists on the entire quaternionic unit group. -/
-- Review role: DIAGNOSTIC | QuaternionicPhaseCharacter.trivial_phase_character
theorem trivial_phase_character : ∃ χ : PhaseGroup →* ℂ, ∀ q, χ q = 1 :=
  ⟨1, fun _ => rfl⟩

/-- A nonzero differentiable scalar phase weight is also obstructed locally.
The inversion relation and the differentiated character readout are explicit
hypotheses; no phase curve is inferred from an unrestricted recursive datum. -/
-- Review role: MAIN | QuaternionicPhaseCharacter.character_velocity_zero_of_inverting_conjugation
theorem character_velocity_zero_of_inverting_conjugation
    {G : Type*} [Group G] (χ : G →* ℂ) (j : G) (c : ℝ → G) {v : ℂ}
    (hbase : c 0 = 1)
    (hflip : ∀ᶠ t in 𝓝 (0 : ℝ), j * c t * j⁻¹ = (c t)⁻¹)
    (hd : HasDerivAt (fun t => χ (c t)) v 0) : v = 0 := by
  have hsq : (fun t => χ (c t) * χ (c t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℂ) := by
    filter_upwards [hflip] with t ht
    have hc := character_conjugation χ j (c t)
    rw [ht] at hc
    calc
      χ (c t) * χ (c t) = χ (c t) * χ ((c t)⁻¹) := by rw [hc]
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hconst := (hd.mul hd).congr_of_eventuallyEq hsq.symm
  have hz := hconst.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  have htwo : (2 : ℂ) * v = 0 := by simpa [hbase, two_mul] using hz
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

end Drk.FPL.QuaternionicPhaseCharacter
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
