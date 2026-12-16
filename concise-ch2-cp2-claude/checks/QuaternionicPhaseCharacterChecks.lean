import Drk.Papers.NoFreeParameters.QuaternionicPhaseCharacter

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.QuaternionicPhaseCharacter
open Filter Topology

-- The standard complex quarter phase cannot extend as a commutative character.
example : ¬ ∃ χ : PhaseGroup →* ℂ, χ iPhase = Complex.I := by
  rintro ⟨χ, h⟩
  exact no_standard_phase_weight χ h

-- The obstruction must retain its weight premise: a trivial character exists.
example : ∃ χ : PhaseGroup →* ℂ, ∀ q, χ q = 1 :=
  trivial_phase_character

-- Any supplied inverted circle curve has zero scalar character velocity.
example (χ : PhaseGroup →* ℂ) (c : ℝ → PhaseGroup) {v : ℂ}
    (hbase : c 0 = 1)
    (hflip : ∀ᶠ t in 𝓝 (0 : ℝ), jPhase * c t * jPhase⁻¹ = (c t)⁻¹)
    (hd : HasDerivAt (fun t => χ (c t)) v 0) : v = 0 :=
  character_velocity_zero_of_inverting_conjugation χ jPhase c hbase hflip hd

#print axioms character_conjugation
#print axioms iPhase_inverse_eq_neg
#print axioms j_conjugates_i_to_inverse
#print axioms character_i_eq_inverse
#print axioms character_i_square
#print axioms no_standard_phase_weight
#print axioms trivial_phase_character
#print axioms character_velocity_zero_of_inverting_conjugation
