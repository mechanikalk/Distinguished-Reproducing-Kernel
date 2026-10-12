import Drk.Papers.NoFreeParameters.InvariantPhaseLineCharacter

set_option backward.isDefEq.respectTransparency false
open Drk.FPL.InvariantPhaseLineCharacter Drk.FPL

example {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (v : V) (hv : v ≠ 0)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v}) (g h : G) :
    character ρ v hv hline (g * h) =
      character ρ v hv hline g * character ρ v hv hline h :=
  map_mul (character ρ v hv hline) g h

example {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (v : V) (hv : v ≠ 0)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v})
    (hfixed : ∀ g, ρ g v = v) : character ρ v hv hline = 1 :=
  character_trivial_of_vector_fixed ρ v hv hline hfixed

example {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : QuaternionicPhaseCharacter.PhaseGroup →* Module.End ℂ V)
    (v : V) (hv : v ≠ 0)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v})
    (hweight : ρ QuaternionicPhaseCharacter.iPhase v = Complex.I • v) : False :=
  no_quaternionic_line_weight ρ v hv hline hweight

#print axioms coefficient_spec
#print axioms character_spec
#print axioms character_unique
#print axioms character_eq_weight
#print axioms character_trivial_of_vector_fixed
#print axioms line_invariant_of_specification
#print axioms character_of_specification
#print axioms no_quaternionic_line_weight
