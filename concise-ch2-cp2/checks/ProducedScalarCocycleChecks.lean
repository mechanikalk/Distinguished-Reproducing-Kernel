import Drk.Papers.NoFreeParameters.ProducedScalarCocycle

set_option backward.isDefEq.respectTransparency false
open Drk.FPL.ProducedScalarCocycle Filter Topology

example {G S : Type*} [Group G] [MulAction G S]
    (d : S → ℂ) (hd : ∀ s, d s ≠ 0) (g h : G) (s : S) :
    ratio d (g * h) s = ratio d g (h • s) * ratio d h s :=
  ratio_mul d g h s (hd s) (hd (h • s))

example {G S : Type*} [Group G] [MulAction G S]
    (d : S → ℂ) (g : G) (s : S) (hs : d s ≠ 0) (hfix : g • s = s) :
    ratio d g s = 1 := ratio_of_input_fixed d g s hs hfix

example {G H S S₀ : Type*} [Group G] [Group H] [MulAction G S] [MulAction H S₀]
    (d : S → ℂ) (hd : ∀ s, d s ≠ 0) (base : S)
    (hind : ∀ (g : G) (s : S), ratio d g s = ratio d g base)
    (d₀ : S₀ → ℂ) (ρ : H →* G) (ι : S₀ → S)
    (hinput : ∀ h s, ι (h • s) = ρ h • ι s)
    (hread : ∀ s, d (ι s) = d₀ s) (s₀ : S₀) (χ₀ : H →* ℂ)
    (hweight : ∀ h, d₀ (h • s₀) = χ₀ h * d₀ s₀) :
    (character d hd base hind).comp ρ = χ₀ :=
  character_restriction d hd base hind d₀ ρ ι hinput hread s₀ χ₀ hweight

example {G S : Type*} [Group G] [MulAction G S]
    (d : S → ℂ) (hd : ∀ s, d s ≠ 0) (base : S)
    (j : G) (c : ℝ → G) {v : ℂ} (hbase : c 0 = 1)
    (hflip : ∀ᶠ t in 𝓝 (0 : ℝ), j * c t * j⁻¹ = (c t)⁻¹)
    (hv : HasDerivAt (fun t => ratio d (c t) base) v 0) (hne : v ≠ 0) :
    ¬ ∀ (g : G) (s : S), ratio d g s = ratio d g base :=
  nonzero_velocity_excludes_character_ratio d hd base j c hbase hflip hv hne

#print axioms ratio_transport
#print axioms ratio_mul
#print axioms ratio_one
#print axioms ratio_of_input_fixed
#print axioms ratio_of_weight
#print axioms character_eq_ratio
#print axioms character_unique
#print axioms ratio_restriction
#print axioms character_restriction
#print axioms ratio_velocity_zero
#print axioms nonzero_velocity_excludes_character_ratio
