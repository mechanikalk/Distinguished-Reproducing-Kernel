import Drk.Papers.NoFreeParameters.QuaternionicPhaseCharacter

/-!
The scalar multiplier decoded from transported full inputs is first a
state-dependent cocycle. It becomes a group character when the calculated
ratio is independent of the full input. Agreement with a previously obtained
phase weight follows from an intertwining map of full inputs and agreement of
the actual scalar readouts, not merely from existence of a complex line.

The scalar readout, its nonvanishing, and the intertwining identities remain
explicit hypotheses. This module supplies no new DRK requirement and assumes
no complex coordinates on the state or response carrier. The complex-valued
readout itself still requires its field-neutral construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ProducedScalarCocycle

open Filter Topology

variable {G S : Type*} [Group G] [MulAction G S]

/-- The ratio extracted from the same scalar readout before and after full
input transport. It is not defined to be a character. -/
-- Review role: SUPPORT | ProducedScalarCocycle.ratio
def ratio (d : S → ℂ) (g : G) (s : S) : ℂ := d (g • s) / d s

/-- The ratio reproduces the transported readout when its source is nonzero. -/
-- Review role: BRIDGE | ProducedScalarCocycle.ratio_transport
theorem ratio_transport (d : S → ℂ) (g : G) (s : S) (hs : d s ≠ 0) :
    d (g • s) = ratio d g s * d s := by
  simp [ratio, hs]

/-- Composition transports the base input of the first multiplier. This is
the cocycle identity, before any state independence has been proved. -/
-- Review role: MAIN | ProducedScalarCocycle.ratio_mul
theorem ratio_mul (d : S → ℂ) (g h : G) (s : S)
    (hs : d s ≠ 0) (hh : d (h • s) ≠ 0) :
    ratio d (g * h) s = ratio d g (h • s) * ratio d h s := by
  simp only [ratio, mul_smul]
  field_simp

/-- Identity transport has unit ratio. -/
-- Review role: SUPPORT | ProducedScalarCocycle.ratio_one
theorem ratio_one (d : S → ℂ) (s : S) (hs : d s ≠ 0) :
    ratio d (1 : G) s = 1 := by
  simp [ratio, hs]

/-- A transport fixing the complete input also fixes its scalar readout. -/
-- Review role: MAIN | ProducedScalarCocycle.ratio_of_input_fixed
theorem ratio_of_input_fixed (d : S → ℂ) (g : G) (s : S)
    (hs : d s ≠ 0) (hfix : g • s = s) : ratio d g s = 1 := by
  simp [ratio, hfix, hs]

/-- A calculated scalar transformation law uniquely determines the ratio. -/
-- Review role: BRIDGE | ProducedScalarCocycle.ratio_of_weight
theorem ratio_of_weight (d : S → ℂ) (g : G) (s : S) (w : ℂ)
    (hs : d s ≠ 0) (hw : d (g • s) = w * d s) : ratio d g s = w := by
  rw [ratio, hw]
  exact mul_div_cancel_right₀ _ hs

/-- Independence of the full input converts the decoded cocycle into a
character. This condition must come from the generating calculation. -/
-- Review role: SUPPORT | ProducedScalarCocycle.character
def character (d : S → ℂ) (hd : ∀ s, d s ≠ 0) (base : S)
    (hind : ∀ (g : G) (s : S), ratio d g s = ratio d g base) : G →* ℂ where
  toFun g := ratio d g base
  map_one' := ratio_one d base (hd base)
  map_mul' g h := by
    rw [ratio_mul d g h base (hd base) (hd (h • base)), hind g (h • base)]

/-- The constructed character agrees with the readout ratio at every input. -/
-- Review role: BRIDGE | ProducedScalarCocycle.character_eq_ratio
theorem character_eq_ratio (d : S → ℂ) (hd : ∀ s, d s ≠ 0) (base : S)
    (hind : ∀ (g : G) (s : S), ratio d g s = ratio d g base) (g : G) (s : S) :
    character d hd base hind g = ratio d g s := (hind g s).symm

/-- Any character giving the same nonzero scalar transport has the calculated
ratio. This does not assert that such a character exists. -/
-- Review role: MAIN | ProducedScalarCocycle.character_unique
theorem character_unique (d : S → ℂ) (hd : ∀ s, d s ≠ 0) (base : S)
    (hind : ∀ (g : G) (s : S), ratio d g s = ratio d g base) (χ : G →* ℂ)
    (hχ : ∀ g, d (g • base) = χ g * d base) :
    χ = character d hd base hind := by
  apply MonoidHom.ext
  intro g
  exact (ratio_of_weight d g base (χ g) (hd base) (hχ g)).symm

section Restriction

variable {H S₀ : Type*} [Group H] [MulAction H S₀]

/-- Intertwining the full inputs and agreeing on their decoded scalar forces
the same multiplier; merely sharing an abstract circle is not enough. -/
-- Review role: MAIN | ProducedScalarCocycle.ratio_restriction
theorem ratio_restriction (d : S → ℂ) (d₀ : S₀ → ℂ) (ρ : H →* G) (ι : S₀ → S)
    (hinput : ∀ h s, ι (h • s) = ρ h • ι s)
    (hread : ∀ s, d (ι s) = d₀ s) (h : H) (s : S₀) :
    ratio d (ρ h) (ι s) = ratio d₀ h s := by
  simp only [ratio, ← hinput, hread]

/-- The candidate character extends exactly the old weight when its full
input transport and produced scalar readout agree with the old construction. -/
-- Review role: MAIN | ProducedScalarCocycle.character_restriction
theorem character_restriction (d : S → ℂ) (hd : ∀ s, d s ≠ 0) (base : S)
    (hind : ∀ (g : G) (s : S), ratio d g s = ratio d g base)
    (d₀ : S₀ → ℂ) (ρ : H →* G) (ι : S₀ → S)
    (hinput : ∀ h s, ι (h • s) = ρ h • ι s)
    (hread : ∀ s, d (ι s) = d₀ s) (s₀ : S₀) (χ₀ : H →* ℂ)
    (hweight : ∀ h, d₀ (h • s₀) = χ₀ h * d₀ s₀) :
    (character d hd base hind).comp ρ = χ₀ := by
  apply MonoidHom.ext
  intro h
  change character d hd base hind (ρ h) = χ₀ h
  rw [character_eq_ratio d hd base hind (ρ h) (ι s₀),
    ratio_restriction d d₀ ρ ι hinput hread]
  apply ratio_of_weight d₀ h s₀ (χ₀ h) _ (hweight h)
  rw [← hread s₀]
  exact hd (ι s₀)

end Restriction

/-- Once the ratio has actually become a character, the inversion conjugacy
obstructs a nonzero derivative of that same decoded multiplier. -/
-- Review role: MAIN | ProducedScalarCocycle.ratio_velocity_zero
theorem ratio_velocity_zero (d : S → ℂ) (hd : ∀ s, d s ≠ 0) (base : S)
    (hind : ∀ (g : G) (s : S), ratio d g s = ratio d g base)
    (j : G) (c : ℝ → G) {v : ℂ} (hbase : c 0 = 1)
    (hflip : ∀ᶠ t in 𝓝 (0 : ℝ), j * c t * j⁻¹ = (c t)⁻¹)
    (hv : HasDerivAt (fun t => ratio d (c t) base) v 0) : v = 0 := by
  exact QuaternionicPhaseCharacter.character_velocity_zero_of_inverting_conjugation
    (character d hd base hind) j c hbase hflip hv

/-- A nonzero phase derivative under an inversion-conjugated circle prevents
state independence of these ratios. It does not prevent a cocycle. -/
-- Review role: MAIN | ProducedScalarCocycle.nonzero_velocity_excludes_character_ratio
theorem nonzero_velocity_excludes_character_ratio
    (d : S → ℂ) (hd : ∀ s, d s ≠ 0) (base : S)
    (j : G) (c : ℝ → G) {v : ℂ} (hbase : c 0 = 1)
    (hflip : ∀ᶠ t in 𝓝 (0 : ℝ), j * c t * j⁻¹ = (c t)⁻¹)
    (hv : HasDerivAt (fun t => ratio d (c t) base) v 0) (hne : v ≠ 0) :
    ¬ ∀ (g : G) (s : S), ratio d g s = ratio d g base := by
  intro hind
  exact hne (ratio_velocity_zero d hd base hind j c hbase hflip hv)

end Drk.FPL.ProducedScalarCocycle
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
