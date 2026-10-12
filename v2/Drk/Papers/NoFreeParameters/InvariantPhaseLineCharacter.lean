import Drk.Papers.DistinguishedReproducingKernel.SpecificationSymmetry
import Drk.Papers.NoFreeParameters.QuaternionicPhaseCharacter

/-!
A fixed complex line preserved by a genuine complex-linear group action
supplies its scalar character, without a separate state-independent ratio
assumption. The scalar coefficient is unique because the generating vector
is nonzero; the group law and complex linearity prove multiplicativity.

For a produced line readout, invariance follows from specification transport,
uniqueness, and stabilization of the full input. The output line can be fixed
without its chosen nonzero vector being fixed. Fixedness of that vector would
instead force the character to be trivial.

These statements do not construct a field-neutral primitive line or identify
it with an exterior determinant line. In particular, the invariant REAL line
constructed by ScalarReadoutNaturality is not already a complex phase line.
The complex-linear representation, the actual produced line readout, and its
calculated covariance remain explicit construction obligations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.InvariantPhaseLineCharacter

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The scalar action on an invariant line is extracted from membership in
its span. A nonzero generating vector later makes the coefficient unique. -/
-- Review role: SUPPORT | InvariantPhaseLineCharacter.coefficient
def coefficient (ρ : G →* Module.End ℂ V) (v : V)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v}) (g : G) : ℂ :=
  Classical.choose (Submodule.mem_span_singleton.mp (hline g))

/-- The extracted coefficient gives the actual represented vector. -/
-- Review role: BRIDGE | InvariantPhaseLineCharacter.coefficient_spec
theorem coefficient_spec (ρ : G →* Module.End ℂ V) (v : V)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v}) (g : G) :
    coefficient ρ v hline g • v = ρ g v :=
  Classical.choose_spec (Submodule.mem_span_singleton.mp (hline g))

/-- Multiplicativity is derived from the representation on the same invariant
line. No base-independent state ratio is imposed. -/
-- Review role: SUPPORT | InvariantPhaseLineCharacter.character
def character (ρ : G →* Module.End ℂ V) (v : V) (hv : v ≠ 0)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v}) : G →* ℂ where
  toFun := coefficient ρ v hline
  map_one' := by
    apply smul_left_injective ℂ hv
    change coefficient ρ v hline 1 • v = (1 : ℂ) • v
    rw [coefficient_spec]
    simp
  map_mul' g h := by
    apply smul_left_injective ℂ hv
    calc
      coefficient ρ v hline (g * h) • v = ρ (g * h) v := coefficient_spec _ _ _ _
      _ = ρ g (ρ h v) := by rw [map_mul]; rfl
      _ = coefficient ρ v hline h • (coefficient ρ v hline g • v) := by
        rw [← coefficient_spec ρ v hline h, map_smul,
          ← coefficient_spec ρ v hline g]
      _ = (coefficient ρ v hline g * coefficient ρ v hline h) • v := by
        rw [smul_smul, mul_comm]

/-- The resulting character describes exactly the represented line action. -/
-- Review role: MAIN | InvariantPhaseLineCharacter.character_spec
theorem character_spec (ρ : G →* Module.End ℂ V) (v : V) (hv : v ≠ 0)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v}) (g : G) :
    ρ g v = character ρ v hv hline g • v :=
  (coefficient_spec ρ v hline g).symm

/-- No different character can represent the same nonzero line vector. -/
-- Review role: MAIN | InvariantPhaseLineCharacter.character_unique
theorem character_unique (ρ : G →* Module.End ℂ V) (v : V) (hv : v ≠ 0)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v}) (χ : G →* ℂ)
    (hχ : ∀ g, ρ g v = χ g • v) : χ = character ρ v hv hline := by
  apply MonoidHom.ext
  intro g
  apply smul_left_injective ℂ hv
  exact (hχ g).symm.trans (character_spec ρ v hv hline g)

/-- A weight calculated on the actual vector is inherited by the character. -/
-- Review role: BRIDGE | InvariantPhaseLineCharacter.character_eq_weight
theorem character_eq_weight (ρ : G →* Module.End ℂ V) (v : V) (hv : v ≠ 0)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v}) (g : G) (w : ℂ)
    (hweight : ρ g v = w • v) : character ρ v hv hline g = w := by
  apply smul_left_injective ℂ hv
  exact (character_spec ρ v hv hline g).symm.trans hweight

/-- Fixing a nonzero representative is stronger than fixing its line: the
former makes the line character trivial. -/
-- Review role: MAIN | InvariantPhaseLineCharacter.character_trivial_of_vector_fixed
theorem character_trivial_of_vector_fixed
    (ρ : G →* Module.End ℂ V) (v : V) (hv : v ≠ 0)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v})
    (hfixed : ∀ g, ρ g v = v) : character ρ v hv hline = 1 := by
  apply MonoidHom.ext
  intro g
  apply character_eq_weight ρ v hv hline g 1
  simpa using hfixed g

section Specification

variable {State Y : Type*}

/-- A unique specified output at a full-input fixed point has an invariant
line readout. Covariance of that actual line readout is still calculated data. -/
-- Review role: MAIN | InvariantPhaseLineCharacter.line_invariant_of_specification
theorem line_invariant_of_specification
    (ρ : G →* Module.End ℂ V) (R : State → Y → Prop)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    {s : State} {y : Y} (hfixed : ∀ g, stateMap g s = s) (hy : R s y)
    (readout : Y → Submodule ℂ V)
    (hreadout : ∀ g y x, x ∈ readout y → ρ g x ∈ readout (outputMap g y))
    (v : V) (hline : readout y = Submodule.span ℂ {v}) :
    ∀ g, ρ g v ∈ Submodule.span ℂ {v} := by
  intro g
  have hout := Drk.DRK.SpecificationSymmetry.relation_output_fixed R hunique
    (stateMap g) (outputMap g) (hpreserves g) (hfixed g) hy
  have hv : v ∈ readout y := by rw [hline]; exact Submodule.mem_span_singleton_self v
  simpa only [hout, hline] using hreadout g y v hv

/-- The same uniquely specified produced line supplies a scalar character
with no character or state-independent-ratio premise. -/
-- Review role: MAIN | InvariantPhaseLineCharacter.character_of_specification
theorem character_of_specification
    (ρ : G →* Module.End ℂ V) (R : State → Y → Prop)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    {s : State} {y : Y} (hfixed : ∀ g, stateMap g s = s) (hy : R s y)
    (readout : Y → Submodule ℂ V)
    (hreadout : ∀ g y x, x ∈ readout y → ρ g x ∈ readout (outputMap g y))
    (v : V) (hv : v ≠ 0) (hline : readout y = Submodule.span ℂ {v}) :
    ∃! χ : G →* ℂ, ∀ g, ρ g v = χ g • v := by
  let hinv := line_invariant_of_specification ρ R hunique stateMap outputMap
    hpreserves hfixed hy readout hreadout v hline
  refine ⟨character ρ v hv hinv, character_spec ρ v hv hinv, ?_⟩
  intro χ hχ
  exact character_unique ρ v hv hinv χ hχ

end Specification

/-- A quaternionic group action cannot preserve a fixed complex line while
its quarter action on that same line has the calculated weight I. -/
-- Review role: MAIN | InvariantPhaseLineCharacter.no_quaternionic_line_weight
theorem no_quaternionic_line_weight
    (ρ : QuaternionicPhaseCharacter.PhaseGroup →* Module.End ℂ V)
    (v : V) (hv : v ≠ 0)
    (hline : ∀ g, ρ g v ∈ Submodule.span ℂ {v})
    (hweight : ρ QuaternionicPhaseCharacter.iPhase v = Complex.I • v) : False := by
  have h := character_eq_weight ρ v hv hline
    QuaternionicPhaseCharacter.iPhase Complex.I hweight
  exact QuaternionicPhaseCharacter.no_standard_phase_weight (character ρ v hv hline) h

end Drk.FPL.InvariantPhaseLineCharacter
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
