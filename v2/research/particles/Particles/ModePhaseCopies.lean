import Particles.ModeMatrixCoefficients
import Particles.ModePhaseGeometry
import Particles.ModePhaseMatrices

/-! Equivalent, independent phase subrepresentations constructed from actual
full-frame observables. Existence here is not a physical generation-selection
axiom, nor an identification with the original section eigenspaces. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModePhaseCopies
open Particles.UnitaryTools Particles.ModeMatrixCoefficients
open Particles.ModePhaseGeometry

variable (Index : Type*)

/-- Right translations are actual maps of the original mode orbit. -/
def translate (U : SU CarrierIndex) : Functions Index ≃ₗ[ℂ] Functions Index where
  toFun f m := f (right Index U m)
  invFun f m := f (right Index U⁻¹ m)
  left_inv f := by
    funext m
    change f (right Index U (right Index U⁻¹ m)) = f m
    rw [← right_mul, inv_mul_cancel, right_one]
  right_inv f := by
    funext m
    change f (right Index U⁻¹ (right Index U m)) = f m
    rw [← right_mul, mul_inv_cancel, right_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_coefficients (U : SU CarrierIndex) (X : Mat) (L : Module.Dual ℂ Mat) :
    translate Index U (coefficients Index X L) = coefficients Index (conjugate U.val X) L := by
  funext m
  change L (conjugate (right Index U m).val.fullFrame X) = _
  rw [right_fullFrame, conjugate_mul]
  rfl

theorem translate_invariant (U : SU CarrierIndex) (X : Mat)
    (f : Functions Index) (hf : f ∈ Component Index X) :
    translate Index U f ∈ Component Index (conjugate U.val X) := by
  obtain ⟨L, rfl⟩ := hf
  exact ⟨L, (translate_coefficients Index U X L).symm⟩

theorem translate_back (U : SU CarrierIndex) (X : Mat)
    (f : Functions Index) (hf : f ∈ Component Index (conjugate U.val X)) :
    translate Index U⁻¹ f ∈ Component Index X := by
  obtain ⟨L, rfl⟩ := hf
  rw [translate_coefficients]
  change coefficients Index (conjugate U.val⁻¹ (conjugate U.val X)) L ∈ _
  rw [← conjugate_mul, inv_mul_cancel, conjugate_one]
  exact ⟨L, rfl⟩

/-- Conjugate input seeds give equivalent representations of the SAME comparison group. -/
def componentEquiv (U : SU CarrierIndex) (X : Mat) :
    Component Index X ≃ₗ[ℂ] Component Index (conjugate U.val X) where
  toFun f := ⟨translate Index U f.val, translate_invariant Index U X f.val f.property⟩
  invFun f := ⟨translate Index U⁻¹ f.val, translate_back Index U X f.val f.property⟩
  left_inv f := by
    apply Subtype.ext
    exact (translate Index U).left_inv f.val
  right_inv f := by
    apply Subtype.ext
    exact (translate Index U).right_inv f.val
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' z f := Subtype.ext (map_smul _ _ _)

theorem componentEquiv_equivariant (U : SU CarrierIndex) (X : Mat)
    (p : DeterminantComparison.Group) (f : Component Index X) :
    componentEquiv Index U X (componentAction Index X p f) =
      componentAction Index (conjugate U.val X) p (componentEquiv Index U X f) := by
  apply Subtype.ext
  funext m
  change f.val (ModeOrbit.act Index p⁻¹ (right Index U m)) =
    f.val (right Index U (ModeOrbit.act Index p⁻¹ m))
  exact congrArg f.val (right_act Index U p⁻¹ m).symm

/-- The three seeds and their phases were calculated from the actual quarter turn. -/
abbrev PhaseComponent (k : Fin 3) := Component Index (ModePhaseMatrices.XPhase k)
abbrev Common := Component Index ModePhaseMatrices.X0

def copyEquiv (k : Fin 3) : Common Index ≃ₗ[ℂ] PhaseComponent Index k :=
  componentEquiv Index (ModePhaseMatrices.UPhase k) ModePhaseMatrices.X0

theorem copy_equivariant (k : Fin 3) (p : DeterminantComparison.Group) (f : Common Index) :
    copyEquiv Index k (componentAction Index ModePhaseMatrices.X0 p f) =
      componentAction Index (ModePhaseMatrices.XPhase k) p (copyEquiv Index k f) :=
  componentEquiv_equivariant Index _ _ p f

/-- Each entire component has its calculated phase under the ACTUAL successor. -/
theorem successor_phase (k : Fin 3) (f : PhaseComponent Index k) (m : ModeOrbit.Orbit Index) :
    f.val (ModeOrbit.successor Index m) = ModePhaseMatrices.phase k * f.val m := by
  obtain ⟨L, hL⟩ := f.property
  rw [← hL]
  change L (conjugate (ModeOrbit.successor Index m).val.fullFrame (ModePhaseMatrices.XPhase k)) = _
  rw [successor_fullFrame, conjugate_mul]
  have hphase : conjugate q (ModePhaseMatrices.XPhase k) =
      ModePhaseMatrices.phase k • ModePhaseMatrices.XPhase k := ModePhaseMatrices.eigenphase k
  rw [hphase, map_smul, map_smul]
  rfl

theorem common_nonzero : Common Index ≠ ⊥ :=
  component_nonzero Index _ ModePhaseMatrices.X0_ne_zero

/-- A direct sum of the three actual function subrepresentations. -/
def combine : ((k : Fin 3) → PhaseComponent Index k) →ₗ[ℂ] Functions Index where
  toFun f := (f 0).val + (f 1).val + (f 2).val
  map_add' f g := by ext m; simp; ring
  map_smul' z f := by ext m; simp; ring

/-- Distinct successor characters make these copies independent. -/
theorem combine_injective : Function.Injective (combine Index) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm
  · intro f hf
    change combine Index f = 0 at hf
    have hpoint (m : ModeOrbit.Orbit Index) :
        (f 0).val m = 0 ∧ (f 1).val m = 0 ∧ (f 2).val m = 0 := by
      have h0 := congrFun hf m
      have h1 := congrFun hf (ModeOrbit.successor Index m)
      have h2 := congrFun hf (ModeOrbit.successor Index (ModeOrbit.successor Index m))
      change (f 0).val m + (f 1).val m + (f 2).val m = 0 at h0
      change (f 0).val _ + (f 1).val _ + (f 2).val _ = 0 at h1 h2
      simp only [successor_phase] at h1 h2
      change -1 * (f 0).val m + Complex.I * (f 1).val m + -Complex.I * (f 2).val m = 0 at h1
      change -1 * (-1 * (f 0).val m) + Complex.I * (Complex.I * (f 1).val m) +
        -Complex.I * (-Complex.I * (f 2).val m) = 0 at h2
      have ha : (f 0).val m = 0 := by
        linear_combination (norm := (ring_nf; simp [Complex.I_sq])) (1/2 : ℂ) * h0 + (1/2 : ℂ) * h2
      have hb : (f 1).val m = 0 := by
        linear_combination (norm := (ring_nf; simp [Complex.I_sq])) (1/2 : ℂ) * h0 - (Complex.I / 2) * h1 - ((1 + Complex.I) / 2) * ha
      have hc : (f 2).val m = 0 := by linear_combination h0 - ha - hb
      exact ⟨ha, hb, hc⟩
    rw [Submodule.mem_bot]
    funext k
    apply Subtype.ext
    funext m
    fin_cases k
    · exact (hpoint m).1
    · exact (hpoint m).2.1
    · exact (hpoint m).2.2
  · exact bot_le

end Particles.ModePhaseCopies
