import Particles.FullModeCoordinates

/-! Linear representations made from quadratic observables of the already
retained full frame. These are functions of existing modes, not new admitted
fields, particles, or a postulated matter carrier. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModeMatrixCoefficients
open Particles.UnitaryTools Particles.FullModeCoordinates

abbrev Mat := Matrix CarrierIndex CarrierIndex ℂ

def conjugate (P : U CarrierIndex) : Mat →ₗ[ℂ] Mat where
  toFun X := P.val * X * P⁻¹.val
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' z X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem conjugate_mul (P Q : U CarrierIndex) (X : Mat) :
    conjugate (P * Q) X = conjugate P (conjugate Q X) := by
  change (P.val * Q.val) * X * ((P * Q)⁻¹).val = _
  rw [mul_inv_rev]
  change _ * _ * (Q⁻¹.val * P⁻¹.val) = _
  simp only [conjugate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]

theorem conjugate_one (X : Mat) : conjugate 1 X = X := by
  simp [conjugate]

/-- The scalar carrier character cancels in the derived conjugation observable. -/
theorem conjugate_scalar (z : Circle) (X : Mat) : conjugate (scalar CarrierIndex z) X = X := by
  change ((scalar CarrierIndex z).val * X) * (scalar CarrierIndex z)⁻¹.val = X
  rw [← map_inv]
  change (((z : ℂ) • (1 : Mat)) * X) * (((z⁻¹ : Circle) : ℂ) • 1) = X
  simp [smul_smul, z.coe_ne_zero]

variable (Index : Type*)
abbrev Functions := ModeOrbit.Orbit Index → ℂ

/-- Read only the full frame already retained by the actual mode. -/
def observable (X : Mat) (m : ModeOrbit.Orbit Index) : Mat := conjugate m.val.fullFrame X

theorem observable_act (p : DeterminantComparison.Group) (X : Mat) (m : ModeOrbit.Orbit Index) :
    observable Index X (ModeOrbit.act Index p m) = conjugate p.val.1 (observable Index X m) := by
  unfold observable
  rw [ModeOrbit.act_data]
  change conjugate (p.val.1 * m.val.fullFrame) X = _
  exact conjugate_mul _ _ _

/-- Matrix coefficients of this derived observable. -/
def coefficients (X : Mat) : Module.Dual ℂ Mat →ₗ[ℂ] Functions Index where
  toFun L m := L (observable Index X m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Component (X : Mat) : Submodule ℂ (Functions Index) := LinearMap.range (coefficients Index X)

/-- Actual comparison transformations act by pullback on functions of modes. -/
def functionAction (p : DeterminantComparison.Group) : Functions Index ≃ₗ[ℂ] Functions Index where
  toFun f m := f (ModeOrbit.act Index p⁻¹ m)
  invFun f m := f (ModeOrbit.act Index p m)
  left_inv f := by
    funext m
    change f (ModeOrbit.act Index p⁻¹ (ModeOrbit.act Index p m)) = f m
    rw [← ModeOrbit.act_mul, inv_mul_cancel, ModeOrbit.act_one]
  right_inv f := by
    funext m
    change f (ModeOrbit.act Index p (ModeOrbit.act Index p⁻¹ m)) = f m
    rw [← ModeOrbit.act_mul, mul_inv_cancel, ModeOrbit.act_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def functionRepresentation : DeterminantComparison.Group →* (Functions Index ≃ₗ[ℂ] Functions Index) where
  toFun := functionAction Index
  map_one' := by
    apply LinearEquiv.ext
    intro f
    funext m
    simp [functionAction, ModeOrbit.act_one]
  map_mul' p q := by
    apply LinearEquiv.ext
    intro f
    funext m
    simp only [functionAction, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mul_inv_rev, ModeOrbit.act_mul, LinearEquiv.mul_apply]

/-- Its coefficient action is derived from the actual mode covariance. -/
theorem coefficients_equivariant (p : DeterminantComparison.Group) (X : Mat) (L : Module.Dual ℂ Mat) :
    functionAction Index p (coefficients Index X L) =
      coefficients Index X (L.comp (conjugate p⁻¹.val.1)) := by
  funext m
  exact congrArg L (observable_act Index p⁻¹ X m)

/-- The existing cover acts through its color component alone on these coefficients. -/
theorem coefficients_cover_action (x : RankPairQuotient.Cover) (X : Mat) (L : Module.Dual ℂ Mat) :
    functionAction Index (RankPairQuotient.cover x) (coefficients Index X L) =
      coefficients Index X (L.comp (conjugate x.1.val⁻¹)) := by
  rw [coefficients_equivariant]
  congr 1
  apply LinearMap.ext
  intro Y
  change L (conjugate ((scalar CarrierIndex (x.2.2 ^ 2) * x.1.val)⁻¹) Y) = _
  rw [mul_inv_rev, conjugate_mul, ← map_inv, conjugate_scalar]
  rfl

theorem component_invariant (p : DeterminantComparison.Group) (X : Mat)
    (f : Functions Index) (hf : f ∈ Component Index X) :
    functionAction Index p f ∈ Component Index X := by
  obtain ⟨L, rfl⟩ := hf
  exact ⟨L.comp (conjugate p⁻¹.val.1), (coefficients_equivariant Index p X L).symm⟩

def componentAction (X : Mat) (p : DeterminantComparison.Group) :
    Component Index X ≃ₗ[ℂ] Component Index X where
  toFun f := ⟨functionAction Index p f.val, component_invariant Index p X f.val f.property⟩
  invFun f := ⟨functionAction Index p⁻¹ f.val, component_invariant Index p⁻¹ X f.val f.property⟩
  left_inv f := by
    apply Subtype.ext
    change functionRepresentation Index p⁻¹ (functionRepresentation Index p f.val) = f.val
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv f := by
    apply Subtype.ext
    change functionRepresentation Index p (functionRepresentation Index p⁻¹ f.val) = f.val
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' z f := Subtype.ext (map_smul _ _ _)

def componentRepresentation (X : Mat) :
    DeterminantComparison.Group →* (Component Index X ≃ₗ[ℂ] Component Index X) where
  toFun := componentAction Index X
  map_one' := by
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    exact LinearEquiv.congr_fun (map_one (functionRepresentation Index)) f.val
  map_mul' p q := by
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    exact LinearEquiv.congr_fun (map_mul (functionRepresentation Index) p q) f.val

def entry (i j : CarrierIndex) : Module.Dual ℂ Mat where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A genuine existing mode has full frame equal to the identity. -/
def identityMode : ModeOrbit.Orbit Index :=
  ModeOrbit.includeNormalized Index (ModeReconstruction.seed true Index)

theorem identityMode_fullFrame : (identityMode Index).val.fullFrame = 1 := by
  rw [identityMode, ModeOrbit.includeNormalized_data]
  change SharedCarrierFrame.carrier (ModeReconstruction.frame true Index (ModeReconstruction.seedState true Index)) = 1
  rw [frame_seed, map_one]

theorem observable_identity (X : Mat) : observable Index X (identityMode Index) = X := by
  rw [observable, identityMode_fullFrame, conjugate_one]

/-- Every nonzero input gives a nonzero actual coefficient representation. -/
theorem component_nonzero (X : Mat) (hX : X ≠ 0) : Component Index X ≠ ⊥ := by
  intro h
  apply hX
  funext i j
  have hf : coefficients Index X (entry i j) ∈ Component Index X := ⟨_, rfl⟩
  rw [h, Submodule.mem_bot] at hf
  have he := congrFun hf (identityMode Index)
  change (observable Index X (identityMode Index)) i j = 0 at he
  simpa only [observable_identity] using he

end Particles.ModeMatrixCoefficients
