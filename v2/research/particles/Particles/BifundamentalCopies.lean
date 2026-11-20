import Particles.RectangularCoefficients
import Particles.ModeFrameRight
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Equivalent coefficient representations of the existing rectangular
full-frame observables. The selected three copies have distinct nontrivial
successor phases, but the full seed carrier has six directions. Neither this
selection nor the word bifundamental identifies physical matter generations. -/
noncomputable section
set_option autoImplicit false
namespace Particles.BifundamentalCopies
open Particles.UnitaryTools Particles.FullFrameBifundamental
open Particles.RectangularCoefficients

variable (Index : Type*)

/-- Forward covariance on the rectangular output, derived from actual modes. -/
def covariantAction (p : DeterminantComparison.Group) : Rect ≃ₗ[ℂ] Rect :=
  transport p.val.1 p.val.2

/-- Scalar functions carry the dual of forward covariance. -/
def dualAction (p : DeterminantComparison.Group) :
    Module.Dual ℂ Rect →ₗ[ℂ] Module.Dual ℂ Rect where
  toFun L := L.comp (covariantAction p⁻¹).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficients_equivariant (p : DeterminantComparison.Group) (Y : Rect)
    (L : Module.Dual ℂ Rect) :
    ModeMatrixCoefficients.functionAction Index p (coefficients Index Y L) =
      coefficients Index Y (dualAction p L) := by
  funext m
  exact congrArg L (observable_action Index p⁻¹ Y m)

/-- Both right translations are constructed automorphisms of the actual mode orbit. -/
def rightPair (U : SU CarrierIndex) (V : SU FrameIndex) :
    ModeOrbit.Orbit Index ≃ ModeOrbit.Orbit Index :=
  (ModeFrameRight.rightEquiv Index V).trans (ModePhaseGeometry.rightEquiv Index U)

theorem observable_rightPair (U : SU CarrierIndex) (V : SU FrameIndex)
    (Y : Rect) (m : ModeOrbit.Orbit Index) :
    observable Index Y (rightPair Index U V m) =
      observable Index (transport U.val V.val Y) m := by
  change (ModePhaseGeometry.right Index U (ModeFrameRight.right Index V m)).val.fullFrame.val * Y *
    (ModePhaseGeometry.right Index U (ModeFrameRight.right Index V m)).val.frame.val.conjTranspose = _
  rw [ModePhaseGeometry.right_fullFrame, ModeFrameRight.right_fullFrame,
    ModeFrameRight.carrier_right_frame, ModeFrameRight.right_frame]
  change (m.val.fullFrame.val * U.val.val) * Y *
    (m.val.frame.val * V.val.val).conjTranspose =
    m.val.fullFrame.val * (U.val.val * Y * V.val.val.conjTranspose) * m.val.frame.val.conjTranspose
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem rightPair_act (U : SU CarrierIndex) (V : SU FrameIndex)
    (p : DeterminantComparison.Group) (m : ModeOrbit.Orbit Index) :
    rightPair Index U V (ModeOrbit.act Index p m) =
      ModeOrbit.act Index p (rightPair Index U V m) := by
  change ModePhaseGeometry.right Index U (ModeFrameRight.right Index V (ModeOrbit.act Index p m)) = _
  rw [ModeFrameRight.right_act, ModePhaseGeometry.right_act]
  rfl

def translate (U : SU CarrierIndex) (V : SU FrameIndex) :
    ModeMatrixCoefficients.Functions Index ≃ₗ[ℂ] ModeMatrixCoefficients.Functions Index where
  toFun f m := f (rightPair Index U V m)
  invFun f m := f ((rightPair Index U V).symm m)
  left_inv f := by funext m; simp
  right_inv f := by funext m; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_coefficients (U : SU CarrierIndex) (V : SU FrameIndex)
    (Y : Rect) (L : Module.Dual ℂ Rect) :
    translate Index U V (coefficients Index Y L) =
      coefficients Index (transport U.val V.val Y) L := by
  funext m
  exact congrArg L (observable_rightPair Index U V Y m)

theorem translate_equivariant (U : SU CarrierIndex) (V : SU FrameIndex)
    (p : DeterminantComparison.Group) (f : ModeMatrixCoefficients.Functions Index) :
    translate Index U V (ModeMatrixCoefficients.functionAction Index p f) =
      ModeMatrixCoefficients.functionAction Index p (translate Index U V f) := by
  funext m
  exact congrArg f (rightPair_act Index U V p⁻¹ m).symm

theorem translate_seed_one (L : Module.Dual ℂ Rect) :
    translate Index leftShift 1 (coefficients Index (rectangularSeed 0) L) =
      coefficients Index (rectangularSeed 1) L := by
  rw [translate_coefficients]
  exact congrArg (fun Y => coefficients Index Y L) seed_one_from_zero

theorem translate_seed_two (L : Module.Dual ℂ Rect) :
    translate Index leftShift rightShift (coefficients Index (rectangularSeed 0) L) =
      coefficients Index (rectangularSeed 2) L := by
  rw [translate_coefficients, seed_two_from_zero]

theorem component_invariant (p : DeterminantComparison.Group) (Y : Rect)
    (f : ModeMatrixCoefficients.Functions Index) (hf : f ∈ Component Index Y) :
    ModeMatrixCoefficients.functionAction Index p f ∈ Component Index Y := by
  obtain ⟨L, rfl⟩ := hf
  exact ⟨dualAction p L, (coefficients_equivariant Index p Y L).symm⟩

/-- The restriction of the existing comparison pullback to these actual functions. -/
def componentAction (Y : Rect) (p : DeterminantComparison.Group) :
    Component Index Y ≃ₗ[ℂ] Component Index Y where
  toFun f := ⟨ModeMatrixCoefficients.functionAction Index p f.val,
    component_invariant Index p Y f.val f.property⟩
  invFun f := ⟨ModeMatrixCoefficients.functionAction Index p⁻¹ f.val,
    component_invariant Index p⁻¹ Y f.val f.property⟩
  left_inv f := by
    apply Subtype.ext
    change ModeMatrixCoefficients.functionRepresentation Index p⁻¹
      (ModeMatrixCoefficients.functionRepresentation Index p f.val) = f.val
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv f := by
    apply Subtype.ext
    change ModeMatrixCoefficients.functionRepresentation Index p
      (ModeMatrixCoefficients.functionRepresentation Index p⁻¹ f.val) = f.val
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' z f := Subtype.ext (map_smul _ _ _)

def componentRepresentation (Y : Rect) :
    DeterminantComparison.Group →* (Component Index Y ≃ₗ[ℂ] Component Index Y) where
  toFun := componentAction Index Y
  map_one' := by
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    exact LinearEquiv.congr_fun
      (map_one (ModeMatrixCoefficients.functionRepresentation Index)) f.val
  map_mul' p r := by
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    exact LinearEquiv.congr_fun
      (map_mul (ModeMatrixCoefficients.functionRepresentation Index) p r) f.val

/-- Nonzero is checked for every chosen seed, not imposed on mode data. -/
def dualEquiv (Y : Rect) (hY : Y ≠ 0) :
    Module.Dual ℂ Rect ≃ₗ[ℂ] Component Index Y :=
  LinearEquiv.ofInjective (coefficients Index Y) (coefficients_injective Index Y hY)

@[simp] theorem dualEquiv_val (Y : Rect) (hY : Y ≠ 0) (L : Module.Dual ℂ Rect) :
    (dualEquiv Index Y hY L).val = coefficients Index Y L := rfl

theorem dualEquiv_equivariant (Y : Rect) (hY : Y ≠ 0)
    (p : DeterminantComparison.Group) (L : Module.Dual ℂ Rect) :
    dualEquiv Index Y hY (dualAction p L) =
      componentAction Index Y p (dualEquiv Index Y hY L) := by
  apply Subtype.ext
  exact (coefficients_equivariant Index p Y L).symm

/-- All nonzero seeds give the same comparison representation on scalar coefficients. -/
def componentEquiv (Y Z : Rect) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    Component Index Y ≃ₗ[ℂ] Component Index Z :=
  (dualEquiv Index Y hY).symm.trans (dualEquiv Index Z hZ)

theorem componentEquiv_equivariant (Y Z : Rect) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (p : DeterminantComparison.Group) (f : Component Index Y) :
    componentEquiv Index Y Z hY hZ (componentAction Index Y p f) =
      componentAction Index Z p (componentEquiv Index Y Z hY hZ f) := by
  obtain ⟨L, rfl⟩ := (dualEquiv Index Y hY).surjective f
  rw [← dualEquiv_equivariant]
  change dualEquiv Index Z hZ ((dualEquiv Index Y hY).symm
      (dualEquiv Index Y hY (dualAction p L))) =
    componentAction Index Z p (dualEquiv Index Z hZ ((dualEquiv Index Y hY).symm
      (dualEquiv Index Y hY L)))
  simp only [LinearEquiv.symm_apply_apply]
  exact dualEquiv_equivariant Index Z hZ p L

theorem component_dimension (Y : Rect) (hY : Y ≠ 0) :
    Module.finrank ℂ (Component Index Y) = 6 := by
  rw [← (dualEquiv Index Y hY).finrank_eq, Subspace.dual_finrank_eq]
  exact congrArg Prod.fst FullModeSectors.placement_dimensions

abbrev PhaseComponent (k : Fin 3) := Component Index (rectangularSeed k)

def copyEquiv (j k : Fin 3) : PhaseComponent Index j ≃ₗ[ℂ] PhaseComponent Index k :=
  componentEquiv Index _ _ (rectangularSeed_nonzero j) (rectangularSeed_nonzero k)

theorem copy_equivariant (j k : Fin 3) (p : DeterminantComparison.Group)
    (f : PhaseComponent Index j) :
    copyEquiv Index j k (componentAction Index (rectangularSeed j) p f) =
      componentAction Index (rectangularSeed k) p (copyEquiv Index j k f) :=
  componentEquiv_equivariant Index _ _ _ _ p f

theorem phase_component_dimension (k : Fin 3) :
    Module.finrank ℂ (PhaseComponent Index k) = 6 :=
  component_dimension Index _ (rectangularSeed_nonzero k)

theorem successor_phase (k : Fin 3) (f : PhaseComponent Index k)
    (m : ModeOrbit.Orbit Index) :
    f.val (ModeOrbit.successor Index m) = ModePhaseMatrices.phase k * f.val m := by
  obtain ⟨L, hL⟩ := f.property
  rw [← hL]
  change L (observable Index (rectangularSeed k) (ModeOrbit.successor Index m)) = _
  rw [observable_successor, rectangularSeed_phase]
  change L (m.val.fullFrame.val * (ModePhaseMatrices.phase k • rectangularSeed k) *
    m.val.frame.val.conjTranspose) = _
  rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]
  rfl

/-- Three explicitly selected nontrivial phase copies. This is an existence result. -/
def combine : ((k : Fin 3) → PhaseComponent Index k) →ₗ[ℂ]
    ModeMatrixCoefficients.Functions Index where
  toFun f := (f 0).val + (f 1).val + (f 2).val
  map_add' f g := by ext m; simp; ring
  map_smul' z f := by ext m; simp; ring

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

/-- Forward rectangular covariance has the calculated circle character. -/
theorem covering_covariant (x : RankPairQuotient.Cover) (Y : Rect) :
    transport (RankPairQuotient.cover x).val.1 (RankPairQuotient.cover x).val.2 Y =
      ((x.2.2 : ℂ)^2 * star ((x.2.2 : ℂ)^3)) • transport x.1.val x.2.1.val Y := by
  change (((x.2.2 ^ 2 : Circle) : ℂ) • 1 * x.1.val.val) * Y *
    ((((x.2.2 ^ 3 : Circle) : ℂ) • 1 * x.2.1.val.val).conjTranspose) = _
  simp [transport, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm]

/-- Covariant circle weight -1 becomes weight +1 on scalar coefficient functions. -/
theorem dual_covering (x : RankPairQuotient.Cover) (L : Module.Dual ℂ Rect) (Y : Rect) :
    dualAction (RankPairQuotient.cover x) L Y =
      (x.2.2 : ℂ) * L (transport x.1.val⁻¹ x.2.1.val⁻¹ Y) := by
  change L (transport (RankPairQuotient.cover x)⁻¹.val.1
    (RankPairQuotient.cover x)⁻¹.val.2 Y) = _
  rw [← map_inv, covering_covariant, map_smul, observable_weight]
  simp only [Prod.snd_inv, Prod.fst_inv, zpow_neg_one, Circle.coe_inv, inv_inv, smul_eq_mul]
  rfl

end Particles.BifundamentalCopies
