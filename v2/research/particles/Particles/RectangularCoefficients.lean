import Particles.FullFrameBifundamental
import Particles.ModeFrameRight
import Particles.ColorMatrixSpan
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Scalar coefficients of the rectangular observable on actual modes.  The
existing mode construction detects every dual vector for each nonzero seed. -/
noncomputable section
set_option autoImplicit false
namespace Particles.RectangularCoefficients
open Particles.UnitaryTools Particles.FullFrameBifundamental

abbrev FrameMat := Matrix FrameIndex FrameIndex ℂ
abbrev Bilinear := Square →ₗ[ℂ] FrameMat →ₗ[ℂ] ℂ

variable (Index : Type*)

def coefficients (Y : Rect) : Module.Dual ℂ Rect →ₗ[ℂ]
    ModeMatrixCoefficients.Functions Index where
  toFun L m := L (observable Index Y m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Component (Y : Rect) : Submodule ℂ (ModeMatrixCoefficients.Functions Index) :=
  LinearMap.range (coefficients Index Y)

/-- Both frames are taken from the actual reconstructed mode witness. -/
theorem realize_frames (W : SU CarrierIndex) (F : U FrameIndex) :
    (FullModeCoordinates.realize Index W F 0).val.fullFrame.val =
      W.val.val * (SharedCarrierFrame.carrier F).val ∧
    (FullModeCoordinates.realize Index W F 0).val.frame = F := by
  constructor
  · change (W.val * ModeReconstruction.fullFrame true Index
      (FullModeCoordinates.stateWith Index F 0)).val = _
    rw [ModeReconstruction.fullFrame, FullModeCoordinates.frame_stateWith]
    rfl
  · exact FullModeCoordinates.frame_stateWith Index F 0

/-- A bilinear expression in H and F-adjoint is determined by actual modes;
the determinant compatibility of those frames is not an extra hypothesis. -/
theorem bilinear_detect (T : Bilinear)
    (h : ∀ m : ModeOrbit.Orbit Index,
      T m.val.fullFrame.val m.val.frame.val.conjTranspose = 0)
    (M : Square) (N : FrameMat) : T M N = 0 := by
  have hW (B : U FrameIndex) (A : Square) :
      T (A * (SharedCarrierFrame.carrier B).val) B.val.conjTranspose = 0 := by
    have hA : A ∈ Submodule.span ℂ
        (Set.range (fun U : SU CarrierIndex => U.val.val)) := by
      rw [ColorMatrixSpan.special_span]; trivial
    induction hA using Submodule.span_induction with
    | mem A hA =>
        obtain ⟨U, rfl⟩ := hA
        have hm := h (FullModeCoordinates.realize Index U B 0)
        rw [(realize_frames Index U B).1, (realize_frames Index U B).2] at hm
        exact hm
    | zero => simp only [Matrix.zero_mul, map_zero, LinearMap.zero_apply]
    | add A C _ _ hA hC =>
        simp only [Matrix.add_mul, map_add, LinearMap.add_apply, hA, hC, add_zero]
    | smul z A _ hA =>
        simp only [Matrix.smul_mul, map_smul, LinearMap.smul_apply, hA, smul_zero]
  have hB (B : U FrameIndex) (A : Square) : T A B.val.conjTranspose = 0 := by
    have hh := hW B (A * (SharedCarrierFrame.carrier B).val.conjTranspose)
    rw [Matrix.mul_assoc,
      show (SharedCarrierFrame.carrier B).val.conjTranspose *
        (SharedCarrierFrame.carrier B).val = 1 from
          (SharedCarrierFrame.carrier B).property.1,
      Matrix.mul_one] at hh
    exact hh
  have hN : N ∈ Submodule.span ℂ (Set.range (fun B : U FrameIndex => B.val)) := by
    rw [ColorMatrixSpan.unitary_span FrameIndex]; trivial
  induction hN using Submodule.span_induction with
  | mem N hN =>
      obtain ⟨B, rfl⟩ := hN
      simpa only [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose] using hB B⁻¹ M
  | zero => exact map_zero _
  | add A B _ _ hA hB => simp only [map_add, hA, hB, add_zero]
  | smul z A _ hA => simp only [map_smul, hA, smul_zero]

def sandwich (Y : Rect) (L : Module.Dual ℂ Rect) : Bilinear where
  toFun M :=
    { toFun := fun N => L (M * Y * N)
      map_add' N P := by rw [Matrix.mul_add, map_add]
      map_smul' z N := by simp only [Matrix.mul_smul, map_smul, RingHom.id_apply] }
  map_add' M P := by
    apply LinearMap.ext
    intro N
    change L ((M + P) * Y * N) = L (M * Y * N) + L (P * Y * N)
    simp only [Matrix.add_mul, map_add]
  map_smul' z M := by
    apply LinearMap.ext
    intro N
    change L ((z • M) * Y * N) = z • L (M * Y * N)
    simp only [Matrix.smul_mul, map_smul]

theorem coefficients_zero_sandwich (Y : Rect) (L : Module.Dual ℂ Rect)
    (h : coefficients Index Y L = 0) (M : Square) (N : FrameMat) :
    L (M * Y * N) = 0 := by
  apply bilinear_detect Index (sandwich Y L)
  intro m
  exact congrFun h m

/-- A nonzero rectangular seed generates all six matrix directions under the
two-sided matrix span already detected by actual modes. -/
theorem coefficients_eq_zero (Y : Rect) (hY : Y ≠ 0) (L : Module.Dual ℂ Rect)
    (h : coefficients Index Y L = 0) : L = 0 := by
  have hab : ∃ a b, Y a b ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hY (funext fun a => funext fun b => hn a b)
  obtain ⟨a, b, hab⟩ := hab
  have hs (i : CarrierIndex) (j : FrameIndex) : L (Matrix.single i j (1 : ℂ)) = 0 := by
    have hh := coefficients_zero_sandwich Index Y L h
      (Matrix.single i a 1) (Matrix.single b j 1)
    rw [Matrix.single_mul_mul_single, one_mul, mul_one] at hh
    have he : (Matrix.single i j (Y a b) : Rect) =
        Y a b • Matrix.single i j (1 : ℂ) := by simp
    rw [he, map_smul, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hab
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X, map_sum]
  simp only [map_sum]
  have hs' (i : CarrierIndex) (j : FrameIndex) : L (Matrix.single i j (X i j)) = 0 := by
    have he : (Matrix.single i j (X i j) : Rect) =
        X i j • Matrix.single i j (1 : ℂ) := by simp
    rw [he, map_smul, hs, smul_zero]
  simp only [hs', Finset.sum_const_zero, LinearMap.zero_apply]

theorem coefficients_injective (Y : Rect) (hY : Y ≠ 0) :
    Function.Injective (coefficients Index Y) := by
  intro L K h
  apply sub_eq_zero.mp
  apply coefficients_eq_zero Index Y hY (L - K)
  rw [map_sub, h, sub_self]

def dualEquiv (Y : Rect) (hY : Y ≠ 0) : Module.Dual ℂ Rect ≃ₗ[ℂ] Component Index Y :=
  LinearEquiv.ofInjective (coefficients Index Y) (coefficients_injective Index Y hY)

theorem component_dimension (Y : Rect) (hY : Y ≠ 0) :
    Module.finrank ℂ (Component Index Y) = 6 := by
  rw [← (dualEquiv Index Y hY).finrank_eq, Subspace.dual_finrank_eq]
  simp [Rect, Module.finrank_matrix]

abbrev SeedIndex := CarrierIndex × FrameIndex

/-- All six seeds, without discarding either repeated-phase channel. -/
def combineCoefficients : (SeedIndex → Module.Dual ℂ Rect) →ₗ[ℂ]
    ModeMatrixCoefficients.Functions Index where
  toFun L := ∑ ij, coefficients Index (basisSeed ij.1 ij.2) (L ij)
  map_add' L K := by simp [map_add, Finset.sum_add_distrib]
  map_smul' z L := by simp [map_smul, Finset.smul_sum]

def familySandwich (L : SeedIndex → Module.Dual ℂ Rect) : Bilinear :=
  ∑ ij, sandwich (basisSeed ij.1 ij.2) (L ij)

theorem combine_zero_sandwich (L : SeedIndex → Module.Dual ℂ Rect)
    (h : combineCoefficients Index L = 0) (M : Square) (N : FrameMat) :
    (∑ ij, L ij (M * basisSeed ij.1 ij.2 * N)) = 0 := by
  have hh := bilinear_detect Index (familySandwich L) (by
    intro m
    have hm := congrFun h m
    simpa only [combineCoefficients, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, coefficients, observable, familySandwich,
      LinearMap.sum_apply, sandwich, Pi.zero_apply] using hm) M N
  simpa only [familySandwich, LinearMap.sum_apply, sandwich,
    LinearMap.coe_mk, AddHom.coe_mk] using hh

private theorem basis_sandwich (M : Square) (N : FrameMat)
    (i : CarrierIndex) (j : FrameIndex) :
    (M * eigenCarrier.val.conjTranspose) * basisSeed i j * (eigenFrame.val * N) =
      M * Matrix.single i j (1 : ℂ) * N := by
  change (M * eigenCarrier.val.conjTranspose) *
    (eigenCarrier.val * Matrix.single i j (1 : ℂ) * eigenFrame.val.conjTranspose) *
      (eigenFrame.val * N) = _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc eigenCarrier.val.conjTranspose eigenCarrier.val,
    show eigenCarrier.val.conjTranspose * eigenCarrier.val = 1 from eigenCarrier.property.1,
    Matrix.one_mul,
    ← Matrix.mul_assoc eigenFrame.val.conjTranspose eigenFrame.val,
    show eigenFrame.val.conjTranspose * eigenFrame.val = 1 from eigenFrame.property.1,
    Matrix.one_mul]

private theorem isolate_seed (a r : CarrierIndex) (b s : FrameIndex) (ij : SeedIndex) :
    Matrix.single r a (1 : ℂ) * Matrix.single ij.1 ij.2 (1 : ℂ) *
      Matrix.single b s (1 : ℂ) =
        if ij = (a,b) then Matrix.single r s (1 : ℂ) else 0 := by
  rw [Matrix.single_mul_mul_single]
  by_cases hij : ij = (a,b)
  · subst ij; simp
  · have hn : ¬ (ij.1 = a ∧ ij.2 = b) := by
      intro he
      exact hij (Prod.ext he.1 he.2)
    simp [Matrix.single, hij, hn]
    rfl

/-- No linear relation between the six coefficient copies holds on actual modes. -/
theorem combineCoefficients_eq_zero (L : SeedIndex → Module.Dual ℂ Rect)
    (h : combineCoefficients Index L = 0) : L = 0 := by
  funext ab
  apply LinearMap.ext
  intro X
  have hs (r : CarrierIndex) (s : FrameIndex) : L ab (Matrix.single r s (1 : ℂ)) = 0 := by
    have hh := combine_zero_sandwich Index L h
      (Matrix.single r ab.1 (1 : ℂ) * eigenCarrier.val.conjTranspose)
      (eigenFrame.val * Matrix.single ab.2 s (1 : ℂ))
    simp only [basis_sandwich, isolate_seed, Prod.eta] at hh
    simpa only [apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hh
  rw [Matrix.matrix_eq_sum_single X, map_sum]
  simp only [map_sum]
  have hs' (r : CarrierIndex) (s : FrameIndex) : L ab (Matrix.single r s (X r s)) = 0 := by
    have he : (Matrix.single r s (X r s) : Rect) =
        X r s • Matrix.single r s (1 : ℂ) := by simp
    rw [he, map_smul, hs, smul_zero]
  simp only [hs', Finset.sum_const_zero, Pi.zero_apply, LinearMap.zero_apply]

theorem combineCoefficients_injective : Function.Injective (combineCoefficients Index) := by
  intro L K h
  apply sub_eq_zero.mp
  apply combineCoefficients_eq_zero Index
  rw [map_sub, h, sub_self]

end Particles.RectangularCoefficients
