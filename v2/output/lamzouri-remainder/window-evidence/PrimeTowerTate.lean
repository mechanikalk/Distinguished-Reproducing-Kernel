import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

/-!
# A cubic symmetry on a 3-adic lattice is visible at level three

The argument holds in every finite rank. For M = I + 3Y, cubic
expansion gives M³ − I = 9Y(I + 3Y + 3Y²). The last factor is a
unit by its reduction, and multiplication by 9 is injective.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev tateRed : Matrix ι ι ℤ_[3] →+* Matrix ι ι (ZMod 3) :=
  (PadicInt.toZMod (p := 3)).mapMatrix

private theorem reduction_unit (U : Matrix ι ι ℤ_[3]) (hu : tateRed U = 1) :
    IsUnit U := by
  apply U.isUnit_iff_isUnit_det.mpr
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    RingHom.map_det]
  change (tateRed U).det ≠ 0
  rw [hu, Matrix.det_one]
  exact one_ne_zero

private theorem tate_kernel (X : Matrix ι ι ℤ_[3]) (hx : tateRed X = 0) :
    ∃ Y : Matrix ι ι ℤ_[3], X = 3 * Y := by
  have he (i j : ι) : (3 : ℤ_[3]) ∣ X i j := by
    have hz : X i j ∈ RingHom.ker (PadicInt.toZMod (p := 3)) := by
      rw [RingHom.mem_ker]
      exact congrArg (fun Z => Z i j) hx
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at hz
    exact hz
  choose Y hY using he
  refine ⟨Matrix.of Y, ?_⟩
  rw [show (3 : Matrix ι ι ℤ_[3]) = ((3:ℕ) : Matrix ι ι ℤ_[3]) by simp,
    ← nsmul_eq_mul]
  ext i j
  rw [Matrix.smul_apply, nsmul_eq_mul, Matrix.of_apply]
  exact hY _ _

private theorem nine_cancel (Y : Matrix ι ι ℤ_[3]) (h : 9 * Y = 0) : Y = 0 := by
  rw [show (9 : Matrix ι ι ℤ_[3]) = ((9:ℕ) : Matrix ι ι ℤ_[3]) by simp,
    ← nsmul_eq_mul] at h
  ext i j
  have he := congrArg (fun Z => Z i j) h
  change ((9 : ℕ) • Y) i j = 0 at he
  rw [Matrix.smul_apply, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem tate_cubic_identity (M : Matrix ι ι ℤ_[3]) (hM : M^3 = 1)
    (hred : tateRed M = 1) : M = 1 := by
  obtain ⟨Y,hy⟩ := tate_kernel (M-1) (by rw [map_sub, hred, map_one, sub_self])
  have he : M = 1 + 3*Y := by rw [← hy]; abel
  let U := 1 + 3*Y + 3*Y^2
  have hu : IsUnit U := by
    apply reduction_unit
    have h3 : (3 : Matrix ι ι (ZMod 3)) = 0 := by
      have hz : ((3:ℕ) : Matrix ι ι (ZMod 3)) = 0 := by
        rw [← Matrix.diagonal_natCast, ZMod.natCast_self, Matrix.diagonal_zero]
      simpa using hz
    simp only [U, map_add, map_one, map_mul, map_ofNat, h3, zero_mul, add_zero]
  have h : 9*Y*U = 0 := by
    calc
      _ = M^3 - 1 := by rw [he]; unfold U; noncomm_ring
      _ = _ := by rw [hM, sub_self]
  rw [nine_cancel Y (hu.mul_left_eq_zero.mp h),mul_zero] at hy
  exact sub_eq_zero.mp hy

theorem tate_nontrivial_reduction (M : Matrix ι ι ℤ_[3]) (hM : M^3 = 1)
    (hne : M ≠ 1) : tateRed M ≠ 1 :=
  fun h => hne (tate_cubic_identity M hM h)

end CompactDualSpectrum.GridComparison.P256.Hesse
end

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tate_cubic_identity
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tate_nontrivial_reduction
