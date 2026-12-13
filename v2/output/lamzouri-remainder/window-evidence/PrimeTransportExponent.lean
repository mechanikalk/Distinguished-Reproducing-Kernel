import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# A common exponent for two-dimensional automorphisms modulo powers of three

Reduction modulo three lands in a group of order 48. Each further cubing
moves a matrix congruent to the identity one level deeper in the congruence
filtration. The exponent below need not be minimal.
-/

namespace CompactDualSpectrum.Transport

private theorem exponent_mod_three (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hM : IsUnit M) :
    M ^ 48 = 1 := by
  have hcard : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 3) 2, ZMod.card, Fin.prod_univ_two]
    decide
  have h : hM.unit ^ 48 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one'
  simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] using
    congrArg Units.val h

/-- No commutativity of the ring is needed for this lift. -/
private theorem lift_cube {R : Type*} [Ring R] (X : R) (r : ℕ) :
    ∃ Y : R, (1 + 3 * X) ^ (3 ^ r) = 1 + 3 ^ (r + 1) * Y := by
  induction r with
  | zero => exact ⟨X, by simp⟩
  | succ r ih =>
    obtain ⟨Y, hY⟩ := ih
    let Z := 3 ^ r * Y
    have hZ : 3 ^ (r + 1) * Y = 3 * Z := by rw [pow_succ', mul_assoc]
    have hcube : (1 + 3 * Z) ^ 3 = 1 + 3 * (3 * Z) * (1 + 3 * Z + 3 * Z ^ 2) := by
      noncomm_ring
    refine ⟨Y * (1 + 3 * Z + 3 * Z ^ 2), ?_⟩
    rw [pow_succ (3 : ℕ) r, pow_mul, hY, hZ, hcube,
      pow_succ' (3 : R) (r + 1), ← mul_assoc _ Y, mul_assoc _ _ Y, hZ]

/-- The kernel of entrywise reduction consists of multiples of three. -/
private theorem reduction_kernel {r : ℕ} (ρ : ZMod (3^(r+1)) →+* ZMod 3)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (3^(r+1)))) (h : ρ.mapMatrix A = 0) :
    ∃ Y, A = 3 * Y := by
  have he (i j : Fin 2) : ∃ y, A i j = 3 * y := by
    have hij : ρ (A i j) = 0 := congrArg (fun B => B i j) h
    obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective (A i j)
    rw [← ha, map_natCast, ZMod.natCast_eq_zero_iff] at hij
    obtain ⟨b, hb⟩ := hij
    exact ⟨b, by rw [← ha, hb, Nat.cast_mul, Nat.cast_ofNat]⟩
  choose Y hY using he
  refine ⟨Matrix.of Y, ?_⟩
  have hn : (3 : ℕ) • Matrix.of Y = 3 * Matrix.of Y := by rw [nsmul_eq_mul, Nat.cast_ofNat]
  rw [← hn]
  ext i j
  rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.of_apply]
  exact hY i j

/-- A uniform power killing every invertible two-by-two matrix at level r+1. -/
theorem matrix_exponent (r : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (3^(r+1))))
    (hM : IsUnit M) : M ^ (48 * 3^r) = 1 := by
  let ρ := ZMod.castHom (show 3 ∣ 3^(r+1) by rw [pow_succ]; exact dvd_mul_left _ _) (ZMod 3)
  have hred : ρ.mapMatrix (M ^ 48 - 1) = 0 := by
    rw [map_sub, map_pow, map_one, exponent_mod_three _ (hM.map ρ.mapMatrix), sub_self]
  obtain ⟨X, hX⟩ := reduction_kernel ρ _ hred
  obtain ⟨Y, hY⟩ := lift_cube X r
  have hz : (3 : Matrix (Fin 2) (Fin 2) (ZMod (3^(r+1)))) ^ (r+1) = 0 := by
    have hh : (↑(3^(r+1) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (3^(r+1)))) = 0 := by
      rw [← Matrix.diagonal_natCast, ZMod.natCast_self, Matrix.diagonal_zero]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  rw [pow_mul, sub_eq_iff_eq_add'.mp hX, hY, hz, zero_mul, add_zero]

/-- Determinant formulation of the same bound. -/
theorem matrix_exponent_det (r : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (3^(r+1))))
    (hd : IsUnit M.det) : M ^ (48 * 3^r) = 1 :=
  matrix_exponent r M (M.isUnit_iff_isUnit_det.mpr hd)

#print axioms matrix_exponent
#print axioms matrix_exponent_det

end CompactDualSpectrum.Transport
