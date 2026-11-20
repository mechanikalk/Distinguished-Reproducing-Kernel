import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebraic core of PDF Theorem 7.3. The full unitary group map and quotient now live in
`RankPairQuotient` and `ProductConvention`; `SharedCarrierFrame` connects the
character to the existing construction. These scalar lemmas remain usable alone. -/
namespace Particles.DeterminantLock
open Matrix

def locked (U : Matrix (Fin 3) (Fin 3) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  U.det * V.det = 1

theorem scalar_map_locked (A : Matrix (Fin 3) (Fin 3) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (hz : z ≠ 0)
    (hA : A.det = 1) (hB : B.det = 1) :
    locked ((z^2) • A) ((z⁻¹^3) • B) := by
  simp only [locked, det_smul, Fintype.card_fin, hA, hB, mul_one]
  field_simp

theorem central_kernel_witness (z : ℂ) (hz : z^6 = 1) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := (z⁻¹^2) • 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := (z^3) • 1
    A.det = 1 ∧ B.det = 1 ∧ (z^2) • A = 1 ∧ (z⁻¹^3) • B = 1 := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  dsimp
  constructor
  · simp only [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul]
    norm_num
    exact hz
  constructor
  · simp only [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul]
    exact hz
  constructor
  · rw [smul_smul]
    have h : z^2 * z⁻¹^2 = 1 := by field_simp
    rw [h, one_smul]
  · rw [smul_smul]
    have h : z⁻¹^3 * z^3 = 1 := by field_simp
    rw [h, one_smul]

/-- Necessity of the sixth-root condition for a kernel element. -/
theorem kernel_phase_sixth_root (A : Matrix (Fin 3) (Fin 3) ℂ)
    (z : ℂ) (hA : A.det = 1) (h : (z^2) • A = 1) : z^6 = 1 := by
  have hd := congrArg Matrix.det h
  simpa [det_smul, hA, ← pow_mul] using hd

end Particles.DeterminantLock
