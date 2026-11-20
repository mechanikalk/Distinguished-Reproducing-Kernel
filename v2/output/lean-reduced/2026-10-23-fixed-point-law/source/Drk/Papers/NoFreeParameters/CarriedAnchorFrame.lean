import Drk.Papers.NoFreeParameters.CommutatorSelection
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Finite algebra of the CH2 frame reconstructed from its unit tangent direction
and carried determinant phase. The companion is calculated, not supplied as
an independent second vector. Its frame is unitary, has the prescribed
determinant, and supplies the existing full tangent commutator with square -I.

The unit-vector hypothesis uses the sum of the two coordinate norm squares:
this is the Euclidean C2 norm, not the sup norm of a bare function type.
The geometric identification of a coherent anchor with this determinant phase
is source-backed in `dual-and-restricted-realizations.tex`, but is not proved
here. This module assumes dimension two; it neither selects that dimension
nor identifies the frame flow with the complete DRK successor.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CarriedAnchorFrame

open Matrix CommutatorSelection

/-- The determinant datum and first vector calculate the second vector. -/
-- Review role: SUPPORT | CarriedAnchorFrame.companion
def companion (δ : ℂ) (ν : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-δ * star (ν 1), δ * star (ν 0)]

/-- Columns are the original vector and its calculated companion. -/
-- Review role: SUPPORT | CarriedAnchorFrame.frame
def frame (δ : ℂ) (ν : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ν 0, companion δ ν 0; ν 1, companion δ ν 1]

private theorem coordinate_unit {ν : Fin 2 → ℂ}
    (hν : ∑ i, Complex.normSq (ν i) = 1) :
    star (ν 0) * ν 0 + star (ν 1) * ν 1 = 1 := by
  have h : ((Complex.normSq (ν 0) + Complex.normSq (ν 1) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by simpa only [Fin.sum_univ_two] using hν)
  simpa only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
    Complex.star_def] using h

/-- Orthogonality is a direct consequence of the companion formula. -/
-- Review role: BRIDGE | CarriedAnchorFrame.companion_orthogonal
theorem companion_orthogonal (δ : ℂ) (ν : Fin 2 → ℂ) :
    ∑ i, star (ν i) * companion δ ν i = 0 := by
  simp only [Fin.sum_univ_two, companion, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- A unit determinant phase preserves the length of the companion. -/
-- Review role: BRIDGE | CarriedAnchorFrame.companion_normSq
theorem companion_normSq {δ : ℂ} {ν : Fin 2 → ℂ}
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    ∑ i, Complex.normSq (companion δ ν i) = 1 := by
  have hd : Complex.normSq δ = 1 := by rw [Complex.normSq_eq_norm_sq, hδ]; norm_num
  simpa [companion, Fin.sum_univ_two, map_mul, hd, add_comm] using hν

/-- The carried determinant phase is retained exactly. -/
-- Review role: BRIDGE | CarriedAnchorFrame.frame_det
theorem frame_det (δ : ℂ) {ν : Fin 2 → ℂ}
    (hν : ∑ i, Complex.normSq (ν i) = 1) : (frame δ ν).det = δ := by
  have hn := coordinate_unit hν
  simp only [frame, Matrix.det_fin_two, companion, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    _ = δ * (star (ν 0) * ν 0 + star (ν 1) * ν 1) := by ring
    _ = δ := by rw [hn, mul_one]

/-- Orthogonality and the prescribed determinant determine the companion
uniquely. In particular, there is no additional choice of its phase. -/
-- Review role: BRIDGE | CarriedAnchorFrame.companion_unique
theorem companion_unique (δ : ℂ) {ν m : Fin 2 → ℂ}
    (hν : ∑ i, Complex.normSq (ν i) = 1)
    (ho : ∑ i, star (ν i) * m i = 0)
    (hdet : (!![ν 0, m 0; ν 1, m 1]).det = δ) :
    m = companion δ ν := by
  have hn := coordinate_unit hν
  simp only [Fin.sum_univ_two] at ho
  rw [Matrix.det_fin_two] at hdet
  change ν 0 * m 1 - m 0 * ν 1 = δ at hdet
  ext i
  fin_cases i
  · change m 0 = -δ * star (ν 1)
    calc
      _ = (star (ν 0) * ν 0 + star (ν 1) * ν 1) * m 0 := by rw [hn, one_mul]
      _ = ν 0 * (star (ν 0) * m 0 + star (ν 1) * m 1) -
          star (ν 1) * (ν 0 * m 1 - m 0 * ν 1) := by ring
      _ = -δ * star (ν 1) := by rw [ho, hdet]; ring
  · change m 1 = δ * star (ν 0)
    calc
      _ = (star (ν 0) * ν 0 + star (ν 1) * ν 1) * m 1 := by rw [hn, one_mul]
      _ = ν 1 * (star (ν 0) * m 0 + star (ν 1) * m 1) +
          star (ν 0) * (ν 0 * m 1 - m 0 * ν 1) := by ring
      _ = δ * star (ν 0) := by rw [ho, hdet]; ring

/-- The two calculated columns form an orthonormal complex frame. -/
-- Review role: BRIDGE | CarriedAnchorFrame.frame_unitary
theorem frame_unitary {δ : ℂ} {ν : Fin 2 → ℂ}
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    (frame δ ν).conjTranspose * frame δ ν = 1 := by
  have hn := coordinate_unit hν
  have hm := coordinate_unit (companion_normSq hδ hν)
  have ho := companion_orthogonal δ ν
  simp only [Fin.sum_univ_two] at ho
  have ho' := congrArg star ho
  simp only [star_add, StarMul.star_mul, star_star, star_zero] at ho'
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [frame, Matrix.mul_apply, Fin.sum_univ_two] using hn
  · simpa [frame, Matrix.mul_apply, Fin.sum_univ_two] using ho
  · simpa [frame, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using ho'
  · simpa [frame, Matrix.mul_apply, Fin.sum_univ_two] using hm

/-- Orthogonality makes the existing pair block traceless; no trace premise. -/
-- Review role: BRIDGE | CarriedAnchorFrame.pairBlock_trace
theorem pairBlock_trace (δ : ℂ) (ν : Fin 2 → ℂ) :
    (pairBlock ν (companion δ ν)).trace = 0 := by
  simp [pairBlock, companion, Matrix.trace, Fin.sum_univ_two]
  ring

/-- The existing intrinsic tangent correction vanishes by calculation. -/
-- Review role: BRIDGE | CarriedAnchorFrame.tangentGenerator_eq_pairBlock
theorem tangentGenerator_eq_pairBlock (δ : ℂ) (ν : Fin 2 → ℂ) :
    tangentGenerator ν (companion δ ν) = pairBlock ν (companion δ ν) := by
  simp [tangentGenerator, pairBlock_trace]

private def quarter : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private theorem quarter_square : quarter * quarter = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarter, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pairBlock_frame (δ : ℂ) (ν : Fin 2 → ℂ) :
    pairBlock ν (companion δ ν) =
      frame δ ν * quarter * (frame δ ν).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairBlock, frame, quarter, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

/-- The full pair block has its quadratic on the complete C2 carrier. -/
-- Review role: BRIDGE | CarriedAnchorFrame.pairBlock_square
theorem pairBlock_square {δ : ℂ} {ν : Fin 2 → ℂ}
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    pairBlock ν (companion δ ν) * pairBlock ν (companion δ ν) = -1 := by
  have hF := frame_unitary hδ hν
  have hF' := mul_eq_one_comm.mp hF
  rw [pairBlock_frame]
  calc
    _ = frame δ ν * quarter * ((frame δ ν).conjTranspose * frame δ ν) *
        quarter * (frame δ ν).conjTranspose := by noncomm_ring
    _ = frame δ ν * (quarter * quarter) * (frame δ ν).conjTranspose := by
      rw [hF]
      simp only [mul_one, mul_assoc]
    _ = -1 := by rw [quarter_square]; simpa using congrArg Neg.neg hF'

/-- The same established tangentGenerator, including its trace term, squares
to -I. No separately supplied return generator or scalar quadratic is used. -/
-- Review role: BRIDGE | CarriedAnchorFrame.tangentGenerator_square
theorem tangentGenerator_square {δ : ℂ} {ν : Fin 2 → ℂ}
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    tangentGenerator ν (companion δ ν) * tangentGenerator ν (companion δ ν) = -1 := by
  rw [tangentGenerator_eq_pairBlock]
  exact pairBlock_square hδ hν

end Drk.FPL.CarriedAnchorFrame
