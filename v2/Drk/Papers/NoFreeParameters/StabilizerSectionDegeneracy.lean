import Drk.Papers.NoFreeParameters.SectionFrameReconstruction
import Drk.Papers.NoFreeParameters.SymmetricCandidateStates
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
First-jet degeneracy forced by the one-anchor stabilizer in arbitrary dimension.

For n > 2, a determinant-one double sign flip fixes the anchor and reverses any
chosen transverse coordinate. A raw section fixed by every anchor stabilizer
therefore restricts to an even function along that coordinate. Its derivative
at the origin is zero, so the existing spatial decoder has only an anchor
component. This uses no kernel-section representation, prescribed label map,
or differentiability premise. The total derivative convention also covers a
nondifferentiable restriction; it does not establish differentiability.

Every ordered frame decoded from such fixed sections is consequently singular.
An application to a reproductive output still has to derive fixedness of its
actual sections and nondegeneracy of this same decoded frame.
-/

noncomputable section
namespace Drk.FPL.StabilizerSectionDegeneracy

open Matrix KernelSectionTransport SymmetricCandidateStates SectionFrameReconstruction

/-- A complex-valued even function has zero total derivative at the origin,
including the nondifferentiable case covered by the definition of deriv. -/
-- Review role: SUPPORT | StabilizerSectionDegeneracy.deriv_zero_of_even
theorem deriv_zero_of_even (f : ℝ → ℂ) (heven : ∀ t, f (-t) = f t) :
    deriv f 0 = 0 := by
  have hfun : (fun t => f (-t)) = f := funext heven
  have h := deriv_comp_neg (f := f) (x := (0 : ℝ))
  rw [hfun, neg_zero] at h
  exact CharZero.neg_eq_self_iff.mp h.symm

/-- There is a special-unitary anchor stabilizer whose adjoint reverses a
specified transverse coordinate. Its second sign flip keeps determinant one. -/
-- Review role: SUPPORT | StabilizerSectionDegeneracy.exists_coordinate_reversing_stabilizer
theorem exists_coordinate_reversing_stabilizer {n : ℕ} (hn : 2 < n)
    (a j : Fin n) (hja : j ≠ a) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 ∧ U.det = 1 ∧
      U.mulVec (coordinateAnchor a) = coordinateAnchor a ∧
      U.conjTranspose.mulVec (coordinateAnchor j) = -coordinateAnchor j := by
  classical
  obtain ⟨k, hka, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt a j hn
  let d : Fin n → ℂ := fun i =>
    (if i = j then -1 else 1) * (if i = k then -1 else 1)
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · change (Matrix.diagonal d).conjTranspose * Matrix.diagonal d = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hd : (fun i => star (d i) * d i) = fun _ => (1 : ℂ) := by
      funext i
      dsimp [d]
      split_ifs <;> norm_num
    change (Matrix.diagonal (fun i => star (d i) * d i)) = 1
    rw [hd, Matrix.diagonal_one]
  · change (Matrix.diagonal d).det = 1
    rw [Matrix.det_diagonal]
    change (∏ i, ((if i = j then (-1 : ℂ) else 1) *
      (if i = k then -1 else 1))) = 1
    rw [Finset.prod_mul_distrib]
    simp
  · funext i
    change (Matrix.diagonal d).mulVec (coordinateAnchor a) i = coordinateAnchor a i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = a
    · subst i
      simp [d, coordinateAnchor, Ne.symm hja, Ne.symm hka]
    · simp [coordinateAnchor, hi]
  · funext i
    change (Matrix.diagonal d).conjTranspose.mulVec (coordinateAnchor j) i =
      (-coordinateAnchor j) i
    rw [Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
    by_cases hi : i = j
    · subst i
      simp [d, coordinateAnchor, Ne.symm hkj]
    · simp [coordinateAnchor, hi]

/-- Stabilizer invariance of the complete raw section annihilates each
transverse spatial first jet. The proof never differentiates a limit. -/
-- Review role: BRIDGE | StabilizerSectionDegeneracy.transverse_label_zero
theorem transverse_label_zero {n : ℕ} (hn : 2 < n) (a : Fin n) (p : ℕ)
    (f : (Fin n → ℂ) → ℂ)
    (hfixed : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a → pullback U f = f)
    (j : Fin n) (hja : j ≠ a) : labelFromSection p f j = 0 := by
  obtain ⟨U, hU, hdet, hanchor, hreverse⟩ :=
    exists_coordinate_reversing_stabilizer hn a j hja
  have heven : ∀ t : ℝ, f ((-t) • coordinateAnchor j) = f (t • coordinateAnchor j) := by
    intro t
    have h := congrFun (hfixed U hU hdet hanchor) (t • coordinateAnchor j)
    change f (U.conjTranspose.mulVec (t • coordinateAnchor j)) =
      f (t • coordinateAnchor j) at h
    rw [Matrix.mulVec_smul, hreverse, smul_neg, ← neg_smul] at h
    exact h
  have hd := deriv_zero_of_even (fun t : ℝ => f (t • coordinateAnchor j)) heven
  change (1 / (p : ℂ)) * star (deriv (fun t : ℝ => f (t • coordinateAnchor j)) 0) = 0
  rw [hd, star_zero, mul_zero]

/-- The decoded label of an invariant raw section is exactly its anchor
component. No explicit kernel section or smoothness certificate is required. -/
-- Review role: BRIDGE | StabilizerSectionDegeneracy.label_eq_anchor_of_stabilizer_fixed
theorem label_eq_anchor_of_stabilizer_fixed {n : ℕ} (hn : 2 < n)
    (a : Fin n) (p : ℕ) (f : (Fin n → ℂ) → ℂ)
    (hfixed : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a → pullback U f = f) :
    labelFromSection p f = (labelFromSection p f a) • coordinateAnchor a := by
  funext j
  by_cases hja : j = a
  · subst j
    simp [coordinateAnchor]
  · rw [transverse_label_zero hn a p f hfixed j hja]
    simp [coordinateAnchor, hja]

/-- A whole ordered family of stabilizer-fixed raw sections decodes to a
singular frame. This concerns the specified decoder, not ambient metric rank. -/
-- Review role: BRIDGE | StabilizerSectionDegeneracy.frame_det_zero_of_stabilizer_fixed
theorem frame_det_zero_of_stabilizer_fixed {n : ℕ} (hn : 2 < n)
    (a : Fin n) (p : ℕ) (f : Fin n → ((Fin n → ℂ) → ℂ))
    (hfixed : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∀ j, pullback U (f j) = f j) :
    (frameFromSections p f).det = 0 := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hframe : frameFromSections p f =
      Matrix.vecMulVec (coordinateAnchor a) (fun j => labelFromSection p (f j) a) := by
    ext row col
    change labelFromSection p (f col) row =
      coordinateAnchor a row * labelFromSection p (f col) a
    have hc := congrFun (label_eq_anchor_of_stabilizer_fixed hn a p (f col)
      (fun U hU hdet hanchor => hfixed U hU hdet hanchor col)) row
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using hc
  rw [hframe]
  exact Matrix.det_vecMulVec _ _

end Drk.FPL.StabilizerSectionDegeneracy
