import Drk.Papers.NoFreeParameters.ReturnReconstruction

/-!
For an arbitrary finite carrier return R, reconstruct its Hermitian part H
and skew-Hermitian part S from that same R. Exact return of either canonical
chart kernel is equivalent to the conjunction [H,S] = 0 and H² - S² = I.
Consequently, the union of failures of these two equations is exactly the
existence of a kernel defect, including a defect in every positive ball.

This exhausts Gram/kernel defects for the specified matrix action. It does
not assert that these are every DRK obstruction, that H is scalar, or that
S is the intrinsic generator of one displacement pair. No two-term form or
such generator identification is supplied as an input.
-/

noncomputable section
namespace Drk.FPL.ReturnObstructionUnion

open ReturnReconstruction KernelJetCarrier Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The adjoint is reconstructed from the same two parts as the return. -/
-- Review role: SUPPORT | ReturnObstructionUnion.adjoint_eq_parts
theorem adjoint_eq_parts (R : Matrix n n ℂ) :
    R.conjTranspose = selfPart R - skewPart R := by
  have h := congrArg Matrix.conjTranspose (parts_sum R)
  simpa only [Matrix.conjTranspose_add, selfPart_hermitian,
    skewPart_skew, sub_eq_add_neg] using h.symm

/-- The two reconstructed-part equations together are exactly the Gram
identity, without a prescribed form of either part. -/
-- Review role: BRIDGE | ReturnObstructionUnion.unitary_iff_parts
theorem unitary_iff_parts (R : Matrix n n ℂ) :
    R.conjTranspose * R = 1 ↔
      selfPart R * skewPart R = skewPart R * selfPart R ∧
      selfPart R * selfPart R - skewPart R * skewPart R = 1 := by
  constructor
  · intro hR
    exact ⟨unitary_parts_commute R hR, unitary_parts_quadratic R hR⟩
  · rintro ⟨hcomm, hbalance⟩
    calc
      R.conjTranspose * R =
          (selfPart R - skewPart R) * (selfPart R + skewPart R) := by
        rw [adjoint_eq_parts, parts_sum]
      _ = selfPart R * selfPart R - skewPart R * skewPart R +
          (selfPart R * skewPart R - skewPart R * selfPart R) := by
        noncomm_ring
      _ = 1 := by rw [hcomm, sub_self, add_zero, hbalance]

/-- Failure of either reconstructed-part equation is equivalent to a genuine
canonical-kernel defect. This is coverage of Gram/kernel defects only. -/
-- Review role: BRIDGE | ReturnObstructionUnion.kernel_defect_iff_parts_failure
theorem kernel_defect_iff_parts_failure (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (R : Matrix n n ℂ) :
    (∃ z w, kernel compact p (R.mulVec z) (R.mulVec w) ≠ kernel compact p z w) ↔
      selfPart R * skewPart R ≠ skewPart R * selfPart R ∨
      selfPart R * selfPart R - skewPart R * skewPart R ≠ 1 := by
  classical
  constructor
  · rintro ⟨z, w, hdefect⟩
    by_contra h
    push Not at h
    exact hdefect ((KernelReturnRigidity.kernel_return_iff_unitary compact p hp R).mpr
      ((unitary_iff_parts R).mpr h) z w)
  · intro h
    apply KernelReturnRigidity.kernel_defect_of_not_unitary compact p hp R
    intro hR
    obtain ⟨hcomm, hbalance⟩ := (unitary_iff_parts R).mp hR
    exact h.elim (fun hc => hc hcomm) (fun hb => hb hbalance)

/-- The same exact obstruction union has a witness arbitrarily close to the
chart origin. No global equality of kernels is required by local rigidity. -/
-- Review role: BRIDGE | ReturnObstructionUnion.local_kernel_defect_iff_parts_failure
theorem local_kernel_defect_iff_parts_failure (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (R : Matrix n n ℂ) (ε : ℝ) (hε : 0 < ε) :
    (∃ z w, ‖z‖ < ε ∧ ‖w‖ < ε ∧
      kernel compact p (R.mulVec z) (R.mulVec w) ≠ kernel compact p z w) ↔
      selfPart R * skewPart R ≠ skewPart R * selfPart R ∨
      selfPart R * selfPart R - skewPart R * skewPart R ≠ 1 := by
  classical
  constructor
  · rintro ⟨z, w, _, _, hdefect⟩
    exact (kernel_defect_iff_parts_failure compact p hp R).mp ⟨z, w, hdefect⟩
  · intro hparts
    by_contra h
    push Not at h
    have hr : ∀ᶠ z in 𝓝 (0 : n → ℂ), ∀ᶠ w in 𝓝 (0 : n → ℂ),
        kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w := by
      filter_upwards [Metric.ball_mem_nhds (0 : n → ℂ) hε] with z hz
      filter_upwards [Metric.ball_mem_nhds (0 : n → ℂ) hε] with w hw
      exact h z w (by simpa using hz) (by simpa using hw)
    have hR := KernelReturnRigidity.unitary_of_local_kernel_return compact p hp R hr
    obtain ⟨hcomm, hbalance⟩ := (unitary_iff_parts R).mp hR
    exact hparts.elim (fun hc => hc hcomm) (fun hb => hb hbalance)

end Drk.FPL.ReturnObstructionUnion
