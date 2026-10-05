import Drk.Papers.NoFreeParameters.ReturnReconstruction

/-!
For an arbitrary finite carrier return R, reconstruct its Hermitian part H
and skew-Hermitian part S from that same R. Exact return of either canonical
chart kernel is equivalent to the conjunction [H,S] = 0 and H² - S² = I.
Consequently, the union of failures of these two equations is exactly the
existence of a kernel defect, including a defect in every positive ball.

This exhausts Gram/kernel defects for the specified matrix action. It does
not assert that these are every DRK obstruction, that H is scalar, or that
S is the intrinsic generator of one displacement pair. The obstruction
equivalences use no two-term form or such generator identification as input.

The final conditional selection theorem needs only a scalar square for H,
not scalar H itself, together with the computed identification S = b Q for
one full intrinsic tangent commutator. These construction identities remain
explicit; they are not asserted to follow from exact kernel return alone.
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

/-- A scalar square of the actual return's Hermitian part is enough for
selection once its skew part is identified with a nonzero real multiple of
the full intrinsic tangent generator. No scalar Hermitian part or finite
two-term return formula is required. The two computed-part identities are
explicit construction inputs, not consequences assumed from the datum. -/
-- Review role: ALTERNATIVE | ReturnObstructionUnion.dimension_two_of_local_return_and_selfPart_square
theorem dimension_two_of_local_return_and_selfPart_square
    (compact : Bool) (p : ℕ) (hp : p ≠ 0) {m : ℕ}
    (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (u v : Fin (m + 2) → ℂ) (a b : ℝ) (ha : a ≠ 1) (hb : b ≠ 0)
    (hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w)
    (hskew : skewPart R = (b : ℂ) • CommutatorSelection.tangentGenerator u v)
    (hselfSquare : selfPart R * selfPart R = (a : ℂ) • 1) : m + 2 = 2 := by
  have hR := KernelReturnRigidity.unitary_of_local_kernel_return compact p hp R hreturn
  have hbalance := unitary_parts_quadratic R hR
  rw [hselfSquare, hskew, smul_mul_assoc, mul_smul_comm, smul_smul] at hbalance
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hs : (b : ℂ) ^ 2 • (CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v) = ((a : ℂ) - 1) • 1 := by
    have hh : (b : ℂ) ^ 2 • (CommutatorSelection.tangentGenerator u v *
        CommutatorSelection.tangentGenerator u v) + 1 = (a : ℂ) • 1 := by
      simpa only [pow_two, add_comm] using (sub_eq_iff_eq_add.mp hbalance).symm
    simpa [sub_smul] using eq_sub_of_add_eq hh
  have hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = (((a - 1) / b ^ 2 : ℝ) : ℂ) • 1 := by
    have hi := congrArg
      (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ => ((b : ℂ) ^ 2)⁻¹ • M) hs
    simpa [smul_smul, hbC, div_eq_mul_inv, mul_comm] using hi
  have hc : (((a - 1) / b ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (sub_ne_zero.mpr ha) (pow_ne_zero 2 hb)
  exact QuadraticCommutatorSelection.dimension_two u v _ hc hquad

end Drk.FPL.ReturnObstructionUnion
