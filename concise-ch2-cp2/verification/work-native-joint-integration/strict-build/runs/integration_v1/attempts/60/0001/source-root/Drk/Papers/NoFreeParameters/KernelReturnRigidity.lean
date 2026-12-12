import Drk.Papers.NoFreeParameters.KernelJetGenerator

/-!
Literal return of the explicit chart kernel forces the carrier Gram identity.
Only kernel equality near the origin is needed: first differentiate the label,
then extend the resulting real-bilinear pairing equality from a neighborhood.
This is a necessary condition for this calculated geometric kernel action; it
does not declare the action to be an unspecified whole-state DRK operator.
-/

noncomputable section
namespace Drk.FPL.KernelReturnRigidity

open KernelJetCarrier KernelSectionTransport Filter Topology

variable {n : Type*} [Fintype n]

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

omit [Fintype n] in
private theorem ray_tendsto_zero (v : n → ℂ) :
    Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : n → ℂ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * v i) (𝓝 0) (𝓝 ((0 : ℂ) * v i)) :=
    (Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds
  simpa only [Pi.smul_apply, Complex.real_smul, zero_mul, Pi.zero_apply] using ht

private theorem overlap_real_smul_left (z w : n → ℂ) (t : ℝ) :
    overlap (t • z) w = (t : ℂ) * overlap z w := by
  simp [overlap, Complex.real_smul, Finset.mul_sum, mul_assoc]

private theorem overlap_of_local_label_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (R : Matrix n n ℂ) (z w : n → ℂ)
    (hreturn : ∀ᶠ v in 𝓝 (0 : n → ℂ),
      kernel compact p (R.mulVec z) (R.mulVec v) = kernel compact p z v) :
    overlap (R.mulVec z) (R.mulVec w) = overlap z w := by
  have h₁ := kernel_first_derivative compact p (R.mulVec z) (R.mulVec w)
  have h₂ := kernel_first_derivative compact p z w
  have he : (fun t : ℝ => kernel compact p (R.mulVec z) (t • R.mulVec w))
      =ᶠ[𝓝 0] (fun t : ℝ => kernel compact p z (t • w)) := by
    filter_upwards [(ray_tendsto_zero w).eventually hreturn] with t ht
    simpa only [Matrix.mulVec_smul] using ht
  have hj := h₁.unique (h₂.congr_of_eventuallyEq he)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  exact mul_left_cancel₀ hpC hj

/-- Exact equality of the same kernel locally in each chart variable yields
the full Hermitian pairing. No metric-preservation hypothesis is supplied. -/
-- Review role: BRIDGE | KernelReturnRigidity.overlap_of_local_kernel_return
theorem overlap_of_local_kernel_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (R : Matrix n n ℂ)
    (hreturn : ∀ᶠ z in 𝓝 (0 : n → ℂ), ∀ᶠ w in 𝓝 (0 : n → ℂ),
      kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w)
    (z w : n → ℂ) :
    overlap (R.mulVec z) (R.mulVec w) = overlap z w := by
  have ho : ∀ᶠ x in 𝓝 (0 : n → ℂ), ∀ y,
      overlap (R.mulVec x) (R.mulVec y) = overlap x y := by
    filter_upwards [hreturn] with x hx y
    exact overlap_of_local_label_return compact p hp R x y hx
  have he : (fun t : ℝ => (t : ℂ) * overlap (R.mulVec z) (R.mulVec w))
      =ᶠ[𝓝 0] (fun t : ℝ => (t : ℂ) * overlap z w) := by
    filter_upwards [(ray_tendsto_zero z).eventually ho] with t ht
    simpa only [Matrix.mulVec_smul, overlap_real_smul_left] using ht w
  have h₁ := ((hasDerivAt_id (0 : ℂ)).mul_const
    (overlap (R.mulVec z) (R.mulVec w))).comp_ofReal (z := (0 : ℝ))
  have h₂ := ((hasDerivAt_id (0 : ℂ)).mul_const
    (overlap z w)).comp_ofReal (z := (0 : ℝ))
  simpa only [one_mul] using h₁.unique (h₂.congr_of_eventuallyEq he)

private theorem unitary_of_overlap_return [DecidableEq n] (R : Matrix n n ℂ)
    (hreturn : ∀ z w, overlap (R.mulVec z) (R.mulVec w) = overlap z w) :
    R.conjTranspose * R = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [Matrix.one_mulVec]
  apply jetMap_injective 1 (by decide)
  funext z
  simp only [jetMap_apply, jet, Nat.cast_one, one_mul]
  calc
    _ = overlap (R.mulVec z) (R.mulVec w) := by
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec] using
        (overlap_adjoint R.conjTranspose z (R.mulVec w)).symm
    _ = _ := hreturn z w

/-- Near-origin kernel return alone forces RᴴR = I; it is unnecessary to
assume a separate metric equation or kernel invariance outside the chart. -/
-- Review role: BRIDGE | KernelReturnRigidity.unitary_of_local_kernel_return
theorem unitary_of_local_kernel_return [DecidableEq n]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0) (R : Matrix n n ℂ)
    (hreturn : ∀ᶠ z in 𝓝 (0 : n → ℂ), ∀ᶠ w in 𝓝 (0 : n → ℂ),
      kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w) :
    R.conjTranspose * R = 1 :=
  unitary_of_overlap_return R (overlap_of_local_kernel_return compact p hp R hreturn)

-- Review role: BRIDGE | KernelReturnRigidity.unitary_of_kernel_return
theorem unitary_of_kernel_return [DecidableEq n]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0) (R : Matrix n n ℂ)
    (hreturn : ∀ z w,
      kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w) :
    R.conjTranspose * R = 1 :=
  unitary_of_local_kernel_return compact p hp R
    (Eventually.of_forall fun z => Eventually.of_forall fun w => hreturn z w)

/-- The exact condition for this matrix action on either chart kernel. -/
-- Review role: BRIDGE | KernelReturnRigidity.kernel_return_iff_unitary
theorem kernel_return_iff_unitary [DecidableEq n]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0) (R : Matrix n n ℂ) :
    (∀ z w, kernel compact p (R.mulVec z) (R.mulVec w) = kernel compact p z w) ↔
      R.conjTranspose * R = 1 := by
  constructor
  · exact unitary_of_kernel_return compact p hp R
  · intro hR z w
    exact kernel_unitary_invariant compact p R hR z w

/-- Failing the calculated Gram identity forces an actual kernel defect. -/
-- Review role: BRIDGE | KernelReturnRigidity.kernel_defect_of_not_unitary
theorem kernel_defect_of_not_unitary [DecidableEq n]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0) (R : Matrix n n ℂ)
    (hR : R.conjTranspose * R ≠ 1) :
    ∃ z w, kernel compact p (R.mulVec z) (R.mulVec w) ≠ kernel compact p z w := by
  by_contra h
  push Not at h
  exact hR (unitary_of_kernel_return compact p hp R h)

end Drk.FPL.KernelReturnRigidity
