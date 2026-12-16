import Drk.Papers.NoFreeParameters.KernelReturnRigidity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Construct a complex-unitary matrix from a REAL-linear transport preserving
the same scalar chart kernel. Complex linearity is a consequence of the
kernel's local first jets, not an assumption on that transport.

A real-linear chart identification with a candidate carrier then constructs
the lift by conjugation. Its kernel pullback and the candidate's exact kernel
symmetry are explicit prerequisites. This does not construct a chart
identification for an arbitrary H/O realization from limit uniqueness.
-/

noncomputable section
namespace Drk.FPL.RealKernelTransportLift

open Matrix KernelJetCarrier KernelSectionTransport Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private theorem ray_tendsto_zero (v : n → ℂ) :
    Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : n → ℂ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * v i) (𝓝 0) (𝓝 ((0 : ℂ) * v i)) :=
    (Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds
  simpa only [Pi.smul_apply, Complex.real_smul, zero_mul, Pi.zero_apply] using ht

omit [DecidableEq n] in
private theorem overlap_smul_left (z w : n → ℂ) (c : ℂ) :
    overlap (c • z) w = c * overlap z w := by
  simp [overlap, Finset.mul_sum, mul_assoc]

omit [DecidableEq n] in
private theorem overlap_of_label_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : (n → ℂ) ≃ₗ[ℝ] (n → ℂ)) (z w : n → ℂ)
    (hreturn : ∀ᶠ v in 𝓝 (0 : n → ℂ),
      kernel compact p (U z) (U v) = kernel compact p z v) :
    overlap (U z) (U w) = overlap z w := by
  have h₁ := kernel_first_derivative compact p (U z) (U w)
  have h₂ := kernel_first_derivative compact p z w
  have he : (fun t : ℝ => kernel compact p (U z) (t • U w))
      =ᶠ[𝓝 0] (fun t : ℝ => kernel compact p z (t • w)) := by
    filter_upwards [(ray_tendsto_zero w).eventually hreturn] with t ht
    simpa only [map_smul] using ht
  have hj := h₁.unique (h₂.congr_of_eventuallyEq he)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  exact mul_left_cancel₀ hpC hj

omit [DecidableEq n] in
/-- Local return of the literal complex scalar kernel recovers the full
Hermitian pairing even when the proposed transport is only real-linear. -/
-- Review role: MAIN | RealKernelTransportLift.overlap_of_real_local_return
theorem overlap_of_real_local_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : (n → ℂ) ≃ₗ[ℝ] (n → ℂ))
    (hreturn : ∀ᶠ z in 𝓝 (0 : n → ℂ), ∀ᶠ w in 𝓝 (0 : n → ℂ),
      kernel compact p (U z) (U w) = kernel compact p z w) (z w : n → ℂ) :
    overlap (U z) (U w) = overlap z w := by
  have ho : ∀ᶠ x in 𝓝 (0 : n → ℂ), ∀ y,
      overlap (U x) (U y) = overlap x y := by
    filter_upwards [hreturn] with x hx y
    exact overlap_of_label_return compact p hp U x y hx
  have he : (fun t : ℝ => (t : ℂ) * overlap (U z) (U w))
      =ᶠ[𝓝 0] (fun t : ℝ => (t : ℂ) * overlap z w) := by
    filter_upwards [(ray_tendsto_zero z).eventually ho] with t ht
    have hh := ht w
    simp only [map_smul] at hh
    simpa [overlap, Complex.real_smul, Finset.mul_sum, mul_assoc] using hh
  have h₁ := ((hasDerivAt_id (0 : ℂ)).mul_const
    (overlap (U z) (U w))).comp_ofReal (z := (0 : ℝ))
  have h₂ := ((hasDerivAt_id (0 : ℂ)).mul_const
    (overlap z w)).comp_ofReal (z := (0 : ℝ))
  simpa only [one_mul] using h₁.unique (h₂.congr_of_eventuallyEq he)

/-- The calculated complex pairing forces complex scalar compatibility.
The source and target complex structures are the ones in this same kernel. -/
-- Review role: MAIN | RealKernelTransportLift.map_complex_smul_of_overlap
theorem map_complex_smul_of_overlap (U : (n → ℂ) ≃ₗ[ℝ] (n → ℂ))
    (hpair : ∀ z w, overlap (U z) (U w) = overlap z w)
    (c : ℂ) (z : n → ℂ) : U (c • z) = c • U z := by
  have he (w : n → ℂ) : overlap (U (c • z)) w = overlap (c • U z) w := by
    obtain ⟨v, rfl⟩ := U.surjective w
    rw [hpair, overlap_smul_left, overlap_smul_left, hpair]
  ext i
  simpa [overlap, Pi.single_apply] using he (Pi.single i 1)

/-- Build the complex-linear map; its scalar law has been derived. -/
-- Review role: SUPPORT | RealKernelTransportLift.complexMap
def complexMap (U : (n → ℂ) ≃ₗ[ℝ] (n → ℂ))
    (hpair : ∀ z w, overlap (U z) (U w) = overlap z w) :
    (n → ℂ) →ₗ[ℂ] (n → ℂ) where
  toFun := U
  map_add' := U.map_add
  map_smul' c z := map_complex_smul_of_overlap U hpair c z

/-- Finite coordinate probes construct the unique complex-unitary matrix
implementing the real transport. No complex-unitary lift is supplied. -/
-- Review role: MAIN | RealKernelTransportLift.exists_unique_unitary_of_real_local_return
theorem exists_unique_unitary_of_real_local_return
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : (n → ℂ) ≃ₗ[ℝ] (n → ℂ))
    (hreturn : ∀ᶠ z in 𝓝 (0 : n → ℂ), ∀ᶠ w in 𝓝 (0 : n → ℂ),
      kernel compact p (U z) (U w) = kernel compact p z w) :
    ∃! M : Matrix n n ℂ, M.conjTranspose * M = 1 ∧ ∀ z, M.mulVec z = U z := by
  let L := complexMap U (overlap_of_real_local_return compact p hp U hreturn)
  let M := LinearMap.toMatrix' L
  have hM (z : n → ℂ) : M.mulVec z = U z := LinearMap.toMatrix'_mulVec L z
  refine ⟨M, ⟨?_, hM⟩, ?_⟩
  · apply KernelReturnRigidity.unitary_of_local_kernel_return compact p hp M
    simpa only [hM] using hreturn
  · intro N hN
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    rw [hN.2, hM]

section Candidate

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pull back a genuine candidate automorphism through the supplied real
chart equivalence. No choice of complex structure on E is required. -/
-- Review role: SUPPORT | RealKernelTransportLift.pullback
def pullback (Phi : (n → ℂ) ≃ₗ[ℝ] E) (A : E ≃ₗ[ℝ] E) :
    (n → ℂ) ≃ₗ[ℝ] (n → ℂ) := Phi.trans (A.trans Phi.symm)

omit [Fintype n] [DecidableEq n] in
/-- The real lift's intertwining identity is constructed by conjugation. -/
-- Review role: BRIDGE | RealKernelTransportLift.pullback_intertwining
theorem pullback_intertwining (Phi : (n → ℂ) ≃ₗ[ℝ] E) (A : E ≃ₗ[ℝ] E)
    (z : n → ℂ) : Phi (pullback Phi A z) = A (Phi z) := by
  simp [pullback]

/-- A real chart identifying the SAME scalar kernel upgrades every exact
candidate kernel symmetry to a unique complex-unitary matrix on that chart.
Existence of this chart identification is not inferred from Realizes. -/
-- Review role: MAIN | RealKernelTransportLift.exists_unique_unitary_lift
theorem exists_unique_unitary_lift (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (Phi : (n → ℂ) ≃ₗ[ℝ] E) (K : E → E → ℂ)
    (hchart : ∀ z w, K (Phi z) (Phi w) = kernel compact p z w)
    (A : E ≃ₗ[ℝ] E) (hK : ∀ x y, K (A x) (A y) = K x y) :
    ∃! M : Matrix n n ℂ, M.conjTranspose * M = 1 ∧
      ∀ z, Phi (M.mulVec z) = A (Phi z) := by
  have hreturn (z w : n → ℂ) :
      kernel compact p (pullback Phi A z) (pullback Phi A w) = kernel compact p z w := by
    rw [← hchart, pullback_intertwining, pullback_intertwining, hK, hchart]
  obtain ⟨M, hM, hunique⟩ := exists_unique_unitary_of_real_local_return compact p hp
    (pullback Phi A) (Eventually.of_forall fun z => Eventually.of_forall fun w => hreturn z w)
  refine ⟨M, ⟨hM.1, ?_⟩, ?_⟩
  · intro z
    rw [hM.2, pullback_intertwining]
  · intro N hN
    apply hunique N
    refine ⟨hN.1, fun z => Phi.injective ?_⟩
    rw [hN.2, pullback_intertwining]

end Candidate
end Drk.FPL.RealKernelTransportLift
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
