import Drk.Papers.NoFreeParameters.EvaluationNullspaceTransport
import Drk.Papers.NoFreeParameters.ConnectedScalarTransport
import Drk.Papers.NoFreeParameters.KernelFiberExactTransport
import Mathlib.Analysis.Complex.Isometry

/-!
A fixed normalized origin pins the constant scalar plane of the COMPLETE
scalar RKHS. A real isometry transporting evaluation nullspaces therefore
acts on every scalar evaluation by one calculated real-plane isometry. Its
complex or conjugate category follows from the classification of O(2), with
no nonreal-kernel witness or supplied scalar multiplier.

This is a different tradeoff from the full-family commutant route: a fixed
normalized origin is required here. For a connected identity-based family,
the positive category and literal kernel transport then follow. The scalar
RKHS realization, actual real isometry, fiber transport and label coverage
remain explicit; none is inferred from abstract limit existence.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.NormalizedEvaluationFiberTransport
open scoped InnerProductSpace

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Read the scalar action from the image of actual constant sections. -/
-- Review role: SUPPORT | NormalizedEvaluationFiberTransport.scalarReadout
def scalarReadout (o : X) (U : H ≃ₗᵢ[ℝ] H) : ℂ →ₗ[ℝ] ℂ where
  toFun c := (U (c • RKHS.kerFun H o 1)) o
  map_add' c d := by simp [add_smul, map_add, RKHS.coe_add]
  map_smul' a c := by
    change (U ((a • c) • RKHS.kerFun H o 1)) o =
      a • (U (c • RKHS.kerFun H o 1)) o
    rw [smul_assoc, map_smul, ← IsScalarTower.algebraMap_smul ℂ a, RKHS.coe_smul]
    rfl

/-- The normalized origin supplies a unit, nonzero constant section. -/
-- Review role: BRIDGE | NormalizedEvaluationFiberTransport.origin_section_norm
theorem origin_section_norm (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1) :
    ‖RKHS.kerFun H o 1‖ = 1 := by
  have h : ‖RKHS.kerFun H o 1‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RKHS.kerFun_inner,
      RKHS.kerFun_apply, hzero]
    norm_num
  nlinarith [norm_nonneg (RKHS.kerFun H o 1)]

/-- The origin evaluation radical pins the whole constant real plane. Its
transport is calculated rather than specified as a fiber multiplier. -/
-- Review role: MAIN | NormalizedEvaluationFiberTransport.constant_section_transport
theorem constant_section_transport (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X → X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0) (c : ℂ) :
    U (c • RKHS.kerFun H o 1) = scalarReadout o U c • RKHS.kerFun H o 1 := by
  have hk : RKHS.kerFun H o 1 ≠ 0 := by
    intro hz
    have h := origin_section_norm o hzero
    rw [hz, norm_zero] at h
    norm_num at h
  have he := EvaluationNullspaceTransport.rkhs_energy_of_fibers U o o hk hk
    (fun f => by simpa only [hfix] using hnull o f) (c • RKHS.kerFun H o 1)
  rw [div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)), one_smul,
    KernelEvaluationCommutant.energy_apply, KernelEvaluationCommutant.energy_apply,
    RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply, hzero, smul_eq_mul, mul_one] at he
  exact he

/-- Every evaluation uses the SAME calculated real-linear scalar map A.
No scalar law at an arbitrary point is separately supplied. -/
-- Review role: MAIN | NormalizedEvaluationFiberTransport.common_evaluation_transport
theorem common_evaluation_transport (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X → X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0) (x : X) (f : H) :
    (U f) (e x) = scalarReadout o U (f x) := by
  have hr : (f - f x • RKHS.kerFun H o 1) x = 0 := by
    rw [RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply,
      RKHS.kerFun_apply, hzero, smul_eq_mul, mul_one, sub_self]
  have h := (hnull x _).mp hr
  rw [map_sub, constant_section_transport o hzero U e hfix hnull,
    RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply,
    RKHS.kerFun_apply, hzero, smul_eq_mul, mul_one] at h
  exact sub_eq_zero.mp h

/-- The calculated scalar readout preserves the ordinary real-plane norm
because both the constant section and the full carrier use the same metric. -/
-- Review role: MAIN | NormalizedEvaluationFiberTransport.scalarReadout_norm
theorem scalarReadout_norm (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X → X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0) (c : ℂ) :
    ‖scalarReadout o U c‖ = ‖c‖ := by
  have h := congrArg norm (constant_section_transport o hzero U e hfix hnull c)
  rw [U.norm_map, norm_smul, norm_smul, origin_section_norm o hzero,
    mul_one, mul_one] at h
  exact h.symm

/-- Finite-dimensional surjectivity packages the calculated scalar isometry. -/
-- Review role: SUPPORT | NormalizedEvaluationFiberTransport.scalarIsometry
def scalarIsometry (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X → X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let A : ℂ →ₗᵢ[ℝ] ℂ := {
    toLinearMap := scalarReadout o U
    norm_map' := scalarReadout_norm o hzero U e hfix hnull }
  LinearIsometryEquiv.ofSurjective A
    (LinearMap.surjective_of_injective A.injective)

/-- The common scalar action is a rotation or a reflected rotation. This
classification uses no nonreal value of the maintained kernel. -/
-- Review role: MAIN | NormalizedEvaluationFiberTransport.scalarReadout_category
theorem scalarReadout_category (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X → X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      ((∀ c, scalarReadout o U c = a * c) ∨
       (∀ c, scalarReadout o U c = a * star c)) := by
  let A := scalarIsometry o hzero U e hfix hnull
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex A
  · refine ⟨a, Circle.norm_coe a, Or.inl ?_⟩
    intro c
    change A c = (a : ℂ) * c
    rw [ha, rotation_apply]
  · refine ⟨a, Circle.norm_coe a, Or.inr ?_⟩
    intro c
    change A c = (a : ℂ) * star c
    rw [ha]
    rfl

/-- Label coverage upgrades the single scalar O(2) law to the complete
section carrier. Complex linearity is a conclusion, not a lift hypothesis. -/
-- Review role: MAIN | NormalizedEvaluationFiberTransport.complex_or_conjugate
theorem complex_or_conjugate (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X → X) (he : Function.Surjective e) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0) :
    (∀ c : ℂ, ∀ f, U (c • f) = c • U f) ∨
      (∀ c : ℂ, ∀ f, U (c • f) = star c • U f) := by
  obtain ⟨a, _, ha | ha⟩ := scalarReadout_category o hzero U e hfix hnull
  · left
    intro c f
    apply RKHS.ext
    intro y
    obtain ⟨x, rfl⟩ := he y
    rw [common_evaluation_transport o hzero U e hfix hnull]
    simp only [RKHS.coe_smul, Pi.smul_apply]
    rw [common_evaluation_transport o hzero U e hfix hnull, ha, ha]
    simp only [smul_eq_mul]
    ring
  · right
    intro c f
    apply RKHS.ext
    intro y
    obtain ⟨x, rfl⟩ := he y
    rw [common_evaluation_transport o hzero U e hfix hnull]
    simp only [RKHS.coe_smul, Pi.smul_apply]
    rw [common_evaluation_transport o hzero U e hfix hnull, ha, ha]
    simp only [smul_eq_mul, star_mul]
    ring

section Connected
variable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]

/-- Connected identity-based transport fixes the positive scalar category.
Every member fixes the normalized origin; no nonreal-kernel witness is needed. -/
-- Review role: MAIN | NormalizedEvaluationFiberTransport.connected_complex_linear
theorem connected_complex_linear (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : T → H ≃ₗᵢ[ℝ] H) (hc : ∀ f, Continuous (fun t => U t f))
    (e : T → X → X) (he : ∀ t, Function.Surjective (e t))
    (hfix : ∀ t, e t o = o)
    (hnull : ∀ t x f, f x = 0 ↔ (U t f) (e t x) = 0)
    (t₀ : T) (hidentity : U t₀ = LinearIsometryEquiv.refl ℝ H) :
    ∀ t, ∀ c : ℂ, ∀ f, U t (c • f) = c • U t f := by
  have hk : RKHS.kerFun H o 1 ≠ 0 := by
    intro hz
    have h := origin_section_norm o hzero
    rw [hz, norm_zero] at h
    norm_num at h
  letI : Nontrivial H := ⟨⟨RKHS.kerFun H o 1, 0, hk⟩⟩
  apply ConnectedScalarTransport.linear_of_connected
    (fun t => (U t).toLinearEquiv) hc
    (fun t => complex_or_conjugate o hzero (U t) (e t) (he t) (hfix t) (hnull t)) t₀
  intro c f
  rw [hidentity]
  rfl

/-- The connected fixed-origin fiber action preserves the literal scalar
kernel. Its scalar category and evaluation factors have both been derived. -/
-- Review role: MAIN | NormalizedEvaluationFiberTransport.exact_kernel_connected
theorem exact_kernel_connected (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : T → H ≃ₗᵢ[ℝ] H) (hc : ∀ f, Continuous (fun t => U t f))
    (e : T → X → X) (he : ∀ t, Function.Surjective (e t))
    (hfix : ∀ t, e t o = o)
    (hnull : ∀ t x f, f x = 0 ↔ (U t f) (e t x) = 0)
    (t₀ : T) (hidentity : U t₀ = LinearIsometryEquiv.refl ℝ H) :
    ∀ t x y, RKHS.kernel H (e t x) (e t y) 1 = RKHS.kernel H x y 1 := by
  intro t
  exact KernelFiberExactTransport.exact_kernel_of_real_fibers o hzero (U t)
    (connected_complex_linear o hzero U hc e he hfix hnull t₀ hidentity t)
    (e t) (hfix t) (fun x f hf => (hnull t x f).mp hf)
end Connected

end Drk.FPL.NormalizedEvaluationFiberTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
