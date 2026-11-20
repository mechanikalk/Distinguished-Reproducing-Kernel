import Drk.Papers.NoFreeParameters.KernelEvaluationCommutant
import Drk.Papers.NoFreeParameters.CompactKernelTransportNormalization

/-!
An isometry of the COMPLETE scalar RKHS that transports evaluation nullspaces
has its scalar evaluation factors calculated from the image of the origin
section. Once its complex-linear category is known, a fixed normalized origin
forces literal kernel invariance. No coherent-section multiplier, finite
invariant subcarrier, or identification of a quarter-phase representation is
assumed. In applications the complex category may be supplied by connected
real transport of the same local evaluation family.

The endpoint obstruction uses only a reference restriction of the same kernel
and the final label action on that reference slice. The path need not preserve
its finite section span. Identifying this scalar RKHS and these evaluation
fibers in a hypothetical geometric candidate remains an explicit obligation;
this is not an unconditional H/O classification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.KernelFiberExactTransport

open scoped InnerProductSpace

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

private theorem evaluation_factor (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℂ] H) (e : X → X)
    (hnull : ∀ x f, f x = 0 → (U f) (e x) = 0) (x : X) (f : H) :
    (U f) (e x) = (U (RKHS.kerFun H o 1)) (e x) * f x := by
  have hz : (f - f x • RKHS.kerFun H o 1) x = 0 := by
    rw [RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply,
      RKHS.kerFun_apply, hzero, smul_eq_mul, mul_one, sub_self]
  have h := hnull x (f - f x • RKHS.kerFun H o 1) hz
  rw [map_sub, map_smul, RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  simpa only [mul_comm] using sub_eq_zero.mp h

/-- The weighted kernel law is a consequence of isometry and evaluation
nullspace transport. Its weights are read from U k_o, not supplied. -/
-- Review role: MAIN | KernelFiberExactTransport.weighted_kernel_of_fibers
theorem weighted_kernel_of_fibers (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℂ] H) (e : X → X)
    (hnull : ∀ x f, f x = 0 → (U f) (e x) = 0) (x y : X) :
    RKHS.kernel H (e x) (e y) 1 =
      (U (RKHS.kerFun H o 1)) (e x) *
        star ((U (RKHS.kerFun H o 1)) (e y)) * RKHS.kernel H x y 1 := by
  let a : X → ℂ := fun x => (U (RKHS.kerFun H o 1)) (e x)
  have hk (x : X) : U.symm (RKHS.kerFun H (e x) 1) =
      star (a x) • RKHS.kerFun H x 1 := by
    apply ext_inner_right ℂ
    intro f
    calc
      ⟪U.symm (RKHS.kerFun H (e x) 1), f⟫_ℂ =
          ⟪RKHS.kerFun H (e x) 1, U f⟫_ℂ := by
        simpa only [LinearIsometryEquiv.apply_symm_apply] using
          (U.inner_map_map (U.symm (RKHS.kerFun H (e x) 1)) f).symm
      _ = a x * f x := by
        simpa only [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one] using
          evaluation_factor o hzero U e hnull x f
      _ = ⟪star (a x) • RKHS.kerFun H x 1, f⟫_ℂ := by
        simp only [inner_smul_left, RKHS.kerFun_inner, RCLike.inner_apply,
          map_one, one_mul, ← RCLike.star_def, star_star, mul_comm]
  have h := U.symm.inner_map_map (RKHS.kerFun H (e x) 1) (RKHS.kerFun H (e y) 1)
  rw [hk, hk, inner_smul_left, inner_smul_right] at h
  simpa only [RKHS.kerFun_inner, RKHS.kerFun_apply, RCLike.inner_apply,
    map_one, mul_one, ← RCLike.star_def, star_star, a, mul_assoc] using h.symm

/-- Fixed-origin normalization removes the CALCULATED weights and yields
literal equality of the maintained kernel. Label surjectivity is unnecessary. -/
-- Review role: MAIN | KernelFiberExactTransport.exact_kernel_of_fibers
theorem exact_kernel_of_fibers (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℂ] H) (e : X → X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 → (U f) (e x) = 0) :
    ∀ x y, RKHS.kernel H (e x) (e y) 1 = RKHS.kernel H x y 1 := by
  exact CompactKernelTransportNormalization.exact_of_weighted_transport
    (fun x y => RKHS.kernel H x y 1)
    (fun x => (U (RKHS.kerFun H o 1)) (e x)) e o hzero hfix
    (weighted_kernel_of_fibers o hzero U e hnull)

section RealTransport

variable [NormedSpace ℝ H]

/-- A real isometry's already derived complex scalar law suffices. No
complex-unitary lift or scalar section transport is independently supplied. -/
-- Review role: BRIDGE | KernelFiberExactTransport.exact_kernel_of_real_fibers
theorem exact_kernel_of_real_fibers (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (hcomplex : ∀ c : ℂ, ∀ f, U (c • f) = c • U f)
    (e : X → X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 → (U f) (e x) = 0) :
    ∀ x y, RKHS.kernel H (e x) (e y) 1 = RKHS.kernel H x y 1 := by
  let V : H ≃ₗᵢ[ℂ] H :=
    { toEquiv := U.toEquiv
      map_add' := U.map_add
      map_smul' := hcomplex
      norm_map' := U.norm_map }
  exact exact_kernel_of_fibers o hzero V e hfix hnull

/-- A final conjugating action on the actual compact cubic reference slice
is impossible under those whole-RKHS requirements. No pathwise preservation
of a ten-dimensional subspace or phase-quarter representation is assumed. -/
-- Review role: MAIN | KernelFiberExactTransport.no_compact_conjugating_slice
theorem no_compact_conjugating_slice (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (hcomplex : ∀ c : ℂ, ∀ f, U (c • f) = c • U f)
    (e : X → X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 → (U f) (e x) = 0)
    (slice : (Fin 2 → ℂ) → X)
    (hK : ∀ z w, RKHS.kernel H (slice z) (slice w) 1 =
      KernelJetCarrier.kernel true 3 z w)
    (hslice : ∀ z, e (slice z) = slice (fun i => star (z i))) : False := by
  apply OctonionicCompactPhaseAudit.not_bare_compact_symmetry
  intro z w
  have h := exact_kernel_of_real_fibers o hzero U hcomplex e hfix hnull (slice z) (slice w)
  simpa only [hslice, hK] using h

end RealTransport

end Drk.FPL.KernelFiberExactTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
