-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.DistinguishedReproducingKernel.KernelTransport
import Drk.Papers.DistinguishedReproducingKernel.PhaseResponse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The exact Gram-return invariant in the real two-term family a I + b Q.
The infinitesimal skew relation is derived from a differentiable family of
kernel-preserving transports. A nontrivial two-term return then forces a
quadratic operator identity, without a dimension or cyclicity hypothesis.
Identifying this family with the intrinsic DRK boundary action is separate.
-/

noncomputable section
namespace Drk.DRK.ReturnInvariant

open scoped InnerProductSpace
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

-- Review role: MAIN | ReturnInvariant.twoTerm
def twoTerm (Q : H →L[ℂ] H) (a b : ℝ) : H →L[ℂ] H :=
  (a : ℂ) • 1 + (b : ℂ) • Q

/-- The complete Gram operator, before assuming a quadratic relation. -/
-- Review role: MAIN | ReturnInvariant.gram_identity
theorem gram_identity (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ) :
    (twoTerm Q a b).adjoint * twoTerm Q a b =
      ((a ^ 2 : ℝ) : ℂ) • 1 - ((b ^ 2 : ℝ) : ℂ) • (Q * Q) := by
  change star (twoTerm Q a b) * twoTerm Q a b = _
  have hs : star Q = -Q := hQ
  simp only [twoTerm, star_add, star_smul, star_one, Complex.star_def,
    Complex.conj_ofReal, hs, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, neg_mul]
  push_cast
  module

omit [CompleteSpace H] in
/-- The coefficient composition law uses the very same generator. -/
-- Review role: SUPPORT | ReturnInvariant.twoTerm_mul
theorem twoTerm_mul (Q : H →L[ℂ] H)
    {w : ℝ} (hquad : Q * Q = (-(w ^ 2 : ℝ) : ℂ) • 1) (a b c d : ℝ) :
    twoTerm Q a b * twoTerm Q c d =
      twoTerm Q (a * c - w ^ 2 * b * d) (a * d + b * c) := by
  simp only [twoTerm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, hquad]
  push_cast
  module

section Kernel

variable {X : Type*} [RKHS ℂ H X ℂ]

/-- Exact Gram return is equivalent to its operator invariant. -/
-- Review role: MAIN | ReturnInvariant.returns_iff_gram
theorem returns_iff_gram (T : H →L[ℂ] H) :
    KernelTransport.ReturnsKernel T ↔ T.adjoint * T = 1 := by
  constructor
  · exact KernelTransport.adjoint_comp_eq_id T
  · intro h z w
    have hi := T.inner_map_map_iff_adjoint_comp_self.mpr h
    simpa only [RKHS.kerFun_inner, RKHS.kerFun_apply, RCLike.inner_apply,
      map_one, mul_one] using
      hi (RKHS.kerFun H z 1) (RKHS.kerFun H w 1)

/-- Skew-adjointness follows from the same locally maintained kernel. -/
-- Review role: MAIN | ReturnInvariant.skew_of_kernel_flow
theorem skew_of_kernel_flow [NormedSpace ℝ H]
    (U : ℝ → H →L[ℂ] H) (Q : H →L[ℂ] H) (hzero : U 0 = 1)
    (hderiv : ∀ v : H, HasDerivAt (fun t => U t v) (Q v) 0)
    (hreturn : ∀ᶠ t in 𝓝 (0 : ℝ), KernelTransport.ReturnsKernel (U t)) :
    Q.adjoint = -Q := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  have hd := (hderiv w).inner ℂ (hderiv v)
  have hc : HasDerivAt (fun t => ⟪U t w, U t v⟫_ℂ) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) ⟪w, v⟫_ℂ).congr_of_eventuallyEq
    filter_upwards [hreturn] with t ht
    exact KernelTransport.inner_preserved (U t) ht w v
  have heq := hd.unique hc
  simp only [hzero, ContinuousLinearMap.one_apply] at heq
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪Q w, v⟫_ℂ = ⟪w, -Q v⟫_ℂ
  rw [inner_neg_right]
  exact eq_neg_of_add_eq_zero_right heq

/-- Necessity and sufficiency before a frequency has been selected. -/
-- Review role: SUPPORT | ReturnInvariant.twoTerm_returns_iff
theorem twoTerm_returns_iff (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ) :
    KernelTransport.ReturnsKernel (twoTerm Q a b) ↔
      ((a ^ 2 : ℝ) : ℂ) • 1 - ((b ^ 2 : ℝ) : ℂ) • (Q * Q) = 1 := by
  rw [returns_iff_gram, gram_identity Q hQ]

/-- A nontrivial mixed return forces the quadratic relation; it is not assumed. -/
-- Review role: MAIN | ReturnInvariant.quadratic_of_return
theorem quadratic_of_return (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b : ℝ} (hb : b ≠ 0) (hreturn : KernelTransport.ReturnsKernel (twoTerm Q a b)) :
    Q * Q = (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) • 1 := by
  have h := (twoTerm_returns_iff Q hQ a b).mp hreturn
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hs : ((b ^ 2 : ℝ) : ℂ) • (Q * Q) = (((a ^ 2 - 1 : ℝ) : ℂ)) • 1 := by
    have hh := eq_sub_of_add_eq (show
      ((b ^ 2 : ℝ) : ℂ) • (Q * Q) + 1 = ((a ^ 2 : ℝ) : ℂ) • 1 by
        simpa only [add_comm] using (sub_eq_iff_eq_add.mp h).symm)
    simpa [sub_smul] using hh
  have hi := congrArg (fun T : H →L[ℂ] H => ((b : ℂ) ^ 2)⁻¹ • T) hs
  simpa [smul_smul, hbC, div_eq_mul_inv, mul_comm] using hi

/-- The quadratic relation from maintained-kernel transport and its actual derivative. -/
-- Review role: SUPPORT | ReturnInvariant.quadratic_of_kernel_flow
theorem quadratic_of_kernel_flow [NormedSpace ℝ H]
    (U : ℝ → H →L[ℂ] H) (Q : H →L[ℂ] H) (hzero : U 0 = 1)
    (hderiv : ∀ v : H, HasDerivAt (fun t => U t v) (Q v) 0)
    (hflow : ∀ᶠ t in 𝓝 (0 : ℝ), KernelTransport.ReturnsKernel (U t))
    {a b : ℝ} (hb : b ≠ 0) (hreturn : KernelTransport.ReturnsKernel (twoTerm Q a b)) :
    Q * Q = (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) • 1 :=
  quadratic_of_return Q (skew_of_kernel_flow U Q hzero hderiv hflow) hb hreturn

/-- Nonzero response makes the forced quadratic coefficient strictly negative. -/
-- Review role: MAIN | ReturnInvariant.negative_quadratic_of_return
theorem negative_quadratic_of_return (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b : ℝ} (hb : b ≠ 0) (hreturn : KernelTransport.ReturnsKernel (twoTerm Q a b))
    {v : H} (hv : Q v ≠ 0) :
    ∃ w : ℝ, 0 < w ∧ Q * Q = (-(w ^ 2 : ℝ) : ℂ) • 1 ∧
      a ^ 2 + w ^ 2 * b ^ 2 = 1 := by
  have hself (u : H) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) u
  have hnorm : (⟪v, Q (Q v)⟫_ℂ).re = -‖Q v‖ ^ 2 := by
    have hi := Q.adjoint_inner_right v (Q v)
    rw [hQ] at hi
    have hr := congrArg Complex.re hi
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right, Complex.neg_re,
      hself] at hr
    exact neg_eq_iff_eq_neg.mp hr
  have hg := (twoTerm_returns_iff Q hQ a b).mp hreturn
  have hi := congrArg (fun T : H →L[ℂ] H => (⟪v, T v⟫_ℂ).re) hg
  have hbalance : a ^ 2 * ‖v‖ ^ 2 + b ^ 2 * ‖Q v‖ ^ 2 = ‖v‖ ^ 2 := by
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply,
      inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      hself, hnorm, mul_neg, sub_neg_eq_add] using hi
  have hpos : 0 < b ^ 2 * ‖Q v‖ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have ha : a ^ 2 < 1 := by
    by_contra! hn
    have hnonneg := mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg ‖v‖)
    nlinarith
  let w := Real.sqrt ((1 - a ^ 2) / b ^ 2)
  have hp : 0 < (1 - a ^ 2) / b ^ 2 :=
    div_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero hb)
  have hw : 0 < w := Real.sqrt_pos.mpr hp
  have hw2 : w ^ 2 = (1 - a ^ 2) / b ^ 2 := Real.sq_sqrt hp.le
  refine ⟨w, hw, ?_, ?_⟩
  · rw [quadratic_of_return Q hQ hb hreturn, hw2]
    congr 1
    push_cast
    ring
  · rw [hw2, div_mul_cancel₀ _ (pow_ne_zero 2 hb)]
    ring

/-- With the quadratic frequency identified, the operator invariant is scalar. -/
-- Review role: SUPPORT | ReturnInvariant.gram_of_quadratic
theorem gram_of_quadratic (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {w : ℝ} (hquad : Q * Q = (-(w ^ 2 : ℝ) : ℂ) • 1) (a b : ℝ) :
    (twoTerm Q a b).adjoint * twoTerm Q a b =
      ((a ^ 2 + w ^ 2 * b ^ 2 : ℝ) : ℂ) • 1 := by
  rw [gram_identity Q hQ, hquad]
  push_cast
  module

/-- The returned kernel minus the maintained kernel, at one pair of points. -/
-- Review role: MAIN | ReturnInvariant.kernelDefect
def kernelDefect (T : H →L[ℂ] H) (z w : X) : ℂ :=
  ⟪T (RKHS.kerFun H z 1), T (RKHS.kerFun H w 1)⟫_ℂ - RKHS.kernel H z w 1

/-- The operator defect can be read directly from the two-point kernel. -/
-- Review role: SUPPORT | ReturnInvariant.kernelDefect_eq_gram
theorem kernelDefect_eq_gram (T : H →L[ℂ] H) (z w : X) :
    kernelDefect T z w =
      ⟪RKHS.kerFun H z 1, (T.adjoint * T - 1) (RKHS.kerFun H w 1)⟫_ℂ := by
  unfold kernelDefect
  change _ = ⟪RKHS.kerFun H z 1,
    T.adjoint (T (RKHS.kerFun H w 1)) - RKHS.kerFun H w 1⟫_ℂ
  rw [inner_sub_right, T.adjoint_inner_right, RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

-- Review role: MAIN | ReturnInvariant.returns_iff_defect_zero
theorem returns_iff_defect_zero (T : H →L[ℂ] H) :
    KernelTransport.ReturnsKernel T ↔ ∀ z w : X, kernelDefect T z w = 0 := by
  simp only [KernelTransport.ReturnsKernel, kernelDefect, sub_eq_zero]

/-- A single nonzero kernel defect excludes exact return, without C7. -/
-- Review role: MAIN | ReturnInvariant.not_returns_of_defect_ne_zero
theorem not_returns_of_defect_ne_zero (T : H →L[ℂ] H) {z w : X}
    (h : kernelDefect T z w ≠ 0) : ¬ KernelTransport.ReturnsKernel T := by
  intro hreturn
  exact h ((returns_iff_defect_zero T).mp hreturn z w)

/-- Density guarantees a kernel-pair witness to any nonzero Gram defect. -/
-- Review role: MAIN | ReturnInvariant.nonzero_gram_has_defect
theorem nonzero_gram_has_defect (T : H →L[ℂ] H) (h : T.adjoint * T ≠ 1) :
    ∃ z w : X, kernelDefect T z w ≠ 0 := by
  by_contra! hz
  exact h ((returns_iff_gram T).mp ((returns_iff_defect_zero T).mpr hz))

/-- For a nontrivial mixed return, the forced quadratic relation is also sufficient.
This is an operator criterion, with no boundary exhaustion in its hypotheses. -/
-- Review role: MAIN | ReturnInvariant.twoTerm_returns_iff_quadratic
theorem twoTerm_returns_iff_quadratic (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b : ℝ} (hb : b ≠ 0) :
    KernelTransport.ReturnsKernel (twoTerm Q a b) ↔
      Q * Q = (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) • 1 := by
  refine ⟨quadratic_of_return Q hQ hb, ?_⟩
  intro hquad
  rw [twoTerm_returns_iff Q hQ, hquad, smul_smul, ← sub_smul]
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hc : ((a ^ 2 : ℝ) : ℂ) - ((b ^ 2 : ℝ) : ℂ) *
      (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp
    ring
  rw [hc, one_smul]

/-- One kernel-pair witness exists exactly when the mixed-return quadratic
identity fails. Failure of C7 is not substituted for this operator failure. -/
-- Review role: SUPPORT | ReturnInvariant.exists_defect_iff_quadratic_failure
theorem exists_defect_iff_quadratic_failure (Q : H →L[ℂ] H)
    (hQ : Q.adjoint = -Q) {a b : ℝ} (hb : b ≠ 0) :
    (∃ z w : X, kernelDefect (twoTerm Q a b) z w ≠ 0) ↔
      Q * Q ≠ (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) • 1 := by
  constructor
  · rintro ⟨z, w, hzw⟩ hquad
    exact not_returns_of_defect_ne_zero _ hzw
      ((twoTerm_returns_iff_quadratic Q hQ hb).mpr hquad)
  · intro hquad
    apply nonzero_gram_has_defect
    intro hgram
    exact hquad (quadratic_of_return Q hQ hb
      ((returns_iff_gram _).mpr hgram))

/-- A failure on just one vector supplies a kernel-pair defect; it need not
be an eigenvector and no statement about every extra direction is required.
Identification of this vector with an admitted boundary response is separate. -/
-- Review role: SUPPORT | ReturnInvariant.exists_defect_of_one_quadratic_failure
theorem exists_defect_of_one_quadratic_failure (Q : H →L[ℂ] H)
    (hQ : Q.adjoint = -Q) {a b : ℝ} (hb : b ≠ 0) {v : H}
    (hv : Q (Q v) ≠ (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) • v) :
    ∃ z w : X, kernelDefect (twoTerm Q a b) z w ≠ 0 := by
  apply (exists_defect_iff_quadratic_failure Q hQ hb).mpr
  intro hquad
  exact hv (congrArg (fun T : H →L[ℂ] H => T v) hquad)

/-- Mixed return can be tested pointwise, without finding eigenvectors. -/
-- Review role: SUPPORT | ReturnInvariant.kernelDefect_twoTerm
theorem kernelDefect_twoTerm (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    (a b : ℝ) (z w : X) :
    kernelDefect (twoTerm Q a b) z w =
      ⟪RKHS.kerFun H z 1,
        (((a ^ 2 : ℝ) : ℂ) • 1 - ((b ^ 2 : ℝ) : ℂ) • (Q * Q) - 1)
          (RKHS.kerFun H w 1)⟫_ℂ := by
  rw [kernelDefect_eq_gram, gram_identity Q hQ]

/-- The scalar defect factor multiplies the existing kernel, with no repair. -/
-- Review role: MAIN | ReturnInvariant.kernelDefect_of_quadratic
theorem kernelDefect_of_quadratic (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {ω : ℝ} (hquad : Q * Q = (-(ω ^ 2 : ℝ) : ℂ) • 1)
    (a b : ℝ) (z w : X) :
    kernelDefect (twoTerm Q a b) z w =
      ((a ^ 2 + ω ^ 2 * b ^ 2 - 1 : ℝ) : ℂ) * RKHS.kernel H z w 1 := by
  rw [kernelDefect_eq_gram, gram_of_quadratic Q hQ hquad]
  change ⟪RKHS.kerFun H z 1,
    ((a ^ 2 + ω ^ 2 * b ^ 2 : ℝ) : ℂ) • RKHS.kerFun H w 1 -
      RKHS.kerFun H w 1⟫_ℂ = _
  rw [inner_sub_right, inner_smul_right, RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp only [RCLike.inner_apply, map_one, mul_one]
  push_cast
  ring

/-- Exact return, with C1's nonzero kernel, selects precisely the ellipse. -/
-- Review role: MAIN | ReturnInvariant.ellipse_iff_return
theorem ellipse_iff_return (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {w : ℝ} (hquad : Q * Q = (-(w ^ 2 : ℝ) : ℂ) • 1)
    (hK : ∃ z v : X, RKHS.kernel H z v 1 ≠ 0) (a b : ℝ) :
    KernelTransport.ReturnsKernel (twoTerm Q a b) ↔ a ^ 2 + w ^ 2 * b ^ 2 = 1 := by
  rw [returns_iff_gram, gram_of_quadratic Q hQ hquad]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := PhaseResponse.exists_nonzero_section hK
    have hv := congrArg (fun T : H →L[ℂ] H => T (RKHS.kerFun H z 1)) h
    have hs : ((a ^ 2 + w ^ 2 * b ^ 2 : ℝ) : ℂ) = 1 :=
      (smul_left_injective ℂ hz) (by simpa using hv)
    exact_mod_cast hs
  · intro h
    simp [h]

/-- The normalized generator I·id gives the full circle, not just 1 and i. -/
-- Review role: SUPPORT | ReturnInvariant.phase_return_iff
theorem phase_return_iff
    (hK : ∃ z v : X, RKHS.kernel H z v 1 ≠ 0) (a b : ℝ) :
    KernelTransport.ReturnsKernel (twoTerm (Complex.I • (1 : H →L[ℂ] H)) a b) ↔
      a ^ 2 + b ^ 2 = 1 := by
  have hskew : (Complex.I • (1 : H →L[ℂ] H)).adjoint =
      -(Complex.I • (1 : H →L[ℂ] H)) := by
    change star (Complex.I • (1 : H →L[ℂ] H)) = _
    simp
  have hquad : (Complex.I • (1 : H →L[ℂ] H)) * (Complex.I • 1) =
      (-((1 : ℝ) ^ 2) : ℂ) • 1 := by
    simp [smul_smul, Complex.I_mul_I]
  simpa using ellipse_iff_return _ hskew (w := 1) (by simpa using hquad) hK a b

/-- Every actual eigenmode must satisfy the same coefficient invariant. -/
-- Review role: SUPPORT | ReturnInvariant.eigenmode_invariant
theorem eigenmode_invariant (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b w : ℝ} (hreturn : KernelTransport.ReturnsKernel (twoTerm Q a b))
    {v : H} (hv : v ≠ 0) (heigen : Q v = ((w : ℂ) * Complex.I) • v) :
    a ^ 2 + w ^ 2 * b ^ 2 = 1 := by
  have h := congrArg (fun T : H →L[ℂ] H => T v)
    ((twoTerm_returns_iff Q hQ a b).mp hreturn)
  have hQv : Q (Q v) = (-(w ^ 2 : ℝ) : ℂ) • v := by
    rw [heigen, map_smul, heigen, smul_smul]
    congr 1
    calc
      ((w : ℂ) * Complex.I) * ((w : ℂ) * Complex.I) =
        (w : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (-(w ^ 2 : ℝ) : ℂ) := by simp
  change ((a ^ 2 : ℝ) : ℂ) • v - ((b ^ 2 : ℝ) : ℂ) • Q (Q v) = v at h
  rw [hQv] at h
  have hc : ((a ^ 2 + w ^ 2 * b ^ 2 : ℝ) : ℂ) • v = (1 : ℂ) • v := by
    calc
      _ = ((a ^ 2 : ℝ) : ℂ) • v - ((b ^ 2 : ℝ) : ℂ) •
          (-(w ^ 2 : ℝ) : ℂ) • v := by push_cast; module
      _ = v := h
      _ = (1 : ℂ) • v := (one_smul ℂ v).symm
  have heq := (smul_left_injective ℂ hv) hc
  exact_mod_cast heq

/-- Kernel-preserving transports remain so on composition. -/
-- Review role: SUPPORT | ReturnInvariant.returns_mul
theorem returns_mul (T U : H →L[ℂ] H)
    (hT : KernelTransport.ReturnsKernel T) (hU : KernelTransport.ReturnsKernel U) :
    KernelTransport.ReturnsKernel (T * U) := by
  intro z w
  change ⟪T (U (RKHS.kerFun H z 1)), T (U (RKHS.kerFun H w 1))⟫_ℂ = _
  rw [KernelTransport.inner_preserved T hT]
  exact hU z w

end Kernel

/-- Multiplication preserves the same invariant, so successive returns compose. -/
-- Review role: SUPPORT | ReturnInvariant.ellipse_multiplicative
theorem ellipse_multiplicative (w a b c d : ℝ) :
    (a * c - w ^ 2 * b * d) ^ 2 + w ^ 2 * (a * d + b * c) ^ 2 =
      (a ^ 2 + w ^ 2 * b ^ 2) * (c ^ 2 + w ^ 2 * d ^ 2) := by ring

/-- A common nontrivial two-term return cannot support different squared frequencies. -/
-- Review role: SUPPORT | ReturnInvariant.frequency_square_eq
theorem frequency_square_eq {a b w₁ w₂ : ℝ} (hb : b ≠ 0)
    (h₁ : a ^ 2 + w₁ ^ 2 * b ^ 2 = 1)
    (h₂ : a ^ 2 + w₂ ^ 2 * b ^ 2 = 1) : w₁ ^ 2 = w₂ ^ 2 := by
  exact (mul_right_cancel₀ (pow_ne_zero 2 hb)) (by linarith)

/-- Matrix of a I + b Q in a real cyclic basis (u, Q u), when that is a basis. -/
-- Review role: SUPPORT | ReturnInvariant.returnMatrix
def returnMatrix (w a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, -(w ^ 2) * b; b, a]

-- Review role: SUPPORT | ReturnInvariant.det_returnMatrix
theorem det_returnMatrix (w a b : ℝ) :
    (returnMatrix w a b).det = a ^ 2 + w ^ 2 * b ^ 2 := by
  simp [returnMatrix, Matrix.det_fin_two]
  ring

end Drk.DRK.ReturnInvariant
