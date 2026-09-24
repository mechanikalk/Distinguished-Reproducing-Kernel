import Drk.Papers.DistinguishedReproducingKernel.KernelTransport
import Drk.Papers.DistinguishedReproducingKernel.PhaseResponse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The exact Gram-return invariant in the real two-term family `a I + b Q`.

For skew `Q`, `a I + b Q` returns the kernel iff `a² I − b² Q² = I`. With
`b ≠ 0` this forces the quadratic relation `Q² = ((a²−1)/b²) I`; a nonzero
response `Q v ≠ 0` then forces `a² < 1`, hence a negative coefficient. The
downstream structure `Drk.FPL.ReturnRealization` packages these consequences.

Identifying this family with the intrinsic DRK boundary action is separate:
nothing here derives the two-term form from the datum.
-/

noncomputable section
namespace Drk.DRK.ReturnInvariant

open scoped InnerProductSpace
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

def twoTerm (Q : H →L[ℂ] H) (a b : ℝ) : H →L[ℂ] H :=
  (a : ℂ) • 1 + (b : ℂ) • Q

/-- The complete Gram operator, before assuming a quadratic relation. -/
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

/-- For skew `Q` the adjoint of the two-term transport is a linear polynomial in it. -/
theorem twoTerm_adjoint (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ) :
    (twoTerm Q a b).adjoint = ((2 * a : ℝ) : ℂ) • 1 - twoTerm Q a b := by
  change star (twoTerm Q a b) = _
  have hs : star Q = -Q := hQ
  simp only [twoTerm, star_add, star_smul, star_one, Complex.star_def,
    Complex.conj_ofReal, hs]
  push_cast
  module

section Kernel

variable {X : Type*} [RKHS ℂ H X ℂ]

/-- Exact Gram return is equivalent to its operator invariant. -/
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
theorem twoTerm_returns_iff (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ) :
    KernelTransport.ReturnsKernel (twoTerm Q a b) ↔
      ((a ^ 2 : ℝ) : ℂ) • 1 - ((b ^ 2 : ℝ) : ℂ) • (Q * Q) = 1 := by
  rw [returns_iff_gram, gram_identity Q hQ]

/-- A nontrivial mixed return forces the quadratic relation; it is not assumed. -/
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

/-- For a nontrivial mixed return, the forced quadratic relation is also sufficient. -/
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

/-- A nonzero response under a nontrivial exact mixed return bounds the real
coefficient: `a² < 1`. This is the only place the response `Q v ≠ 0` enters. -/
theorem sq_lt_one_of_return (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b : ℝ} (hb : b ≠ 0) (hreturn : KernelTransport.ReturnsKernel (twoTerm Q a b))
    {v : H} (hv : Q v ≠ 0) : a ^ 2 < 1 := by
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
  by_contra! hn
  have hnonneg := mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg ‖v‖)
  nlinarith

/-- With the quadratic frequency identified, the operator invariant is scalar. -/
theorem gram_of_quadratic (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {w : ℝ} (hquad : Q * Q = (-(w ^ 2 : ℝ) : ℂ) • 1) (a b : ℝ) :
    (twoTerm Q a b).adjoint * twoTerm Q a b =
      ((a ^ 2 + w ^ 2 * b ^ 2 : ℝ) : ℂ) • 1 := by
  rw [gram_identity Q hQ, hquad]
  push_cast
  module

/-- The returned kernel minus the maintained kernel, at one pair of points. -/
def kernelDefect (T : H →L[ℂ] H) (z w : X) : ℂ :=
  ⟪T (RKHS.kerFun H z 1), T (RKHS.kerFun H w 1)⟫_ℂ - RKHS.kernel H z w 1

/-- The operator defect can be read directly from the two-point kernel. -/
theorem kernelDefect_eq_gram (T : H →L[ℂ] H) (z w : X) :
    kernelDefect T z w =
      ⟪RKHS.kerFun H z 1, (T.adjoint * T - 1) (RKHS.kerFun H w 1)⟫_ℂ := by
  unfold kernelDefect
  change _ = ⟪RKHS.kerFun H z 1,
    T.adjoint (T (RKHS.kerFun H w 1)) - RKHS.kerFun H w 1⟫_ℂ
  rw [inner_sub_right, T.adjoint_inner_right, RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

theorem returns_iff_defect_zero (T : H →L[ℂ] H) :
    KernelTransport.ReturnsKernel T ↔ ∀ z w : X, kernelDefect T z w = 0 := by
  simp only [KernelTransport.ReturnsKernel, kernelDefect, sub_eq_zero]

/-- A single nonzero kernel defect excludes exact return. -/
theorem not_returns_of_defect_ne_zero (T : H →L[ℂ] H) {z w : X}
    (h : kernelDefect T z w ≠ 0) : ¬ KernelTransport.ReturnsKernel T := by
  intro hreturn
  exact h ((returns_iff_defect_zero T).mp hreturn z w)

/-- Density guarantees a kernel-pair witness to any nonzero Gram defect. -/
theorem nonzero_gram_has_defect (T : H →L[ℂ] H) (h : T.adjoint * T ≠ 1) :
    ∃ z w : X, kernelDefect T z w ≠ 0 := by
  by_contra! hz
  exact h ((returns_iff_gram T).mp ((returns_iff_defect_zero T).mpr hz))

/-- The scalar defect factor multiplies the existing kernel, with no repair. -/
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

/-- Exact return, with a nonzero kernel, selects precisely the ellipse. -/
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

/-- Exact return inverts the two-term transport by a polynomial in itself:
`x = 2a·Tx − T(Tx)`. This is the algebraic core of every "containment gives
exhaustion" argument; see `Drk.FPL.Selection.c7_of_return_containment`. -/
theorem twoTerm_inverse_identity (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hK : KernelTransport.ReturnsKernel (twoTerm Q a b)) (x : H) :
    ((2 * a : ℝ) : ℂ) • twoTerm Q a b x - twoTerm Q a b (twoTerm Q a b x) = x := by
  have hleft := KernelTransport.adjoint_comp_eq_id (twoTerm Q a b) hK
  rw [twoTerm_adjoint Q hQ] at hleft
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.id_apply] using
    congrArg (fun S : H →L[ℂ] H => S x) hleft

end Kernel
end Drk.DRK.ReturnInvariant
