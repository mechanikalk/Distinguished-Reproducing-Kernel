import Drk.Papers.NoFreeParameters.KernelFiberExactTransport
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Concrete normalized affine-polynomial RKHS checks. A global minus sign
is allowed on sections and need not fix the constant section; the calculated
weights still cancel in the literal kernel. The reference test carrier is not
a DRK candidate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
open Drk.FPL.KernelFiberExactTransport

private abbrev Two := EuclideanSpace ℂ (Fin 2)

private instance : RKHS ℂ Two ℂ ℂ where
  coeCLM := ContinuousLinearMap.pi (fun z =>
    PiLp.proj 2 (fun _ : Fin 2 => ℂ) 0 + z • PiLp.proj 2 (fun _ : Fin 2 => ℂ) 1)
  coeCLM_injective := by
    intro f g h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change f.ofLp 0 + 0 * f.ofLp 1 = g.ofLp 0 + 0 * g.ofLp 1 at h0
    change f.ofLp 0 + 1 * f.ofLp 1 = g.ofLp 0 + 1 * g.ofLp 1 at h1
    simp only [zero_mul, add_zero] at h0
    simp only [one_mul, h0, add_right_inj] at h1
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1

private theorem section_formula (w : ℂ) :
    RKHS.kerFun Two w 1 =
      EuclideanSpace.single 0 1 + star w • EuclideanSpace.single 1 1 := by
  apply ext_inner_right ℂ
  intro f
  rw [RKHS.kerFun_inner, inner_add_left, inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  change ⟪(1 : ℂ), f.ofLp 0 + w * f.ofLp 1⟫_ℂ = _
  simp

private theorem kernel_formula (z w : ℂ) :
    RKHS.kernel Two z w 1 = 1 + z * star w := by
  rw [← RKHS.kerFun_apply, section_formula]
  change (EuclideanSpace.single 0 (1 : ℂ) + star w •
    EuclideanSpace.single 1 1 : Two).ofLp 0 +
    z * (EuclideanSpace.single 0 (1 : ℂ) + star w •
      EuclideanSpace.single 1 1 : Two).ofLp 1 = _
  simp [EuclideanSpace.single]

private theorem at_origin (z : ℂ) : RKHS.kernel Two z 0 1 = 1 := by
  simp [kernel_formula]

-- Nullspace transport does not require fixing the origin section itself.
example :
    (LinearIsometryEquiv.neg ℂ : Two ≃ₗᵢ[ℂ] Two)
      (RKHS.kerFun Two 0 1) ≠ RKHS.kerFun Two 0 1 := by
  intro h
  have h0 := congrArg (fun f : Two => f.ofLp 0) h
  change (-(RKHS.kerFun Two 0 1)).ofLp 0 = (RKHS.kerFun Two 0 1).ofLp 0 at h0
  norm_num [section_formula,
    EuclideanSpace.single] at h0

-- Its actual evaluation multiplier is -1, not a supplied transport weight.
example (z : ℂ) :
    RKHS.coeCLM ℂ ((LinearIsometryEquiv.neg ℂ : Two ≃ₗᵢ[ℂ] Two)
      (RKHS.kerFun Two 0 1)) z = -1 := by
  change RKHS.coeCLM ℂ (-RKHS.kerFun Two 0 1) z = -1
  rw [map_neg, Pi.neg_apply, RKHS.coeCLM_apply, RKHS.kerFun_apply, at_origin]

-- Only evaluation nullspaces and isometry are provided; bare equality follows.
example : ∀ z w : ℂ, RKHS.kernel Two (id z) (id w) 1 = RKHS.kernel Two z w 1 := by
  apply exact_kernel_of_fibers 0 at_origin
    (LinearIsometryEquiv.neg ℂ : Two ≃ₗᵢ[ℂ] Two) id rfl
  intro z f hf
  change RKHS.coeCLM ℂ (-f) z = 0
  rw [map_neg, Pi.neg_apply, RKHS.coeCLM_apply, hf, neg_zero]

-- A real isometry with the same complex scalar action uses the same endpoint.
example : ∀ z w : ℂ, RKHS.kernel Two (id z) (id w) 1 = RKHS.kernel Two z w 1 := by
  refine exact_kernel_of_real_fibers 0 at_origin
    (LinearIsometryEquiv.neg ℝ : Two ≃ₗᵢ[ℝ] Two) ?_ id rfl
      ?_
  · intro c f
    change -(c • f) = c • (-f)
    exact (smul_neg c f).symm
  · intro z f hf
    change RKHS.coeCLM ℂ (-f) z = 0
    rw [map_neg, Pi.neg_apply, RKHS.coeCLM_apply, hf, neg_zero]

-- Conjugating the label is a different scalar category: the same normalized
-- kernel is not invariant, even on two strict interior probes.
example : RKHS.kernel Two (star (Complex.I / 2)) (star (1 / 2)) 1 ≠
    RKHS.kernel Two (Complex.I / 2) (1 / 2) 1 := by
  intro h
  have him := congrArg Complex.im h
  norm_num [kernel_formula, map_div₀, map_ofNat] at him

#print axioms weighted_kernel_of_fibers
#print axioms exact_kernel_of_fibers
#print axioms exact_kernel_of_real_fibers
#print axioms no_compact_conjugating_slice
