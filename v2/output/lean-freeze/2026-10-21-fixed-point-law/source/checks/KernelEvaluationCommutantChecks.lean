import Drk.Papers.NoFreeParameters.KernelEvaluationCommutant
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Concrete affine-polynomial RKHS regression checks of the full energy
family calculation. This test carrier is not a DRK candidate. The final two
checks use arbitrary complete scalar RKHSs, with no finite-rank hypothesis. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
open Drk.FPL.KernelEvaluationCommutant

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

private theorem nonreal : ∃ z w : ℂ, (RKHS.kernel Two z w 1).im ≠ 0 := by
  refine ⟨Complex.I / 2, 1 / 2, ?_⟩
  norm_num [kernel_formula, map_div₀, map_ofNat]

-- Normalization and the required nonreal value are computed in this RKHS.
example : RKHS.kernel Two (Complex.I / 2) (1 / 2) 1 = 1 + Complex.I / 4 := by
  rw [kernel_formula]
  simp
  ring

-- E*E acts on the complete affine section, including its nonconstant term.
example (f : Two) :
    energy (1 : ℂ) f = (f.ofLp 0 + f.ofLp 1) •
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
  rw [energy_apply, section_formula]
  change (f.ofLp 0 + 1 * f.ofLp 1) • _ = _
  simp

-- Common commutation forces a single scalar even for a merely real map.
example (T : Two →ₗ[ℝ] Two)
    (h : ∀ z f, T (energy z f) = energy z (T f)) :
    ∃ a : ℂ, ∀ f, T f = a • f := commutant_scalar 0 at_origin nonreal T h

-- Fixing the constant section identifies that scalar as one.
example (T : Two →ₗ[ℝ] Two)
    (h : ∀ z f, T (energy z f) = energy z (T f))
    (h0 : T (RKHS.kerFun Two (0 : ℂ) 1) = RKHS.kerFun Two 0 1) :
    ∀ f, T f = f := by
  obtain ⟨a, ha⟩ := commutant_scalar 0 at_origin nonreal T h
  have he := congrArg (fun f : Two => f.ofLp 0) ((ha _).symm.trans h0)
  have ha1 : a = 1 := by
    simpa [section_formula, EuclideanSpace.single] using he
  simpa [ha1] using ha

section ArbitraryCarrier

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

-- No dimension bound is needed, including for a genuinely bounded real map.
example (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0)
    (T : H →L[ℝ] H) (h : ∀ x f, T (energy x f) = energy x (T f)) :
    ∃ a : ℂ, ∀ f, T f = a • f :=
  commutant_scalar o hzero hnonreal T.toLinearMap h

-- The same full energy family derives, rather than assumes, one global
-- scalar category. No fixed finite-dimensional section subspace is supplied.
example (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0)
    (U : H ≃L[ℝ] H) (e : X → X) (he : Function.Surjective e)
    (a : X → ℝ) (ha : ∀ x, a x ≠ 0)
    (h : ∀ x f, U (energy x f) = a x • energy (e x) (U f)) :
    (∀ c : ℂ, ∀ f, U (c • f) = c • U f) ∨
      (∀ c : ℂ, ∀ f, U (c • f) = star c • U f) :=
  normalizer_complex_or_conjugate o hzero hnonreal U.toLinearEquiv e he a ha h

end ArbitraryCarrier

#print axioms energy_apply
#print axioms origin_reverse
#print axioms commutant_scalar
#print axioms scalar_commutes_energy
#print axioms normalizer_complex_or_conjugate
