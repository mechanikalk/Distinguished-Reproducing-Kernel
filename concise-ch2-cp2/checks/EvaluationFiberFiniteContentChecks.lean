import Drk.Papers.NoFreeParameters.EvaluationFiberFiniteContent
import Drk.Papers.NoFreeParameters.GlobalReturnRealization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Check the finite residual supplier on the actual shared return, and
separately test why both real generators and carrier invertibility matter.
The small diagnostic RKHSs below are not proposed DRK countermodels. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL EvaluationFiberFiniteContent GlobalReturnRealization
open GlobalReturnSuccessor
open scoped InnerProductSpace

section Actual
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ChartBall ℂ]
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

private def origin : ChartBall := ⟨0, by norm_num [Fin.sum_univ_two]⟩

-- Both signed constructions supply the finite residual cancellations from
-- the SAME sectionOperator and its already calculated actual point action.
-- The new theorem then derives all zero fibers without a second lift.
example (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (hK : ∀ z w : ChartBall, RKHS.kernel H z w 1 =
      KernelJetCarrier.kernel compact 3 z.val w.val) (x : ChartBall) (f : H) :
    let F := ballEquiv δ ν hδ hν
    let T := sectionOperator compact δ ν hδ hν Subtype.val F
      (ball_coordinates δ ν hδ hν) hK
    f x = 0 ↔ (T f) (F x) = 0 := by
  let F := ballEquiv δ ν hδ hν
  let T := sectionOperator compact δ ν hδ hν Subtype.val F
    (ball_coordinates δ ν hδ hν) hK
  let U : H ≃ₗᵢ[ℝ] H := {
    toLinearEquiv := T.toLinearEquiv.restrictScalars ℝ
    norm_map' := T.norm_map }
  have hzero (z : ChartBall) : RKHS.kernel H z origin 1 = 1 := by
    rw [hK]
    cases compact <;> simp [origin, KernelJetCarrier.kernel, KernelJetCarrier.overlap]
  have hr (w : ChartBall) : (U (residual (H := H) origin x w)) (F x) = 0 := by
    change (T (residual (H := H) origin x w)) (F x) = 0
    rw [sectionOperator_apply, F.symm_apply_apply]
    exact residual_vanishes origin hzero x w
  have hi (w : ChartBall) : (U (Complex.I • residual (H := H) origin x w)) (F x) = 0 := by
    change (T (Complex.I • residual (H := H) origin x w)) (F x) = 0
    rw [sectionOperator_apply, F.symm_apply_apply, RKHS.coe_smul, Pi.smul_apply,
      residual_vanishes origin hzero x w, smul_zero]
  exact zero_fiber_iff_of_finite_tests origin hzero U x (F x) hr hi f
end Actual

section Constant
private instance : RKHS ℂ ℂ Unit ℂ where
  coeCLM := ContinuousLinearMap.pi (fun _ : Unit => ContinuousLinearMap.id ℂ ℂ)
  coeCLM_injective := by
    intro f g h
    exact congrFun h ()

private theorem constant_section : RKHS.kerFun ℂ () 1 = 1 := by
  apply ext_inner_right ℂ
  intro f
  rw [RKHS.kerFun_inner]
  rfl

private theorem constant_kernel (x y : Unit) : RKHS.kernel ℂ x y 1 = 1 := by
  cases x
  cases y
  rw [← RKHS.kerFun_apply, constant_section]
  rfl

private theorem constant_residual (x y z : Unit) : residual (H := ℂ) x y z = 0 := by
  cases x
  cases y
  cases z
  simp [EvaluationFiberFiniteContent.residual, constant_kernel]

-- The finite tests permit a genuinely conjugate-linear isometry. They do
-- not select the complex-linear category before the full fiber calculation.
example (f : ℂ) : f = 0 ↔ star f = 0 := by
  exact zero_fiber_iff_of_finite_tests () (fun x => constant_kernel x ())
    Complex.conjLIE () () (by intro w; simp [constant_residual])
      (by intro w; simp [constant_residual]) f

-- Dropping invertibility would be invalid: the zero real map passes every
-- finite residual test but annihilates a nonzero evaluated section.
example :
    (∀ w : Unit, ((0 : ℂ →L[ℝ] ℂ) (residual (H := ℂ) () () w)) () = 0) ∧
      ¬ ((1 : ℂ) = 0 ↔ ((0 : ℂ →L[ℝ] ℂ) 1) = 0) := by
  simp

-- The constructed scalar readout retains a global sign; no origin-section
-- fixedness or normalization of the transported output is imposed.
example (c : ℂ) :
    valueMap () (-(ContinuousLinearMap.id ℝ ℂ)) () c = -c := by
  change -(RKHS.kerFun ℂ () c) = -c
  have h := (RKHS.kerFun ℂ ()).map_smul c (1 : ℂ)
  simpa [constant_section] using congrArg Neg.neg h
end Constant

section TwoReal
private abbrev Two := EuclideanSpace ℂ (Fin 2)
private instance : RKHS ℂ Two ℝ ℂ where
  coeCLM := ContinuousLinearMap.pi (fun z : ℝ =>
    PiLp.proj 2 (fun _ : Fin 2 => ℂ) 0 + (z : ℂ) • PiLp.proj 2 (fun _ : Fin 2 => ℂ) 1)
  coeCLM_injective := by
    intro f g h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change f.ofLp 0 + (0 : ℂ) * f.ofLp 1 = g.ofLp 0 + 0 * g.ofLp 1 at h0
    change f.ofLp 0 + (1 : ℂ) * f.ofLp 1 = g.ofLp 0 + 1 * g.ofLp 1 at h1
    simp only [zero_mul, add_zero] at h0
    simp only [one_mul, h0, add_right_inj] at h1
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1

private theorem real_section_formula (w : ℝ) :
    RKHS.kerFun Two w 1 =
      EuclideanSpace.single 0 1 + (w : ℂ) • EuclideanSpace.single 1 1 := by
  apply ext_inner_right ℂ
  intro f
  rw [RKHS.kerFun_inner, inner_add_left, inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  change ⟪(1 : ℂ), f.ofLp 0 + (w : ℂ) * f.ofLp 1⟫_ℂ = _
  simp

private def imaginaryCoefficient : Two →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) 1).restrictScalars ℝ))

-- On a real label chart, the first coherent family alone need not determine
-- a real-linear functional. Its i copy is essential to the new supplier.
example : (∀ w : ℝ, imaginaryCoefficient (RKHS.kerFun Two w 1) = 0) ∧
    imaginaryCoefficient (Complex.I • RKHS.kerFun Two (1 : ℝ) 1) ≠ 0 := by
  constructor
  · intro w
    simp [imaginaryCoefficient, real_section_formula, EuclideanSpace.single]
  · norm_num [imaginaryCoefficient, real_section_formula, EuclideanSpace.single]
end TwoReal

#print axioms real_functional_eq_zero_of_section_pairs
#print axioms residual_vanishes
#print axioms evaluation_factorization_of_finite_tests
#print axioms valueMap_surjective_of_finite_tests
#print axioms zero_fiber_iff_of_finite_tests
