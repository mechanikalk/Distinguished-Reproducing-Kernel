import Drk.Papers.NoFreeParameters.NormalizedEvaluationFiberTransport

/-! A concrete constant scalar RKHS tests the fixed-origin route precisely
where no nonreal kernel witness exists. The real value plane remains two-
dimensional, and a disconnected reflected action remains allowed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.NormalizedEvaluationFiberTransport
open scoped InnerProductSpace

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

-- This RKHS has no nonreal kernel comparison at all. It still has the full
-- real scalar plane, so the new fixed-origin scalar law applies to it.
example : ¬ ∃ x y : Unit, (RKHS.kernel ℂ x y 1).im ≠ 0 := by
  simp [constant_kernel]

-- Reflection is a legitimate single real isometry of these fibers. Its
-- shared scalar map is derived and is exactly conjugation, not assumed.
example (c : ℂ) : scalarReadout () Complex.conjLIE c = star c := by
  have h := common_evaluation_transport () (fun x => constant_kernel x ())
    Complex.conjLIE id rfl (by
      intro x f
      change f = 0 ↔ star f = 0
      simp) () c
  exact h.symm

-- Fixing the normalized origin label need not fix the constant section.
-- The derived O(2) scalar readout retains a nontrivial global phase.
example (c : ℂ) :
    scalarReadout () (LinearIsometryEquiv.neg ℝ : ℂ ≃ₗᵢ[ℝ] ℂ) c = -c := by
  change -(c * RKHS.kerFun ℂ () 1) = -c
  rw [constant_section, mul_one]

-- Even for K=1, a continuous identity-based family cannot end at reflection.
-- Zero-fiber preservation follows directly from each real isometry here.
example (U : ℝ → ℂ ≃ₗᵢ[ℝ] ℂ)
    (hc : ∀ z, Continuous (fun t => U t z))
    (h0 : U 0 = LinearIsometryEquiv.refl ℝ ℂ)
    (h1 : U 1 = Complex.conjLIE) : False := by
  have hnull : ∀ t (x : Unit) (f : ℂ), f x = 0 ↔ (U t f) (id x) = 0 := by
    intro t x f
    change f = 0 ↔ U t f = 0
    constructor
    · intro hf
      rw [hf, map_zero]
    · intro hf
      apply (U t).injective
      rw [hf, map_zero]
  have h := connected_complex_linear () (fun x => constant_kernel x ())
    U hc (fun _ => id) (fun _ => Function.surjective_id) (fun _ => rfl)
    hnull 0 h0 1 Complex.I (1 : ℂ)
  rw [h1] at h
  have hi := congrArg Complex.im h
  norm_num at hi

#print axioms origin_section_norm
#print axioms constant_section_transport
#print axioms common_evaluation_transport
#print axioms scalarReadout_norm
#print axioms scalarReadout_category
#print axioms complex_or_conjugate
#print axioms connected_complex_linear
#print axioms exact_kernel_connected
