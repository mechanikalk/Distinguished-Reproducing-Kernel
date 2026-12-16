import Drk.Papers.NoFreeParameters.GeneratedOperatorCoherence

noncomputable section

open Drk.DRK.KernelSectionExtension Drk.FPL.GeneratedOperatorCoherence

section InverseLabels

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

-- A label symmetry and its inverse generate inverse full operators. This is
-- obtained from their kernel calculation, not supplied as an operator law.
example (f : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (f z) (f w) 1 = RKHS.kernel H z w 1) :
    (operator (weightedImages (H := H) f (fun _ => 1))).comp
      (operator (weightedImages (H := H) f.symm (fun _ => 1))) =
        ContinuousLinearMap.id ℂ H := by
  have hforward : ∀ z w, (1 : ℂ) * star (1 : ℂ) *
      RKHS.kernel H (f z) (f w) 1 = RKHS.kernel H z w 1 := by
    simpa using hK
  have hbackward : ∀ z w, (1 : ℂ) * star (1 : ℂ) *
      RKHS.kernel H (f.symm z) (f.symm w) 1 = RKHS.kernel H z w 1 := by
    intro z w
    simpa using (hK (f.symm z) (f.symm w)).symm
  rw [← operator_comp f f.symm (fun _ => 1) (fun _ => 1) hforward hbackward]
  have hgram : GramPreserving (weightedImages (H := H)
      ((f : X → X) ∘ (f.symm : X → X)) (fun _ => (1 : ℂ) * 1)) :=
    weightedImages_gram _ _
      (weighted_covariance_comp f f.symm (fun _ => 1) (fun _ => 1) hforward hbackward)
  apply operator_unique _ hgram
  intro x
  simp [weightedImages]

end InverseLabels

section RetainedPhase

private instance : RKHS ℂ ℂ Unit ℂ where
  coeCLM := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)
  coeCLM_injective := by
    intro z w h
    exact congrFun h ()

private theorem phase_covariance (z w : Unit) :
    Complex.I * star Complex.I * RKHS.kernel ℂ z w 1 = RKHS.kernel ℂ z w 1 := by
  simp [Complex.conj_I]

-- Two prescribed i line factors give -1. Their generated section operator
-- retains this phase on every section; it is not silently reset to one.
example (a : ℂ) :
    operator (weightedImages (H := ℂ) (id : Unit → Unit) (fun _ => Complex.I))
      (operator (weightedImages (H := ℂ) (id : Unit → Unit) (fun _ => Complex.I)) a) =
        -a := by
  have hcomp := operator_comp (H := ℂ) (id : Unit → Unit) id
    (fun _ => Complex.I) (fun _ => Complex.I) phase_covariance phase_covariance
  have hgram : GramPreserving (weightedImages (H := ℂ) (id ∘ id : Unit → Unit)
      (fun _ => Complex.I * Complex.I)) :=
    weightedImages_gram _ _
      (weighted_covariance_comp (H := ℂ) id id
        (fun _ => Complex.I) (fun _ => Complex.I) phase_covariance phase_covariance)
  have hid := operator_unique _ hgram (-ContinuousLinearMap.id ℂ ℂ) (by
    intro x
    simp [weightedImages])
  have heq := hcomp.symm.trans hid
  have h := congrArg (fun T : ℂ →L[ℂ] ℂ => T a) heq
  simpa using h

end RetainedPhase

#print axioms composite_weight_ne_zero
#print axioms weighted_covariance_comp
#print axioms operator_comp
#print axioms projective_operator_comp
