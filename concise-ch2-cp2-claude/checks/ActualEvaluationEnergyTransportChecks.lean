import Drk.Papers.NoFreeParameters.ActualEvaluationEnergyTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL ActualEvaluationEnergyTransport GlobalReturnRealization
open GlobalReturnSuccessor KernelEvaluationCommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ChartBall ℂ]
    (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (hK : ∀ z w : ChartBall, RKHS.kernel H z w 1 =
      KernelJetCarrier.kernel compact 3 z.val w.val)

private def origin : ChartBall := ⟨0, by norm_num [Fin.sum_univ_two]⟩

private theorem ball_origin : ballEquiv δ ν hδ hν origin = origin := by
  apply Subtype.ext
  rw [ball_coordinates]
  exact Matrix.mulVec_zero _

-- The actual ball supplies coverage and forward/backward covariance for
-- either kernel sign; no additional transport or inverse is selected.
example :
    let F := ballEquiv δ ν hδ hν
    let T := sectionOperator compact δ ν hδ hν Subtype.val F
      (ball_coordinates δ ν hδ hν) hK
    (∀ y, ∃ x, F x = y) ∧
      (∀ x f, T (energy x f) = energy (F x) (T f)) ∧
      (∀ x f, T.symm (energy (F x) f) = energy x (T.symm f)) := by
  obtain ⟨hbij, hf, hi⟩ := ball_energy_transport compact δ ν hδ hν hK
  exact ⟨hbij.2, hf, hi⟩

-- Determinant, adjoint, and exact kernel identities belong to the SAME Q.
-- Local energy covariance belongs to its SAME full section representation T.
example :
    let Q := sharedReturn δ ν
    let T := sectionOperator compact δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
      (ball_coordinates δ ν hδ hν) hK
    Q.conjTranspose * Q = 1 ∧ Q * Q = -1 ∧ Q.det = 1 ∧
      (∀ z w, KernelJetCarrier.kernel compact 3 (Q.mulVec z) (Q.mulVec w) =
        KernelJetCarrier.kernel compact 3 z w) ∧
      (∀ x f, T (energy x f) = energy (ballEquiv δ ν hδ hν x) (T f)) := by
  exact (joint_return_energy_certificate compact δ ν hδ hν Subtype.val
    (ballEquiv δ ν hδ hν) (ball_coordinates δ ν hδ hν) hK).2

-- At the actual fixed origin the moving-label law becomes commutation.
example (f : H) :
    sectionOperator compact δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
      (ball_coordinates δ ν hδ hν) hK (energy origin f) =
      energy origin (sectionOperator compact δ ν hδ hν Subtype.val
        (ballEquiv δ ν hδ hν) (ball_coordinates δ ν hδ hν) hK f) := by
  rw [sectionOperator_energy]
  exact congrArg (fun x : ChartBall => energy x
    (sectionOperator compact δ ν hδ hν Subtype.val
      (ballEquiv δ ν hδ hν) (ball_coordinates δ ν hδ hν) hK f))
    (ball_origin δ ν hδ hν)

-- The actual nonzero constant section is fixed by T. In particular Q²=-I
-- is not silently asserted for the full RKHS section representation.
example :
    let T := sectionOperator compact δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
      (ball_coordinates δ ν hδ hν) hK
    let k := RKHS.kerFun H origin 1
    T (T k) = k ∧ T (T k) ≠ -k := by
  dsimp only
  have ht : sectionOperator compact δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
      (ball_coordinates δ ν hδ hν) hK (RKHS.kerFun H origin 1) =
        RKHS.kerFun H origin 1 := by
    rw [sectionOperator_section]
    exact congrArg (fun x : ChartBall => RKHS.kerFun H x 1)
      (ball_origin δ ν hδ hν)
  rw [ht, ht]
  refine ⟨rfl, ?_⟩
  intro h
  have he := congrArg (fun f : H => f origin) h
  dsimp only at he
  rw [RKHS.coe_neg, Pi.neg_apply, RKHS.kerFun_apply, hK] at he
  cases compact <;>
    norm_num [origin, KernelJetCarrier.kernel, KernelJetCarrier.overlap] at he

#print axioms sectionOperator_energy
#print axioms sectionOperator_inverse_energy
#print axioms joint_return_energy_certificate
#print axioms ball_energy_transport
