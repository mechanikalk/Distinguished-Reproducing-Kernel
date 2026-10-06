import Drk.Papers.NoFreeParameters.ActualSuccessorJets

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Drk.FPL.ActualSuccessorJets Drk.FPL.GlobalReturnSuccessor
  Drk.FPL.GlobalReturnRealization Drk.FPL.KernelJetCarrier
open Filter Topology

#print axioms kernelSectionState_admitted
#print axioms successor_kernelSection_derivative
#print axioms successor_derivative_matrix_unique
#print axioms compact_jet_formula
#print axioms compact_jet_mem
#print axioms compactJetState_admitted
#print axioms compact_jet_successor
#print axioms sharedReturn_nonzero
#print axioms ball_kernelSectionState_admitted
#print axioms eventually_ball_kernelSectionState_admitted

-- This is the finite actual-return target with the calculated coefficients
-- a=0, b=1 and a nonzero SAME carrier Q, not a supplied hresponse equation.
example (δ : ℂ) (ν v : Vec) (hδ : ‖δ‖ = 1)
    (hν : ∑ i, Complex.normSq (ν i) = 1) :
    Admitted true Unit δ ν (compactJetState δ ν v) ∧
      sharedReturn δ ν ≠ 0 ∧
      (((proposal true Unit δ ν).successor (compactJetState δ ν v)).content () : Section) =
        (0 : ℝ) • jet 3 v + (1 : ℝ) • jet 3 ((sharedReturn δ ν).mulVec v) := by
  exact ⟨compactJetState_admitted δ ν hδ hν v, sharedReturn_nonzero δ ν hδ hν,
    by simpa using compact_jet_successor δ ν v⟩

-- Literal jet content actually changes under the original successor.
private theorem quarter_matrix : sharedReturn 1 ![1, 0] = !![0, 1; -1, 0] := by
  rw [sharedReturn, Drk.FPL.CarriedAnchorFrame.tangentGenerator_eq_pairBlock]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Drk.FPL.CommutatorSelection.pairBlock, Drk.FPL.CarriedAnchorFrame.companion]

example :
    (((proposal true Unit 1 ![1, 0]).successor
      (compactJetState 1 ![1, 0] ![1, 0])).content () : Section) ≠
      ((compactJetState 1 ![1, 0] ![1, 0]).content () : Section) := by
  rw [compact_jet_successor, quarter_matrix]
  intro h
  have he := congrFun h ![1, 0]
  norm_num [compactJetState, jet, overlap, mulVec, dotProduct, Fin.sum_univ_two] at he

section Ball

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ChartBall ℂ]
    (δ : ℂ) (ν : Vec) (hδ : ‖δ‖ = 1)
    (hν : ∑ i, Complex.normSq (ν i) = 1)
    (hK : ∀ z w : ChartBall, RKHS.kernel H z w 1 = kernel false 3 z.val w.val)

-- The noncompact derivative is taken through actual analytically admitted
-- states near zero and evaluated inside the ball. Neither finite jet-span
-- membership nor an H-valued derivative is assumed or asserted.
example (v : Vec) (z : ChartBall) :
    (∀ᶠ t : ℝ in 𝓝 0,
      (analyticDomain false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
        (ball_coordinates δ ν hδ hν) hK Unit).admitted
        (kernelSectionState false δ ν (t • v))) ∧
      HasDerivAt (fun t : ℝ =>
        (((proposal false Unit δ ν).successor
          (kernelSectionState false δ ν (t • v))).content () : Section) z.val)
        (jet 3 ((sharedReturn δ ν).mulVec v) z.val) 0 :=
  ⟨eventually_ball_kernelSectionState_admitted δ ν hδ hν hK v,
    successor_kernelSection_derivative false δ ν v z.val⟩

end Ball
