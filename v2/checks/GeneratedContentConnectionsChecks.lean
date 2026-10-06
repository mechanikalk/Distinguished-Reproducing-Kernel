import Drk.Papers.NoFreeParameters.GeneratedContentConnections

noncomputable section
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.GlobalReturnRealization
  Drk.FPL.GeneratedContentConnections Drk.FPL.KernelJetCarrier

#print axioms contentSection
#print axioms contentSection_eq_iff
#print axioms successor_contentSection
#print axioms iterate_contentSection
#print axioms operator_unique_of_actual_content

section BothSigns

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (coord : X → Vec) (f : X ≃ X)
    (hcoord : ∀ x, coord (f x) = (sharedReturn δ ν).mulVec (coord x))
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact 3 (coord z) (coord w))

-- The actual content has exactly one section representative. Neither that
-- section nor a duplicate representation proof is supplied by the caller.
example {Index : Type*} {s : State compact Index}
    (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Index).admitted s)
    (i : Index) : ∃! a : H, ∀ x, a x = (s.content i : Section) (coord x) := by
  refine ⟨contentSection compact δ ν hδ hν coord f hcoord hK hs i, ?_, ?_⟩
  · exact (contentSection_eq_iff compact δ ν hδ hν coord f hcoord hK hs i _).mp rfl
  · intro a ha
    exact (contentSection_eq_iff compact δ ν hδ hν coord f hcoord hK hs i a).mpr ha

-- The only candidate-operator condition is that it represent the existing
-- admitted actual successor content. Gram preservation is not an input.
example (T : H →L[ℂ] H)
    (hactual : ∀ (s : State compact Unit)
      (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Unit).admitted s)
      (x : X),
      (T (contentSection compact δ ν hδ hν coord f hcoord hK hs ())) x =
        (((proposal compact Unit δ ν).successor s).content () : Section) (coord x)) :
    T = (sectionOperator compact δ ν hδ hν coord f hcoord hK).toLinearIsometry.toContinuousLinearMap :=
  operator_unique_of_actual_content compact δ ν hδ hν coord f hcoord hK T hactual

end BothSigns

section Ball

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ChartBall ℂ]
    (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (hK : ∀ z w : ChartBall, RKHS.kernel H z w 1 = kernel false 3 z.val w.val)

-- In the actual ball domain the coordinate action is already calculated.
-- Arbitrary evolving indexed content remains connected at every actual cycle.
example {Index : Type*} {s : State false Index}
    (hs : (analyticDomain false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
      (ball_coordinates δ ν hδ hν) hK Index).admitted s) (i : Index) (n : ℕ) :
    contentSection false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
        (ball_coordinates δ ν hδ hν) hK
        (Drk.DRK.RecursiveResponse.orbit_admitted (proposal false Index δ ν)
          (analyticDomain false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
            (ball_coordinates δ ν hδ hν) hK Index)
          (analyticBranch false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
            (ball_coordinates δ ν hδ hν) hK Index) hs n) i =
      ((ballSectionOperator δ ν hδ hν hK : H → H)^[n])
        (contentSection false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
          (ball_coordinates δ ν hδ hν) hK hs i) :=
  iterate_contentSection false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
    (ball_coordinates δ ν hδ hν) hK hs i n

end Ball
