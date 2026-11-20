import Drk.Papers.NoFreeParameters.GlobalReturnRealization

noncomputable section
open Matrix Drk.FPL.GlobalReturnSuccessor Drk.FPL.GlobalReturnRealization
  Drk.FPL.KernelJetCarrier
open scoped InnerProductSpace

#print axioms ballEquiv
#print axioms ball_coordinates
#print axioms inverse_coordinates
#print axioms kernel_covariance
#print axioms sectionOperator
#print axioms kernelRealization
#print axioms sectionOperator_section
#print axioms sectionOperator_apply
#print axioms returnedKernel_eq_gramReturn
#print axioms actual_successor_content
#print axioms ballSectionOperator
#print axioms ball_actual_successor_content
#print axioms sectionOperator_symm_apply
#print axioms represented_successor_iff
#print axioms analyticDomain
#print axioms analyticBranch
#print axioms admitted_content_transport

section Domain

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (coord : X → Vec) (f : X ≃ X)
    (hcoord : ∀ x, coord (f x) = (sharedReturn δ ν).mulVec (coord x))
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact 3 (coord z) (coord w))

-- This is the original KernelRealization interface, with one restricted evaluator.
example (Index : Type*) (z w : X) :
    (kernelRealization compact δ ν coord hK Index).value z w =
      RKHS.kernel H z w 1 :=
  (kernelRealization compact δ ν coord hK Index).value_eq z w

-- Arbitrary represented content remains represented through every reproductive
-- cycle by powers of the SAME constructed completed operator, without reseeding.
example (Index : Type*) (s : State compact Index) (i : Index) (a : H)
    (ha : ∀ x, a x = (s.content i : Section) (coord x)) (n : ℕ) :
    ∀ x, (((sectionOperator compact δ ν hδ hν coord f hcoord hK : H → H)^[n]) a) x =
      ((((proposal compact Index δ ν).successor^[n]) s).content i : Section) (coord x) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact actual_successor_content compact δ ν hδ hν coord f hcoord hK Index
      (((proposal compact Index δ ν).successor^[n]) s) i
      (((sectionOperator compact δ ν hδ hν coord f hcoord hK : H → H)^[n]) a) ih x

-- The completed action preserves comparisons for all sections, not just generators.
example (a b : H) :
    ⟪sectionOperator compact δ ν hδ hν coord f hcoord hK a,
      sectionOperator compact δ ν hδ hν coord f hcoord hK b⟫_ℂ = ⟪a, b⟫_ℂ :=
  (sectionOperator compact δ ν hδ hν coord f hcoord hK).inner_map_map a b

-- After ANY number of actual cycles, analytic admission itself supplies each
-- section representative and its shared-operator update. No ha is supplied.
example (Index : Type*) {s : State compact Index}
    (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Index).admitted s)
    (n : ℕ) (i : Index) :
    let next := ((proposal compact Index δ ν).successor^[n]) s
    ∃ a : H, (∀ x, a x = (next.content i : Section) (coord x)) ∧
      ∀ x, (sectionOperator compact δ ν hδ hν coord f hcoord hK a) x =
        (((proposal compact Index δ ν).successor next).content i : Section) (coord x) := by
  have hn := Drk.DRK.RecursiveResponse.orbit_admitted (proposal compact Index δ ν)
    (analyticDomain compact δ ν hδ hν coord f hcoord hK Index)
    (analyticBranch compact δ ν hδ hν coord f hcoord hK Index) hs n
  exact admitted_content_transport compact δ ν hδ hν coord f hcoord hK Index hn i

end Domain

section Ball

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ChartBall ℂ]
    (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (hK : ∀ z w : ChartBall, RKHS.kernel H z w 1 = kernel false 3 z.val w.val)

-- In the noncompact specialization, neither a label bijection nor covariance
-- is an input. The canonical RKHS realization is explicitly retained.
example (Index : Type*) {s : State false Index}
    (hs : Admitted false Index δ ν s) (z w : ChartBall) :
    (kernelRealization false δ ν Subtype.val hK Index).evaluate
        (returnedKernel false Index δ ν s) z w =
      Drk.DRK.WholeStateResponse.gramReturn
        (ballSectionOperator δ ν hδ hν hK).toLinearIsometry.toContinuousLinearMap z w :=
  returnedKernel_eq_gramReturn false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
    (ball_coordinates δ ν hδ hν) hK Index hs z w

-- Ball predecessors use the calculated adjoint coordinate action.
example (z : ChartBall) :
    ((ballEquiv δ ν hδ hν).symm z).val =
      (sharedReturn δ ν).conjTranspose.mulVec z.val :=
  inverse_coordinates δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
    (ball_coordinates δ ν hδ hν) z

end Ball
