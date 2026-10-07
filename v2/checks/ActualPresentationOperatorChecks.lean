import Drk.Papers.NoFreeParameters.ActualPresentationOperator

/-!
The realized successor used here is supplied by the existing generated
presentations, not a candidate linear operator. Every indexed component is
retained, and a genuinely complex coefficient tests complex homogeneity.
The Hilbert check uses the same represented content and same shared return.
-/

noncomputable section
open Filter Topology
open Drk.FPL.ActualPresentationOperator Drk.FPL.GlobalReturnSuccessor
  Drk.FPL.GeneratedSectionPresentations Drk.FPL.IntrinsicPhaseSuccessor
  Drk.FPL.KernelJetCarrier

section FiniteContent

variable (compact : Bool)
    [TopologicalSpace (Kernel × State compact (Fin 3))]
    [T2Space (Kernel × State compact (Fin 3))]

-- All three indexed sections obey the SAME actual fixed-configuration rule.
-- The complex coefficient is not reduced to a real scalar or an overall phase.
example (s : State compact (Fin 3))
    (f g : Fin 3 → sectionSpan compact) :
    (fun i => (((gluedProposal compact (Fin 3)).successor
      (withContent s (f + (1 + Complex.I) • g))).content i : Section)) =
      (fun i => (((gluedProposal compact (Fin 3)).successor
        (withContent s f)).content i : Section) +
          (1 + Complex.I) • (((gluedProposal compact (Fin 3)).successor
            (withContent s g)).content i : Section)) := by
  funext i
  rw [actual_fixed_content_add (gluedProposal compact (Fin 3))
    (presentations_realize compact (Fin 3))]
  rw [actual_fixed_content_smul (gluedProposal compact (Fin 3))
    (presentations_realize compact (Fin 3))]

-- Every allowed decomposition of each input section computes the actual output.
-- There is no selected expansion and no supplied Hilbert operator.
example (s : State compact (Fin 3)) (e : Presentation s) :
    ∀ i, (((gluedProposal compact (Fin 3)).successor s).content i : Section) =
      Finsupp.linearCombination ℂ
        (fun w => kernelSection compact 3 ((stateGenerator s).mulVec w)) (e i).val := by
  intro i
  exact actual_finite_section_return (gluedProposal compact (Fin 3))
    (presentations_realize compact (Fin 3)) s e i

end FiniteContent

section HilbertReadout

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    (compact : Bool) {Index : Type*}
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]

-- A unique norm-preserving RKHS output is constructed for EVERY actual indexed
-- content component. Neither the output representatives nor a representing
-- operator are passed in; only the representations of the input sections are.
example (s : State compact Index) (hs : ValidFrame s)
    (coord : X → Vec) (F : X ≃ X)
    (hcoord : ∀ x, coord (F x) = (sharedReturn s.phase s.direction).mulVec (coord x))
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact 3 (coord z) (coord w))
    (a : Index → H) (ha : ∀ i x, a i x = (s.content i : Section) (coord x)) :
    ∀ i, ∃! b : H,
      (∀ x, b x = (((gluedProposal compact Index).successor s).content i : Section)
        (coord x)) ∧ ‖b‖ = ‖a i‖ := by
  intro i
  exact actual_content_unique_isometric_readout compact (gluedProposal compact Index)
    (presentations_realize compact Index) s hs coord F hcoord hK i (a i) (ha i)

end HilbertReadout

#print axioms successor_of_generated_limits
#print axioms actual_content_pullback
#print axioms actual_finite_section_return
#print axioms actual_fixed_content_add
#print axioms actual_fixed_content_smul
#print axioms produced_images_gram
#print axioms produced_extension_eq
#print axioms actual_content_generated_extension
#print axioms actual_content_unique_isometric_readout
#print axioms intrinsic_completed_operator_covariance
