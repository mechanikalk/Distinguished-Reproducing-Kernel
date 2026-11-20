import Drk.Papers.NoFreeParameters.ConstructedUniqueness
import Drk.Papers.NoFreeParameters.RecursiveComplexCoverage
import Drk.Papers.NoFreeParameters.CompactReproductiveHilbert
import Drk.Papers.NoFreeParameters.CompactHomogeneousReturn

/-!
Independent compact closure of the implemented reproductive construction.

All fields, finite section presentations, outputs and histories below use
`compact = true`. No noncompact state, projection or face-switching map is an
input. The shared sign-parametric proofs supply the recursive closure and the
dimension selection; the actual compact branch supplies its own nonzero phase
response and unique specified history.

This is an acceptance theorem for the implemented compact cubic section model.
It does not assert that an arbitrary abstract proposal has these presentations,
or construct a projective quotient topology or a global integration measure.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactReproductiveClosure

open DRK Filter GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open GeneratedSectionPresentations CarriedAnchorFrame
open ReproductiveSpecificationSymmetry
open scoped ActualStateTopology

/-- A compact branch exists and realizes its own evaluated presentations.
Every admitted initial state has one full specified history. At every event
of that history the same generator has trace zero, square minus identity,
determinant one, and a nonzero calculated phase derivative. All these are
conclusions about the actual compact construction, not supplied identities. -/
-- Review role: MAIN | CompactReproductiveClosure.compact_recursive_closure
theorem compact_recursive_closure (Index : Type*) :
    (gluedDomain true Index).ReproductiveBranch ∧
      Analytic.Realizes (presentations true Index) atTop (gluedProposal true Index) ∧
      ∀ (s : State true Index), GluedAdmitted true Index s →
        (∃! h : (ℕ → State true Index) × (ℕ → Kernel),
          h.1 0 = s ∧ ∀ n, Specification (h.1 n) (h.2 n, h.1 (n + 1))) ∧
        ∀ n : ℕ,
          let x := ((gluedProposal true Index).successor^[n]) s
          GluedAdmitted true Index x ∧
          (gluedProposal true Index).action x =
            some (kernel true 3, ((gluedProposal true Index).successor^[n + 1]) s) ∧
          stateGenerator x = stateGenerator s ∧
          (stateGenerator x).trace = 0 ∧
          stateGenerator x * stateGenerator x = -1 ∧
          (stateGenerator x).det = 1 ∧
          HasDerivAt (fun t : ℝ => ((gluedProposal true Index).successor
            (phaseCurve true Index x t)).direction)
            (-(Complex.I • companion x.phase x.direction)) 0 ∧
          -(Complex.I • companion x.phase x.direction) ≠ 0 := by
  refine ⟨glued_branch true Index, presentations_realize true Index, ?_⟩
  intro s hs
  refine ⟨ConstructedUniqueness.exists_unique_history s hs, ?_⟩
  intro n
  dsimp only
  have hx := RecursiveResponse.orbit_admitted (gluedProposal true Index)
    (gluedDomain true Index) (glued_branch true Index) hs n
  have hc := RecursiveComplexCoverage.realized_recursive_jet_certificate
    true Index (gluedProposal true Index) (presentations_realize true Index) hs n
  refine ⟨hx, hc.1, hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2, ?_,
    phase_successor_direction_derivative true Index hx,
    phase_successor_direction_nonzero true Index hx⟩
  exact sharedReturn_det_one _ _ hx.2.1 hx.2.2

/-- At EVERY recursive event, the actual indexed content is transported by
the same ten-dimensional unitary whose coordinate return preserves the full
homogeneous cubic kernel. The statement does not restrict homogeneous probes
to one chart and does not supply a new section action. -/
-- Review role: MAIN | CompactReproductiveClosure.compact_recursive_section_return
theorem compact_recursive_section_return {Index : Type*} {s : State true Index}
    (hs : GluedAdmitted true Index s) (n : ℕ) :
    let x := ((gluedProposal true Index).successor^[n]) s
    ∃ hframe : ValidFrame x,
      (∀ i : Index,
        CompactReproductiveHilbert.carrierFeature
            ((((gluedProposal true Index).successor^[n + 1]) s).content i) =
          CompactReproductiveHilbert.hilbertReturn (sharedReturn x.phase x.direction)
            (sharedReturn_unitary x.phase x.direction hframe.1 hframe.2)
            (CompactReproductiveHilbert.carrierFeature (x.content i))) ∧
      ∀ Z W : CompactHomogeneousReturn.Homogeneous,
        CompactHomogeneousReturn.homogeneousKernel
            (CompactHomogeneousReturn.lift (sharedReturn x.phase x.direction) Z)
            (CompactHomogeneousReturn.lift (sharedReturn x.phase x.direction) W) =
          CompactHomogeneousReturn.homogeneousKernel Z W := by
  dsimp only
  have hx := RecursiveResponse.orbit_admitted (gluedProposal true Index)
    (gluedDomain true Index) (glued_branch true Index) hs n
  refine ⟨hx.2, ?_, ?_⟩
  · intro i
    rw [Function.iterate_succ_apply', glued_actual_successor]
    exact CompactReproductiveHilbert.successor_content_unitary _ hx.2 i
  · exact CompactHomogeneousReturn.homogeneousKernel_return _ _ hx.2.1 hx.2.2

end Drk.FPL.CompactReproductiveClosure
