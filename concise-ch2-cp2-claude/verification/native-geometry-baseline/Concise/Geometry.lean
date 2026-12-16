import Drk.Papers.NoFreeParameters.ConstructedDualUniqueness
import Drk.Papers.NoFreeParameters.CompactReproductiveClosure

/-!
# The certified CH²/CP² construction

This entry point packages proved propositions as members of one solution.
`solution` constructs every certificate field; no certificate is an input.
Its uniqueness is within the existing full reproductive specification: the
companion equations, finite section evaluator, and admitted state type are
the definitions of the problem being solved. Coverage of arbitrary full-datum
realizations, global projective topology, and geometric integration are not
asserted here. The two kernel signs retain their distinct section carriers.

The package certifies the named CH²/CP² results below. Remaining geometric
obligations are recorded separately. It does not derive Lean's foundation
internally; the accompanying axiom audit records that foundation.
-/

noncomputable section
namespace Concise.Geometry

open Drk Drk.FPL Filter
open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open GeneratedSectionPresentations CarriedAnchorFrame
open ReproductiveSpecificationSymmetry ConstructedDualUniqueness
open scoped ActualStateTopology

/-- The signed kernels and their complete successor rules. -/
abbrev Family (Index : Type*) := KernelFamily × StateRule Index

/-- A whole-state and returned-kernel history, with the existing equations
at every event. No assumed exact kernel return is added to those equations. -/
def History {Index : Type*} {compact : Bool} (s : State compact Index)
    (h : (ℕ → State compact Index) × (ℕ → Kernel)) : Prop :=
  h.1 0 = s ∧ ∀ n, Specification (h.1 n) (h.2 n, h.1 (n + 1))

/-- The same maintained kernel, transition, generator and calculated response
carriers at every event, on both signs. C7 and the primitive single-channel
identity are conclusions on the actual carriers. They are not hypotheses
about all state content, nor a claim that CP² has a manifold boundary. -/
def RecursiveGeometry (Index : Type*) : Prop :=
  ∀ compact (s : State compact Index), GluedAdmitted compact Index s → ∀ n : ℕ,
    let P := gluedProposal compact Index
    let x := (P.successor^[n]) s
    P.kernel = kernel compact 3 ∧
      (gluedDomain compact Index).Transition x ((P.successor^[n + 1]) s) ∧
      (stateGenerator x).trace = 0 ∧
      stateGenerator x * stateGenerator x = (-1 : ℂ) • 1 ∧
      ActualHorizontalResponse.horizontalCarrier x = Submodule.span ℂ {x.direction} ∧
      (∃ hx : GluedAdmitted compact Index x,
        (ActualHorizontalResponse.boundaryResponse hx).C7) ∧
      ActualPrimitiveCarrierIdentification.boundaryResponse x =
        ActualPhaseResponseLine.responseLine x ∧
      Exhaustion.SingleChannel (ActualPrimitiveCarrierIdentification.boundaryResponse x) ∧
      ActualPhaseResponseLine.responseVector x ≠ 0

/-- An explicit variable-dimension candidate: the canonical degree is m+1,
the returned kernel uses the trace-corrected vector-pair generator, and the
unit-anchor and same-generator trace conditions remain visible. No arbitrary
full-datum realization is asserted to have this form. -/
def DimensionCandidate (compact : Bool) (m : ℕ) : Prop :=
  ∃ (S : Type) (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : S → GlobalReturnSelection.Kernel m)
    (extra : S → Prop) (next : S → S)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain),
      (∑ i, Complex.normSq (u i) = 1) ∧
      (CommutatorSelection.tangentGenerator u v).trace = 0 ∧
      D.ReproductiveBranch

/-- The actual compact successor preserves every indexed section through the
same ten-dimensional unitary and preserves the homogeneous cubic kernel.
The statement covers every event of the actual recursive history. -/
def CompactSectionReturn (Index : Type*) : Prop :=
  ∀ (s : State true Index), GluedAdmitted true Index s → ∀ n : ℕ,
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
          CompactHomogeneousReturn.homogeneousKernel Z W

/-- All fields are propositions already proved for the same construction.
They are outputs of `canonical_certificate`, rather than unproved premises
postulated to obtain the desired family. -/
structure Certificate (Index : Type*) (family : Family Index) : Prop where
  specified : SpecifiedFamily Index family
  duality : ∀ compact, KernelCompactDuality.dual (family.1 compact) = family.1 (!compact)
  output : ∀ compact (s : {s : State compact Index // GluedAdmitted compact Index s}),
    (family.1 compact, family.2 compact s) =
      (kernel compact 3, (gluedProposal compact Index).successor s.val)
  recursive : ∀ compact,
    (gluedDomain compact Index).ReproductiveBranch ∧
      DRK.Analytic.Realizes (presentations compact Index) atTop (gluedProposal compact Index)
  history : ∀ compact (s : State compact Index), GluedAdmitted compact Index s →
    ∃! h, History s h
  recursive_geometry : RecursiveGeometry Index
  dimension_selection : ∀ compact m, DimensionCandidate compact m ↔ m = 2
  compact_sections : CompactSectionReturn Index

/-- Every claimed proposition is filled by an existing checked proof. -/
theorem canonical_certificate (Index : Type*) :
    Certificate Index (canonicalFamily Index) where
  specified := canonicalFamily_specified Index
  duality := canonicalFamily_dual Index
  output := fun _ _ => rfl
  recursive := fun compact =>
    ⟨glued_branch compact Index, presentations_realize compact Index⟩
  history := fun _ s hs => ConstructedUniqueness.exists_unique_history s hs
  recursive_geometry := fun _ _ hs n =>
    RecursiveBoundaryCarrierConnection.actual_admitted_history hs n
  dimension_selection := ConstructedSelection.unit_trace_branch_iff_dimension_two
  compact_sections := fun _ hs n =>
    CompactReproductiveClosure.compact_recursive_section_return hs n

/-- Both data and proofs belong to the solution. -/
abbrev Solution (Index : Type*) := {family : Family Index // Certificate Index family}

/-- A concrete solution with no geometric proof obligations as arguments. -/
def solution (Index : Type*) : Solution Index :=
  ⟨canonicalFamily Index, canonical_certificate Index⟩

/-- The certificate adds derived consequences without enlarging or changing
the class selected by the original complete specification. -/
theorem certificate_iff_specified (Index : Type*) (family : Family Index) :
    Certificate Index family ↔ SpecifiedFamily Index family := by
  constructor
  · exact Certificate.specified
  · intro h
    rw [specifiedFamily_eq_canonical Index family h]
    exact canonical_certificate Index

/-- There is exactly one signed family carrying the complete certificate. -/
theorem exists_unique_certified_family (Index : Type*) :
    ∃! family : Family Index, Certificate Index family :=
  ⟨canonicalFamily Index, canonical_certificate Index,
    fun family h => specifiedFamily_eq_canonical Index family h.specified⟩

/-- Every certified solution equals the constructed witness, including both
signed kernels and every admitted whole-state output. Proof fields are
identified by Lean's proof irrelevance. -/
theorem solution_eq (Index : Type*) (s : Solution Index) : s = solution Index := by
  apply Subtype.ext
  exact specifiedFamily_eq_canonical Index s.val s.property.specified

/-- Existence and uniqueness of the proof-bearing solution. -/
theorem exists_unique_solution (Index : Type*) : ∃! _s : Solution Index, True := by
  exact ⟨solution Index, trivial, fun s _ => solution_eq Index s⟩

/-- Exact kernel return and renewed admission are consequences of each
solution member's specified output, not extra admission tests. -/
theorem exact_return {Index : Type*} (sln : Solution Index) (compact : Bool)
    (s : {s : State compact Index // GluedAdmitted compact Index s}) :
    sln.val.1 compact = kernel compact 3 ∧
      GluedAdmitted compact Index (sln.val.2 compact s) :=
  exact_return_and_admission ((sln.property.specified compact).2 s)

/-- The dual relation is one of the solution's proved members. -/
theorem dual_return {Index : Type*} (sln : Solution Index) (compact : Bool) :
    KernelCompactDuality.dual (sln.val.1 compact) = sln.val.1 (!compact) :=
  sln.property.duality compact

/-- A specified output on either side determines a unique complete rule for
its recovered opposite kernel. This is not an identification of the two
section spaces. -/
theorem opposite_rule {Index : Type*} (sln : Solution Index) (compact : Bool)
    (s : {s : State compact Index // GluedAdmitted compact Index s}) :
    ∃! F : {t : State (!compact) Index // GluedAdmitted (!compact) Index t} →
        State (!compact) Index,
      ∀ t, Specification t.val (KernelCompactDuality.dual (sln.val.1 compact), F t) :=
  dual_rule_exists_unique ((sln.property.specified compact).2 s)

/-- The compact branch has its own analytic closure; it needs no noncompact
input or projection. -/
theorem compact_independent_closure (Index : Type*) :
    (gluedDomain true Index).ReproductiveBranch ∧
      DRK.Analytic.Realizes (presentations true Index) atTop (gluedProposal true Index) :=
  (solution Index).property.recursive true

/-- The entire compact section-return result is available from the same
constructed proof-bearing solution. -/
theorem compact_section_return (Index : Type*) : CompactSectionReturn Index :=
  (solution Index).property.compact_sections

/-- The signed history carries the proved generator and response geometry. -/
theorem recursive_geometry (Index : Type*) : RecursiveGeometry Index :=
  (solution Index).property.recursive_geometry

/-- Exact dimension selection within the displayed candidate family. Both
existence at two and exclusion of every other natural dimension are proved. -/
theorem dimension_selection (compact : Bool) (m : ℕ) :
    DimensionCandidate compact m ↔ m = 2 :=
  (solution Unit).property.dimension_selection compact m

end Concise.Geometry
