import Drk.Papers.NoFreeParameters.ActualSuccessorJets

/-!
The analytic admission already supplies a unique section of the SAME RKHS for
each indexed content component. Choose that section once, and connect its
actual successor and every recursive iterate to the already constructed
section operator. No separate representative or representation equality is
an input to these connections.

Conversely, any continuous complex-linear operator representing all of this
construction's admitted successor content is that same operator. Admitted
kernel-section states supply the determining tests; neither an independent
Gram identity nor isometry is assumed of the candidate operator.

These are connections within the existing shared-return construction and
analytic realization. They do not alter C3, supply canonical-kernel positivity,
or assert that every solution of the full datum has this return form.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.GeneratedContentConnections

open GlobalReturnSuccessor GlobalReturnRealization KernelJetCarrier
open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (coord : X → Vec) (f : X ≃ X)
    (hcoord : ∀ x, coord (f x) = (sharedReturn δ ν).mulVec (coord x))
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact 3 (coord z) (coord w))

/-- The unique section representing an admitted content component, obtained
from the existing admission proof in the same analytic realization. -/
-- Review role: BRIDGE | GeneratedContentConnections.contentSection
def contentSection {Index : Type*} {s : State compact Index}
    (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Index).admitted s)
    (i : Index) : H :=
  Classical.choose (hs.2 i)

private theorem contentSection_apply {Index : Type*} {s : State compact Index}
    (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Index).admitted s)
    (i : Index) (x : X) :
    (contentSection compact δ ν hδ hν coord f hcoord hK hs i) x =
      (s.content i : Section) (coord x) :=
  Classical.choose_spec (hs.2 i) x

/-- Equality with the admitted content section is exactly its evaluated
representation property. RKHS extensionality removes any choice ambiguity. -/
-- Review role: BRIDGE | GeneratedContentConnections.contentSection_eq_iff
theorem contentSection_eq_iff {Index : Type*} {s : State compact Index}
    (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Index).admitted s)
    (i : Index) (a : H) :
    a = contentSection compact δ ν hδ hν coord f hcoord hK hs i ↔
      ∀ x, a x = (s.content i : Section) (coord x) := by
  constructor
  · rintro rfl
    exact contentSection_apply compact δ ν hδ hν coord f hcoord hK hs i
  · intro ha
    apply RKHS.ext
    intro x
    rw [contentSection_apply, ha]

/-- The actual successor's content section is the SAME completed operator
applied to the prior section. Successor admission is derived from the existing
branch, and no independent representative or output formula is supplied. -/
-- Review role: BRIDGE | GeneratedContentConnections.successor_contentSection
theorem successor_contentSection {Index : Type*} {s : State compact Index}
    (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Index).admitted s)
    (i : Index) :
    contentSection compact δ ν hδ hν coord f hcoord hK
        (DRK.RecursiveResponse.produced_transition (proposal compact Index δ ν)
          (analyticDomain compact δ ν hδ hν coord f hcoord hK Index)
          (analyticBranch compact δ ν hδ hν coord f hcoord hK Index) hs).2.2 i =
      sectionOperator compact δ ν hδ hν coord f hcoord hK
        (contentSection compact δ ν hδ hν coord f hcoord hK hs i) := by
  apply RKHS.ext
  intro x
  rw [contentSection_apply]
  exact (actual_successor_content compact δ ν hδ hν coord f hcoord hK Index s i _
    (contentSection_apply compact δ ν hδ hν coord f hcoord hK hs i) x).symm

/-- Every actual reproductive iterate propagates the derived content section
by powers of the ONE completed operator. Whole states need not be fixed. -/
-- Review role: BRIDGE | GeneratedContentConnections.iterate_contentSection
theorem iterate_contentSection {Index : Type*} {s : State compact Index}
    (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Index).admitted s)
    (i : Index) (n : ℕ) :
    contentSection compact δ ν hδ hν coord f hcoord hK
        (DRK.RecursiveResponse.orbit_admitted (proposal compact Index δ ν)
          (analyticDomain compact δ ν hδ hν coord f hcoord hK Index)
          (analyticBranch compact δ ν hδ hν coord f hcoord hK Index) hs n) i =
      ((sectionOperator compact δ ν hδ hν coord f hcoord hK : H → H)^[n])
        (contentSection compact δ ν hδ hν coord f hcoord hK hs i) := by
  have hrep (m : ℕ) : ∀ x,
      (((sectionOperator compact δ ν hδ hν coord f hcoord hK : H → H)^[m])
        (contentSection compact δ ν hδ hν coord f hcoord hK hs i)) x =
      ((((proposal compact Index δ ν).successor^[m]) s).content i : Section) (coord x) := by
    induction m with
    | zero => exact contentSection_apply compact δ ν hδ hν coord f hcoord hK hs i
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact actual_successor_content compact δ ν hδ hν coord f hcoord hK Index _ i _ ih x
  apply RKHS.ext
  intro x
  rw [contentSection_apply]
  exact (hrep n x).symm

private theorem kernelSectionState_analytic_admitted (w : X) :
    (analyticDomain compact δ ν hδ hν coord f hcoord hK Unit).admitted
      (ActualSuccessorJets.kernelSectionState compact δ ν (coord w)) := by
  refine ⟨ActualSuccessorJets.kernelSectionState_admitted compact δ ν hδ hν (coord w), ?_⟩
  intro _
  refine ⟨RKHS.kerFun H w 1, ?_⟩
  intro x
  rw [RKHS.kerFun_apply, hK]
  rfl

/-- The actual successor content determines its entire continuous section
operator. Analytically admitted kernel-section states provide the tests, so
the candidate operator needs no separate Gram, isometry or image premise. -/
-- Review role: BRIDGE | GeneratedContentConnections.operator_unique_of_actual_content
theorem operator_unique_of_actual_content (T : H →L[ℂ] H)
    (hactual : ∀ (s : State compact Unit)
      (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Unit).admitted s)
      (x : X),
      (T (contentSection compact δ ν hδ hν coord f hcoord hK hs ())) x =
        (((proposal compact Unit δ ν).successor s).content () : Section) (coord x)) :
    T = (sectionOperator compact δ ν hδ hν coord f hcoord hK).toLinearIsometry.toContinuousLinearMap := by
  let ψ : X → H := fun w => RKHS.kerFun H (f w) 1
  have hψ : DRK.KernelSectionExtension.GramPreserving ψ := by
    intro z w
    change ⟪RKHS.kerFun H (f z) 1, RKHS.kerFun H (f w) 1⟫_ℂ = RKHS.kernel H z w 1
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
    simpa using
      kernel_covariance compact δ ν hδ hν coord f hcoord hK z w
  have hT (w : X) : T (RKHS.kerFun H w 1) = ψ w := by
    have hs := kernelSectionState_analytic_admitted compact δ ν hδ hν coord f hcoord hK w
    have hc : RKHS.kerFun H w 1 =
        contentSection compact δ ν hδ hν coord f hcoord hK hs () := by
      apply (contentSection_eq_iff compact δ ν hδ hν coord f hcoord hK hs () _).mpr
      intro x
      rw [RKHS.kerFun_apply, hK]
      rfl
    change T (RKHS.kerFun H w 1) = RKHS.kerFun H (f w) 1
    rw [← sectionOperator_section compact δ ν hδ hν coord f hcoord hK w, hc]
    apply RKHS.ext
    intro x
    rw [hactual]
    exact (actual_successor_content compact δ ν hδ hν coord f hcoord hK Unit _ () _
      (contentSection_apply compact δ ν hδ hν coord f hcoord hK hs ()) x).symm
  have hU (w : X) :
      (sectionOperator compact δ ν hδ hν coord f hcoord hK).toLinearIsometry.toContinuousLinearMap
        (RKHS.kerFun H w 1) = ψ w :=
    sectionOperator_section compact δ ν hδ hν coord f hcoord hK w
  exact (DRK.KernelSectionExtension.operator_unique ψ hψ T hT).symm.trans
    (DRK.KernelSectionExtension.operator_unique ψ hψ _ hU)

end Drk.FPL.GeneratedContentConnections
