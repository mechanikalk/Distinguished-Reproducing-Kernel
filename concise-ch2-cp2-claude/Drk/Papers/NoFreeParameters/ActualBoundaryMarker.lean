import Drk.Papers.NoFreeParameters.ProducedBoundaryResponse

/-!
A canonical interior marker retained by the actual whole-state construction.

Adding the half-anchor section does not discard any indexed content or change
the kernel, determinant phase, direction, or generated return. The enrichment
commutes with the actual successor, every iterate, and complete-state spatial
transport. Thus its marker is literal produced content, even when the original
index type had no entries. This is a calculation for the implemented C2
construction, not a field-neutral consequence of the DRK datum.
-/

noncomputable section
namespace Drk.FPL.ActualBoundaryMarker

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier KernelSectionTransport ActualSuccessorCovariance

variable {compact : Bool} {Index : Type*}

/-- The maintained kernel supplies a regular section at half the unit anchor. -/
-- Review role: SUPPORT | ActualBoundaryMarker.marker
def marker (compact : Bool) (u : Vec) : sectionSpan compact :=
  ⟨kernelSection compact 3 ((1 / 2 : ℂ) • u), Submodule.subset_span ⟨_, rfl⟩⟩

/-- Retain all old content and add the canonical marker under a new index. -/
-- Review role: SUPPORT | ActualBoundaryMarker.enrich
def enrich (s : State compact Index) : State compact (Option Index) where
  kernelIn := s.kernelIn
  phase := s.phase
  direction := s.direction
  content := fun i => match i with
    | none => marker compact s.direction
    | some j => s.content j

private theorem state_ext {s t : State compact Index}
    (hk : s.kernelIn = t.kernelIn) (hp : s.phase = t.phase)
    (hu : s.direction = t.direction) (hc : s.content = t.content) : s = t := by
  cases s
  cases t
  cases hk
  cases hp
  cases hu
  cases hc
  rfl

-- Review role: BRIDGE | ActualBoundaryMarker.retains_content
theorem retains_content (s : State compact Index) (i : Index) :
    (enrich s).content (some i) = s.content i := rfl

/-- No new membership condition is imposed by adding the generated marker. -/
-- Review role: BRIDGE | ActualBoundaryMarker.admitted
theorem admitted {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    GluedAdmitted compact (Option Index) (enrich s) := hs

-- Review role: BRIDGE | ActualBoundaryMarker.phase_curve
theorem phase_curve (s : State compact Index) (t : ℝ) :
    enrich (phaseCurve compact Index s t) =
      phaseCurve compact (Option Index) (enrich s) t := rfl

/-- The marker is transported by the very same matrix as every old section. -/
-- Review role: BRIDGE | ActualBoundaryMarker.transport
theorem transport (U : Matrix (Fin 2) (Fin 2) ℂ) (s : State compact Index) :
    enrich (transportState compact Index U s) =
      transportState compact (Option Index) U (enrich s) := by
  refine state_ext ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  funext i
  cases i with
  | none =>
    apply Subtype.ext
    change kernelSection compact 3 ((1 / 2 : ℂ) • U.mulVec s.direction) =
      pullback U (kernelSection compact 3 ((1 / 2 : ℂ) • s.direction))
    rw [pullback_section, Matrix.mulVec_smul]
  | some i => rfl

/-- Enrichment is compatible with the literal state update, not a new action. -/
-- Review role: MAIN | ActualBoundaryMarker.successor
theorem successor (s : State compact Index) :
    enrich ((gluedProposal compact Index).successor s) =
      (gluedProposal compact (Option Index)).successor (enrich s) := by
  refine state_ext ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  funext i
  cases i with
  | none =>
    apply Subtype.ext
    change kernelSection compact 3
      ((1 / 2 : ℂ) • (sharedReturn s.phase s.direction).mulVec s.direction) =
      pullback (sharedReturn s.phase s.direction)
        (kernelSection compact 3 ((1 / 2 : ℂ) • s.direction))
    rw [pullback_section, Matrix.mulVec_smul]
  | some i => rfl

/-- The canonical output marker is an indexed section of the actual output. -/
-- Review role: MAIN | ActualBoundaryMarker.produced_content
theorem produced_content (s : State compact Index) :
    (((gluedProposal compact (Option Index)).successor (enrich s)).content none : Section) =
      kernelSection compact 3 ((1 / 2 : ℂ) • ProducedBoundaryResponse.producedAnchor s) := by
  rw [← successor]
  rfl

/-- The same marker is retained through the whole reproductive history. -/
-- Review role: BRIDGE | ActualBoundaryMarker.iterate
theorem iterate (s : State compact Index) (m : ℕ) :
    enrich (((gluedProposal compact Index).successor^[m]) s) =
      ((gluedProposal compact (Option Index)).successor^[m]) (enrich s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, successor]

end Drk.FPL.ActualBoundaryMarker
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
