import Drk.Papers.NoFreeParameters.TrivialCharacterProjection
import Drk.Papers.NoFreeParameters.ProducedPhaseFactorization

/-!
Calculate conjugation on the SAME entire constructed reproductive rule, for
both kernel signs. The internal kernel, carried phase, anchor, and every
section are transported together; the regenerated return and all histories
commute with that transport. The decoded event phase is conjugated as well.

This is a real/semilinear presentation identification of the actual complex
construction. It is not a complex-linear transport and not an H/O closure.
It shows why exactness after prescribed representation identifications must
not be replaced silently by bare scalar invariance under coordinate changes.
Neither a different kernel nor a repaired return is introduced.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualReproductiveConjugation

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open CarriedAnchorFrame CommutatorSelection KernelSectionTransport
open TrivialCharacterProjection (conjugatePoint galoisInvolution)

private theorem conjugate_mem (compact : Bool) {f : GlobalReturnSuccessor.Section}
    (hf : f ∈ sectionSpan compact) : galoisInvolution f ∈ sectionSpan compact := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, rfl⟩ := hf
    rw [TrivialCharacterProjection.galois_kernelSection]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero =>
    have hz : galoisInvolution (0 : GlobalReturnSuccessor.Section) = 0 := by
      funext z
      simp [galoisInvolution]
    rw [hz]
    exact (sectionSpan compact).zero_mem
  | add f g _ _ hf hg =>
    rw [TrivialCharacterProjection.galois_add]
    exact (sectionSpan compact).add_mem hf hg
  | smul c f _ hf =>
    rw [TrivialCharacterProjection.galois_smul]
    exact (sectionSpan compact).smul_mem _ hf

/-- Transport every carried section, conjugating coefficients as well as labels. -/
-- Review role: SUPPORT | ActualReproductiveConjugation.sectionConjugation
def sectionConjugation (compact : Bool) (f : sectionSpan compact) : sectionSpan compact :=
  ⟨galoisInvolution f, conjugate_mem compact f.property⟩

/-- The common-output identification conjugates the scalar fiber too. -/
-- Review role: SUPPORT | ActualReproductiveConjugation.kernelConjugation
def kernelConjugation (K : Kernel) : Kernel :=
  fun z w => star (K (conjugatePoint z) (conjugatePoint w))

/-- One transformation of all four fields of the existing whole state. -/
-- Review role: SUPPORT | ActualReproductiveConjugation.stateConjugation
def stateConjugation {compact : Bool} {Index : Type*}
    (s : State compact Index) : State compact Index where
  kernelIn := kernelConjugation s.kernelIn
  phase := star s.phase
  direction := conjugatePoint s.direction
  content i := sectionConjugation compact (s.content i)

/-- The same canonical kernel returns exactly after the fiber identification. -/
-- Review role: MAIN | ActualReproductiveConjugation.canonical_kernel_fixed
theorem canonical_kernel_fixed (compact : Bool) :
    kernelConjugation (kernel compact 3) = kernel compact 3 := by
  funext z w
  simp [kernelConjugation, TrivialCharacterProjection.kernel_conjugate]

/-- The derived companion, rather than an independently supplied one, transports. -/
-- Review role: BRIDGE | ActualReproductiveConjugation.companion_conjugate
theorem companion_conjugate (δ : ℂ) (u : Vec) :
    companion (star δ) (conjugatePoint u) = conjugatePoint (companion δ u) := by
  funext i
  fin_cases i <;> simp [companion, conjugatePoint]

/-- Recomputing the return from transported data conjugates its entries. -/
-- Review role: MAIN | ActualReproductiveConjugation.sharedReturn_conjugate
theorem sharedReturn_conjugate (δ : ℂ) (u : Vec) :
    sharedReturn (star δ) (conjugatePoint u) = (sharedReturn δ u).map star := by
  rw [sharedReturn, tangentGenerator_eq_pairBlock, sharedReturn,
    tangentGenerator_eq_pairBlock, companion_conjugate]
  ext i j
  simp [pairBlock, conjugatePoint]

private theorem conjugate_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Vec) :
    conjugatePoint (M.mulVec v) = (M.map star).mulVec (conjugatePoint v) := by
  funext i
  simp [conjugatePoint, mulVec, dotProduct]

private theorem conjugate_adjoint (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (M.map star).conjTranspose = M.conjTranspose.map star := by
  ext i j
  simp

private theorem matrix_conjugate_twice (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (M.map star).map star = M := by
  ext i j
  simp

private theorem state_ext {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hk : s.kernelIn = t.kernelIn) (hp : s.phase = t.phase)
    (hd : s.direction = t.direction) (hc : s.content = t.content) : s = t := by
  cases s
  cases t
  cases hk
  cases hp
  cases hd
  cases hc
  rfl

/-- Both signed admitted domains are preserved; no new admission predicate. -/
-- Review role: MAIN | ActualReproductiveConjugation.admitted_conjugate
theorem admitted_conjugate {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    GluedAdmitted compact Index (stateConjugation s) := by
  refine ⟨?_, ?_, ?_⟩
  · change kernelConjugation s.kernelIn = _
    rw [hs.1, canonical_kernel_fixed]
  · simpa [stateConjugation] using hs.2.1
  · simpa [stateConjugation, conjugatePoint] using hs.2.2

/-- This is a reversible representation change on the full state. -/
-- Review role: BRIDGE | ActualReproductiveConjugation.state_conjugation_involutive
theorem state_conjugation_involutive {compact : Bool} {Index : Type*}
    (s : State compact Index) : stateConjugation (stateConjugation s) = s := by
  apply state_ext
  · funext z w
    simp [stateConjugation, kernelConjugation]
  · simp [stateConjugation]
  · simp [stateConjugation]
  · funext i
    apply Subtype.ext
    exact TrivialCharacterProjection.galois_involutive _

/-- The actually computed first output component has the same covariance. -/
-- Review role: MAIN | ActualReproductiveConjugation.returned_kernel_conjugate
theorem returned_kernel_conjugate {compact : Bool} {Index : Type*}
    (s : State compact Index) :
    gluedKernel compact Index (stateConjugation s) =
      kernelConjugation (gluedKernel compact Index s) := by
  funext z w
  change star (s.kernelIn
      (conjugatePoint ((sharedReturn (star s.phase) (conjugatePoint s.direction)).mulVec z))
      (conjugatePoint ((sharedReturn (star s.phase) (conjugatePoint s.direction)).mulVec w))) =
    star (s.kernelIn ((sharedReturn s.phase s.direction).mulVec (conjugatePoint z))
      ((sharedReturn s.phase s.direction).mulVec (conjugatePoint w)))
  rw [sharedReturn_conjugate, conjugate_mulVec, conjugate_mulVec, matrix_conjugate_twice]

/-- Covariance of the whole actual successor, including every indexed section. -/
-- Review role: MAIN | ActualReproductiveConjugation.successor_conjugate
theorem successor_conjugate {compact : Bool} {Index : Type*}
    (s : State compact Index) :
    (gluedProposal compact Index).successor (stateConjugation s) =
      stateConjugation ((gluedProposal compact Index).successor s) := by
  change gluedStep compact Index (stateConjugation s) = stateConjugation (gluedStep compact Index s)
  apply state_ext
  · exact returned_kernel_conjugate s
  · rfl
  · change (sharedReturn (star s.phase) (conjugatePoint s.direction)).mulVec
      (conjugatePoint s.direction) = conjugatePoint ((sharedReturn s.phase s.direction).mulVec s.direction)
    rw [sharedReturn_conjugate, conjugate_mulVec]
  · funext i
    apply Subtype.ext
    funext z
    change star ((s.content i : GlobalReturnSuccessor.Section)
        (conjugatePoint ((sharedReturn (star s.phase) (conjugatePoint s.direction)).conjTranspose.mulVec z))) =
      star ((s.content i : GlobalReturnSuccessor.Section)
        ((sharedReturn s.phase s.direction).conjTranspose.mulVec (conjugatePoint z)))
    rw [sharedReturn_conjugate, conjugate_adjoint, conjugate_mulVec, matrix_conjugate_twice]

/-- The same identification works throughout the actual recursive history. -/
-- Review role: MAIN | ActualReproductiveConjugation.history_conjugate
theorem history_conjugate {compact : Bool} {Index : Type*}
    (s : State compact Index) (n : ℕ) :
    ((gluedProposal compact Index).successor^[n]) (stateConjugation s) =
      stateConjugation (((gluedProposal compact Index).successor^[n]) s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, successor_conjugate]

/-- Phase reconstructed from consecutive sections transforms with the fiber;
this uses the calculated decoder, not a new scalar-coordinate assignment. -/
-- Review role: MAIN | ActualReproductiveConjugation.decoded_phase_conjugate
theorem decoded_phase_conjugate {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    ProducedPhaseFactorization.decode (ProducedPhaseFactorization.eventData (stateConjugation s)) =
      star (ProducedPhaseFactorization.decode (ProducedPhaseFactorization.eventData s)) := by
  rw [ProducedPhaseFactorization.reconstructed_phase_eq (admitted_conjugate hs),
    ProducedPhaseFactorization.reconstructed_phase_eq hs]
  rfl

/-- Every allowed finite expansion calculates the same transported whole
output. No derivative is passed through a topological limit. -/
-- Review role: MAIN | ActualReproductiveConjugation.presentation_values_conjugate
theorem presentation_values_conjugate {compact : Bool} {Index : Type*}
    (s : State compact Index) (p : GeneratedSectionPresentations.Presentation s)
    (q : GeneratedSectionPresentations.Presentation (stateConjugation s)) :
    GeneratedSectionPresentations.value (stateConjugation s) q =
      (kernelConjugation (GeneratedSectionPresentations.value s p).1,
        stateConjugation (GeneratedSectionPresentations.value s p).2) := by
  simp only [GeneratedSectionPresentations.value_eq_actual_output,
    returned_kernel_conjugate, successor_conjugate]

/-- Covariance is also true for the actual pair-valued action, not just its
successor projection. -/
-- Review role: MAIN | ActualReproductiveConjugation.action_conjugate
theorem action_conjugate {compact : Bool} {Index : Type*}
    (s : State compact Index) :
    (gluedProposal compact Index).action (stateConjugation s) =
      ((gluedProposal compact Index).action s).map
        (fun y => (kernelConjugation y.1, stateConjugation y.2)) := by
  change some (gluedKernel compact Index (stateConjugation s),
      (gluedProposal compact Index).successor (stateConjugation s)) = _
  rw [returned_kernel_conjugate, successor_conjugate]
  rfl

/-- Any proposal realizing the SAME calculated presentation family inherits
the computed semilinear covariance. No cross-family identification is inferred. -/
-- Review role: BRIDGE | ActualReproductiveConjugation.realized_successor_conjugate
theorem realized_successor_conjugate {compact : Bool} {Index : Type*}
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes
      (GeneratedSectionPresentations.presentations compact Index) Filter.atTop P)
    (s : State compact Index) :
    P.successor (stateConjugation s) = stateConjugation (P.successor s) := by
  have he (t : State compact Index) :
      P.successor t = (gluedProposal compact Index).successor t := by
    have hactual : (gluedProposal compact Index).action t =
        some (gluedKernel compact Index t, (gluedProposal compact Index).successor t) := rfl
    have hout := (hreal _ _).mpr
      (((GeneratedSectionPresentations.presentations_realize compact Index) _ _).mp hactual)
    exact P.successor_of_output hout
  rw [he, he, successor_conjugate]

end Drk.FPL.ActualReproductiveConjugation
