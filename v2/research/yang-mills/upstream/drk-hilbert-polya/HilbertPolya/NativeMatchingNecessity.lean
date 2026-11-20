import HilbertPolya.ReturnMatchingReadout
import Drk.Papers.NoFreeParameters.SuccessiveReturnEvaluation

/-!
Native matching identities in the copied reproductive specification. A retained
nonconstant half-anchor kernel section is admitted, its generated successor
satisfies the full specification, and four actual successors restore the complete
state. The corresponding section-content defect therefore vanishes.

No auxiliary transformed trace, arithmetic zero condition, or spectral parameter
is introduced into the datum.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace HilbertPolya.NativeMatchingNecessity

open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
  Drk.FPL.ReproductiveSpecificationSymmetry Drk.FPL.KernelJetCarrier

/-- A retained section of the actual kernel, not an external spectral vector. -/
def markerSection (compact : Bool) : sectionSpan compact :=
  ⟨kernelSection compact 3 ![(1/2 : ℂ), 0],
    Submodule.subset_span ⟨![(1/2 : ℂ), 0], rfl⟩⟩

theorem markerSection_nonzero (compact : Bool) : markerSection compact ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : sectionSpan compact => (f : Section) 0) h
  cases compact <;> norm_num [markerSection, kernelSection, kernel, overlap] at h0

/-- The retained half-anchor marker is not the constant vacuum section. -/
theorem markerSection_nonconstant (compact : Bool) (c : ℂ) :
    (markerSection compact : Section) ≠ fun _ => c := by
  intro h
  have h0 := congrFun h 0
  have hc : c = 1 := by
    simpa [markerSection, kernelSection, kernel, overlap] using h0.symm
  subst c
  have hw := congrFun h ![(1/2 : ℂ), 0]
  cases compact <;>
    norm_num [markerSection, kernelSection, kernel, overlap, Fin.sum_univ_two, map_ofNat] at hw

private theorem glued_step_eq_sector {compact : Bool} {Index : Type*}
    {δ : ℂ} {ν : Vec} {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    (gluedProposal compact Index).successor s =
      step compact Index δ ν s := by
  have hq : sharedReturn s.phase s.direction = sharedReturn δ ν := hs.2.2
  change step compact Index s.phase s.direction s = step compact Index δ ν s
  apply state_ext
  · funext z w
    change s.kernelIn ((sharedReturn s.phase s.direction).mulVec z)
      ((sharedReturn s.phase s.direction).mulVec w) =
      s.kernelIn ((sharedReturn δ ν).mulVec z) ((sharedReturn δ ν).mulVec w)
    rw [hq]
  · rfl
  · change (sharedReturn s.phase s.direction).mulVec s.direction =
      (sharedReturn δ ν).mulVec s.direction
    rw [hq]
  · change (fun i => sectionTransport compact (sharedReturn s.phase s.direction) (s.content i)) =
      (fun i => sectionTransport compact (sharedReturn δ ν) (s.content i))
    rw [hq]

/-- The state-dependent proposal has the same complete four-event closure. -/
theorem glued_four_successors {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    (gluedProposal compact Index).successor
      ((gluedProposal compact Index).successor
        ((gluedProposal compact Index).successor
          ((gluedProposal compact Index).successor s))) = s := by
  have h0 := own_sector compact Index hs
  have h1 := step_admitted compact Index s.phase s.direction hs.2.1 hs.2.2 h0
  have h2 := step_admitted compact Index s.phase s.direction hs.2.1 hs.2.2 h1
  have h3 := step_admitted compact Index s.phase s.direction hs.2.1 hs.2.2 h2
  rw [glued_step_eq_sector h0, glued_step_eq_sector h1,
    glued_step_eq_sector h2, glued_step_eq_sector h3]
  exact Drk.FPL.SuccessiveReturnEvaluation.actual_four_successors
    compact Index s.phase s.direction h0

/-- Nonzero actual content satisfies the full copied specification and closes
after four events. There is no arithmetic readout premise in this witness. -/
theorem exists_nonzero_specified_four_cycle (compact : Bool) :
    ∃ s : State compact Unit,
      GluedAdmitted compact Unit s ∧ s.content () ≠ 0 ∧
      (∀ c : ℂ, (s.content () : Section) ≠ (fun _ => c)) ∧ Specification s
        (gluedKernel compact Unit s, (gluedProposal compact Unit).successor s) ∧
      (gluedProposal compact Unit).successor
        ((gluedProposal compact Unit).successor
          ((gluedProposal compact Unit).successor
            ((gluedProposal compact Unit).successor s))) = s := by
  let s : State compact Unit :=
    ⟨kernel compact 3, 1, ![1,0], fun _ => markerSection compact⟩
  have hs : GluedAdmitted compact Unit s := by
    refine ⟨rfl, ?_, ?_⟩
    · norm_num [s]
    · norm_num [s, Fin.sum_univ_two]
  exact ⟨s, hs, markerSection_nonzero compact, markerSection_nonconstant compact,
    actual_output_satisfies hs,
    glued_four_successors s hs⟩

/-- The evaluated content mismatch after four actual reproductive events. -/
def contentMatchingDefect {compact : Bool} {Index : Type*}
    (s : State compact Index) (i : Index) (z : Vec) : ℂ :=
  (((gluedProposal compact Index).successor
      ((gluedProposal compact Index).successor
        ((gluedProposal compact Index).successor
          ((gluedProposal compact Index).successor s)))).content i : Section) z -
    (s.content i : Section) z

/-- Native reproductive matching requires this exact evaluated defect to vanish. -/
theorem content_matching_defect_zero {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (i : Index) (z : Vec) : contentMatchingDefect s i z = 0 := by
  unfold contentMatchingDefect
  rw [glued_four_successors s hs, sub_self]

/-- At each event the computed kernel returns to the same carried input kernel. -/
theorem kernel_matching_defect_zero {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (z w : Vec) : gluedKernel compact Index s z w - s.kernelIn z w = 0 := by
  have hk := exact_kernel_return compact Index s.phase s.direction hs.2.1 hs.2.2
    (own_sector compact Index hs)
  change Drk.FPL.GlobalReturnSuccessor.returnedKernel compact Index s.phase s.direction s z w -
    s.kernelIn z w = 0
  rw [hk, hs.1, sub_self]

/-- Any four outputs satisfying the existing full specification close. The
successor is identified by uniqueness, rather than assumed in the premises. -/
theorem specified_four_events_close {compact : Bool} {Index : Type*}
    {s₀ s₁ s₂ s₃ s₄ : State compact Index} {k₁ k₂ k₃ k₄ : Kernel}
    (h₀ : Specification s₀ (k₁, s₁))
    (h₁ : Specification s₁ (k₂, s₂))
    (h₂ : Specification s₂ (k₃, s₃))
    (h₃ : Specification s₃ (k₄, s₄)) : s₄ = s₀ := by
  have e₁ := congrArg Prod.snd (output_unique h₀ (actual_output_satisfies h₀.1))
  have e₂ := congrArg Prod.snd (output_unique h₁ (actual_output_satisfies h₁.1))
  have e₃ := congrArg Prod.snd (output_unique h₂ (actual_output_satisfies h₂.1))
  have e₄ := congrArg Prod.snd (output_unique h₃ (actual_output_satisfies h₃.1))
  change s₁ = (gluedProposal compact Index).successor s₀ at e₁
  change s₂ = (gluedProposal compact Index).successor s₁ at e₂
  change s₃ = (gluedProposal compact Index).successor s₂ at e₃
  change s₄ = (gluedProposal compact Index).successor s₃ at e₄
  rw [e₄, e₃, e₂, e₁]
  exact glued_four_successors s₀ h₀.1

/-- The zero is a necessary consequence of four specified events on the same
carried content. No transformed trace or chosen spectral readout occurs. -/
theorem specified_content_defect_zero {compact : Bool} {Index : Type*}
    {s₀ s₁ s₂ s₃ s₄ : State compact Index} {k₁ k₂ k₃ k₄ : Kernel}
    (h₀ : Specification s₀ (k₁, s₁))
    (h₁ : Specification s₁ (k₂, s₂))
    (h₂ : Specification s₂ (k₃, s₃))
    (h₃ : Specification s₃ (k₄, s₄)) (i : Index) (z : Vec) :
    (s₄.content i : Section) z - (s₀.content i : Section) z = 0 := by
  rw [specified_four_events_close h₀ h₁ h₂ h₃, sub_self]

end HilbertPolya.NativeMatchingNecessity
