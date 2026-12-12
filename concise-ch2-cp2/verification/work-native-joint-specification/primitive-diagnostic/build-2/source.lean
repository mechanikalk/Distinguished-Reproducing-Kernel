import NativeJointSourceModel

/-! Scope diagnostic for the existing complex-valued admission predicate.
Both signs of the retained phase are admitted with the canonical kernel,
unit direction (1,0), and zero indexed content, even for empty Index.
The actual glued successor retains phase, so their histories never intersect.
This does not classify primitive realizations or a future gauge quotient. -/
noncomputable section
namespace Concise.NativeJointPhaseAdmissionDiagnostic
open NativeJointSourceModel NativeSectionRows
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.KernelJetCarrier

def rawState (compact : Bool) (Index : Type*) (δ : ℂ) : RawState Index :=
  (fun z w => kernel compact 3 (pointOf z) (pointOf w), δ, (1, 0), fun _ _ => 0)

theorem raw_generated (compact : Bool) (Index : Type*) (δ : ℂ) :
    NativeJointSourceModel.Generated compact (rawState compact Index δ) := by
  intro i
  exact ⟨[], fun _ => rfl⟩

theorem raw_admitted (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : star δ * δ = 1) :
    NativeJointSourceModel.Admitted compact (rawState compact Index δ) := by
  exact ⟨rfl, hδ, by simp [rawState]⟩

theorem raw_plus_admitted (compact : Bool) (Index : Type*) :
    NativeJointSourceModel.Admitted compact (rawState compact Index 1) :=
  raw_admitted compact Index 1 (by simp)

theorem raw_minus_admitted (compact : Bool) (Index : Type*) :
    NativeJointSourceModel.Admitted compact (rawState compact Index (-1)) :=
  raw_admitted compact Index (-1) (by simp)

theorem raw_signs_distinct (compact : Bool) (Index : Type*) :
    rawState compact Index 1 ≠ rawState compact Index (-1) := by
  intro h
  have hp : (1 : ℂ) = -1 := congrArg (fun s : RawState Index => s.2.1) h
  norm_num at hp

theorem two_generated_admitted_raw_states (compact : Bool) (Index : Type*) :
    ∃ s t : RawState Index,
      NativeJointSourceModel.Generated compact s ∧
      NativeJointSourceModel.Admitted compact s ∧
      NativeJointSourceModel.Generated compact t ∧
      NativeJointSourceModel.Admitted compact t ∧ s ≠ t :=
  ⟨rawState compact Index 1, rawState compact Index (-1),
   raw_generated compact Index 1, raw_plus_admitted compact Index,
   raw_generated compact Index (-1), raw_minus_admitted compact Index,
   raw_signs_distinct compact Index⟩

def sourceState (compact : Bool) (Index : Type*) (δ : ℂ) : State compact Index :=
  toSource (rawState compact Index δ) (raw_generated compact Index δ)

theorem source_phase (compact : Bool) (Index : Type*) (δ : ℂ) :
    (sourceState compact Index δ).phase = δ := rfl

theorem source_admitted (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : star δ * δ = 1) : GluedAdmitted compact Index (sourceState compact Index δ) :=
  (admitted_iff (rawState compact Index δ) (raw_generated compact Index δ)).mp
    (raw_admitted compact Index δ hδ)

theorem source_signs_distinct (compact : Bool) (Index : Type*) :
    sourceState compact Index 1 ≠ sourceState compact Index (-1) := by
  intro h
  have hp : (1 : ℂ) = -1 := congrArg State.phase h
  norm_num at hp

theorem two_admitted_source_states (compact : Bool) (Index : Type*) :
    ∃ s t : State compact Index,
      GluedAdmitted compact Index s ∧ GluedAdmitted compact Index t ∧ s ≠ t :=
  ⟨sourceState compact Index 1, sourceState compact Index (-1),
   source_admitted compact Index 1 (by simp),
   source_admitted compact Index (-1) (by simp), source_signs_distinct compact Index⟩

theorem successor_phase (compact : Bool) (Index : Type*) (s : State compact Index) :
    ((gluedProposal compact Index).successor s).phase = s.phase := rfl

theorem orbit_phase (compact : Bool) (Index : Type*) (s : State compact Index) (n : Nat) :
    (((gluedProposal compact Index).successor^[n]) s).phase = s.phase := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', successor_phase, ih]

theorem sign_histories_disjoint (compact : Bool) (Index : Type*) (n m : Nat) :
    ((gluedProposal compact Index).successor^[n]) (sourceState compact Index 1) ≠
      ((gluedProposal compact Index).successor^[m]) (sourceState compact Index (-1)) := by
  intro h
  have hp := congrArg State.phase h
  rw [orbit_phase, orbit_phase, source_phase, source_phase] at hp
  norm_num at hp

theorem orbit_admitted (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : star δ * δ = 1) (n : Nat) :
    GluedAdmitted compact Index
      (((gluedProposal compact Index).successor^[n]) (sourceState compact Index δ)) := by
  induction n with
  | zero => exact source_admitted compact Index δ hδ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact glued_step_admitted compact Index ih

end Concise.NativeJointPhaseAdmissionDiagnostic
