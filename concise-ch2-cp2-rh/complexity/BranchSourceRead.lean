import BranchSourceRecord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The ancestor description agrees with every return
    normalized at the unit, even for a blank source. -/
theorem branch_source_read (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ J, normalized d Q J → ∀ U, named U → equal (J U) (atStage t n U) := by
  intro equal move stage level blank named normalized atStage
  intro t n d _ size J norm U u
  have read := (branch_repeat_read w ee d Q J norm).2.2.2
  intro i j
  constructor
  · intro hit
    obtain ⟨S,s,eq⟩ := norm.2.2 U (u.resolve_right (fun no => norm.2.1 U no i j hit))
    exact ⟨d,S,size,s,(views_through s.1 (fun _ => Iff.rfl)).mp ((eq i j).mp hit)⟩
  rintro ⟨b,S,count,member,hit⟩
  have s := (branch_level_move w b d (rpow_congr w count size am_refl am_refl) S U).mp member
  exact (read S U s i j).mpr ((views_through s.1 (fun _ => Iff.rfl)).mpr hit)

#print axioms branch_source_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
