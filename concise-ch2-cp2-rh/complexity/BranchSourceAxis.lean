import BranchSourceChain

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

/-- Pick one column per live target. Its entry at
    any stage reads membership of the input in the corresponding
    level. Neither the input nor the stage is used to pick it. -/
theorem branch_source_axis (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    ∀ S, SameViews Q S → ∃ j, Contact.A Q e j ∧ S e j ∧
      ∀ t h b, rpow_at Q e o t h b →
        ∀ U, atStage t h U e j ↔ level b S U := by
  intro move stage level atStage
  intro S s
  obtain ⟨j,axis,hit⟩ := branch_repeat_axis w ee S s
  refine ⟨j,axis,hit,?_⟩
  intro t h b power U
  refine ⟨?_,fun u => ⟨b,S,power,u,hit⟩⟩
  rintro ⟨a,A,count,lev,p⟩
  have sa := ((branch_identify w ee s).2 e j hit A lev.1).mp p
  obtain ⟨_,x,ex,read⟩ := (branch_level_move w a b
    (rpow_congr w count power am_refl am_refl) A U).mp lev
  exact ⟨s,x,fun k => (sa e k).trans (ex k),read⟩

#print axioms branch_source_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
