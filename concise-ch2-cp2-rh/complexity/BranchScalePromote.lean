import BranchScalePair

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

/-- A larger fixed displacement of the two levels
    still bounds both coordinates at every tested depth. -/
theorem branch_scale_promote (w : rw_marked Q e o f M D P) :
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
    let bounded := fun t (B : X → X → X → Prop) r => rc_count Q e o r ∧
      ∀ i n j y, tower t i n → IntrinsicSum Q i r j → tower t j y →
        ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h → within y k ∧ within y h
    ∀ t B r s, IntrinsicSum Q e e t → bounded t B r → rc_count Q e o s →
      ¬ ro_less Q e o s r → bounded t B s := by
  intro within tower bounded
  intro t B r s two bound hs rs
  refine ⟨hs,?_⟩
  intro i n l z start il finish k h hk hh ok
  obtain ⟨middle,depth,outer⟩ := start
  have hi := rpow_count depth
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i r
  have th := branch_scale_tower w t two
  obtain ⟨y,stop⟩ := th.1 j (branch_add w hi bound.1 ij)
  have zy : ¬ ro_less Q e o z y := fun lt =>
    rs ((branch_prefix_order w i r s j l hi bound.1 hs ij il).mpr
      ((th.2 l z j y finish stop).mpr lt))
  have pair := bound.2 i n j y ⟨middle,depth,outer⟩ ij stop k h hk hh ok
  obtain ⟨_,_,last⟩ := stop
  have hy := (branch_power_cancel w two last).1
  exact ⟨branch_scale_widen w k y z pair.1 hy zy,branch_scale_widen w h y z pair.2 hy zy⟩

#print axioms branch_scale_promote
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
