import BranchRelayExact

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

/-- A count of questions each with a fixed slot allowance gives a
    recovered product count. The last block adds exactly the slot allowance. -/
theorem branch_foot_product (w : rw_marked Q e o f M D P) :
    ∀ i b, rc_count Q e o i → rc_count Q e o b →
      ∃ k, rc_count Q e o k ∧ am_mul Q e o i b k := by
  intro i b hi hb
  refine rc_induct hi (fun j => ∃ k, rc_count Q e o k ∧ am_mul Q e o j b k) ?_ ?_
  · intro j z
    exact ⟨o,rc_null am_refl,am_move w (am_zero_left (x:=b)) (am_rev z) am_refl am_refl⟩
  rintro j l _ ⟨k,hk,prod⟩ step
  obtain ⟨m,p,_⟩ := am_total w (an_sum_axis w (ad_axis w prod) am_unit step) b
  exact ⟨m,branch_add w hk hb (ad_right w (an_group w) step prod am_one_left p),p⟩

#print axioms branch_foot_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
