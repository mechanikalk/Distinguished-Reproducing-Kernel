import BYLocal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}


theorem by_exists (w : rw_marked Q e o f M D P)
    (all : ∀ p, CountPrime Q e o p → BYPrime Q e o i c p)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) : ∃ y, BXProduct Q e o c x y := by
  refine row_count_descent w (fun x => ¬ SameRow Q x o → ∃ y, BXProduct Q e o c x y)
    ?_ hx nx
  intro x hx ih nx
  rcases hs_row_cases w x e with xe|ne
  · exact ⟨e,bx_start xe am_refl⟩
  obtain ⟨p,hp,px⟩ := count_prime_factor w hx nx ne
  obtain ⟨k,d,a,block⟩ := bx_block_exists w hx nx hp px
  obtain ⟨_,_,_,_,_,_,_,drop⟩ := bx_block_info w block
  obtain ⟨_,_,pow,ha,pa,_⟩ := id block
  obtain ⟨v,prev⟩ := ih a ha drop (fun ao => pa (cd_zero w hp.1 ao))
  obtain ⟨u,loc⟩ := by_local_exists (all p hp) (rpow_count pow)
  have box := by_local_box w (all p hp) loc block
  obtain ⟨y,uv,_⟩ := am_total w (bx_box_axis w box) v
  exact ⟨y,bx_push block loc prev uv⟩

/-- Compare two orders by removing exactly the same prime from both.
    Only the positive index power is ever cancelled. -/
theorem by_unique (w : rw_marked Q e o f M D P)
    (all : ∀ p, CountPrime Q e o p → BYPrime Q e o i c p)
    (left : BXProduct Q e o c x y) (right : BXProduct Q e o c x v) :
    SameRow Q y v := by
  refine left (fun a u => ∀ v, BXProduct Q e o c a v → SameRow Q u v) ?_ ?_ v right
  · exact fun _ _ ae ue _ t => am_trans ue (am_rev (bx_unit w t ae))
  intro p k d a x u v y block loc ih uv t other
  obtain ⟨_,_,_,_,_,pd,_⟩ := bx_block_info w block
  obtain ⟨hp,_,_,ha,_,da⟩ := id block
  have px := cd_trans w pd (show CountDvd Q e o d x from ⟨a,ha,da⟩)
  obtain ⟨j,b,m,r,s,second,entry,prev,rs⟩ := bx_strip w other hp px
  obtain ⟨kj,_,agree⟩ := bx_block_same w block second
  exact am_congr w uv rs (by_local_unique w (all p hp) loc entry kj)
    (ih s (bx_move w prev (am_rev agree) am_refl))

theorem by_box (w : rw_marked Q e o f M D P)
    (all : ∀ p, CountPrime Q e o p → BYPrime Q e o i c p)
    (prod : BXProduct Q e o c x y) : Box Q e o y x := by
  refine prod (fun a u => Box Q e o u a) ?_ ?_
  · intro a u ae ue
    exact ⟨e,count_one w,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ae)⟩,.inl ue⟩
  intro p k d a x u v y block loc ih uv
  exact bq_box_mul w (by_local_box w (all p block.1) loc block) ih uv block.2.2.2.2.2

#print axioms by_exists
#print axioms by_unique
#print axioms by_box
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
