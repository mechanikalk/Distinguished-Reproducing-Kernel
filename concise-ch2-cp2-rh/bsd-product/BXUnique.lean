import BXStrip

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


theorem bx_exists (w : rw_marked Q e o f M D P)
    (all : ∀ p, CountPrime Q e o p → BQPrime Q e o i n q c p)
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
  obtain ⟨u,loc⟩ := bx_local_exists w (all p hp) (rpow_count pow)
  have box := bx_local_box w (all p hp) loc block
  obtain ⟨y,uv,_⟩ := am_total w (bx_box_axis w box) v
  exact ⟨y,bx_push block loc prev uv⟩

theorem bx_unit (w : rw_marked Q e o f M D P)
    (prod : BXProduct Q e o c x y) (xe : SameRow Q x e) : SameRow Q y e := by
  refine prod (fun a u => SameRow Q a e → SameRow Q u e) (fun _ _ _ ue _ => ue) ?_ xe
  intro p k d a x u v y block _ _ _ xe
  obtain ⟨hd,_,ne,_⟩ := bx_block_info w block
  obtain ⟨_,_,_,ha,_,da⟩ := block
  exact (ne (factor_one w hd ha (am_move w da am_refl am_refl xe)).1).elim

/-- Compare two orders by removing exactly the same prime from both.
    Only the positive index power is ever cancelled. -/
theorem bx_unique (w : rw_marked Q e o f M D P)
    (all : ∀ p, CountPrime Q e o p → BQPrime Q e o i n q c p)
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
  exact am_congr w uv rs (bx_local_unique w (all p hp) loc entry kj)
    (ih s (bx_move w prev (am_rev agree) am_refl))

theorem bx_box (w : rw_marked Q e o f M D P)
    (all : ∀ p, CountPrime Q e o p → BQPrime Q e o i n q c p)
    (prod : BXProduct Q e o c x y) : Box Q e o y x := by
  refine prod (fun a u => Box Q e o u a) ?_ ?_
  · intro a u ae ue
    exact ⟨e,count_one w,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ae)⟩,.inl ue⟩
  intro p k d a x u v y block loc ih uv
  exact bq_box_mul w (bx_local_box w (all p block.1) loc block) ih uv block.2.2.2.2.2

theorem bx_blank (w : rw_marked Q e o f M D P)
    (prod : BXProduct Q e o c x y) (hp : CountPrime Q e o p)
    (bad : BQCritical Q e o p c) (px : CountDvd Q e o p x) : SameRow Q y o := by
  obtain ⟨_,_,_,_,_,_,loc,_,uv⟩ := bx_strip w prod hp px
  have uo := (loc.resolve_right (fun h => h.1 bad)).2
  exact (am_zero w uv).mpr (.inl uo)

#print axioms bx_exists
#print axioms bx_unit
#print axioms bx_unique
#print axioms bx_box
#print axioms bx_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
