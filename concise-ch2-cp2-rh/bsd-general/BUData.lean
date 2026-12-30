import BUStrip

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop}
variable {e o f v x y : X}

/-- Removing the full power of any prime divisor leaves a smaller
    positive count. This constructs a reading without choosing a prime order. -/
theorem bu_exists (w : rw_marked Q e o f M D P) (law : BULaw Q e o L)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) : ∃ y, BUProduct Q e o L x y := by
  refine row_count_descent w (fun x => ¬ SameRow Q x o → ∃ y, BUProduct Q e o L x y)
    ?_ hx nx
  intro x hx ih nx
  rcases hs_row_cases w x e with xe|ne
  · exact ⟨e,bu_start xe am_refl⟩
  obtain ⟨p,hp,px⟩ := count_prime_factor w hx nx ne
  obtain ⟨k,d,a,block⟩ := bx_block_exists w hx nx hp px
  obtain ⟨_,_,_,_,_,_,_,drop⟩ := bx_block_info w block
  obtain ⟨_,_,pow,ha,pa,_⟩ := id block
  obtain ⟨v,prev⟩ := ih a ha drop (fun ao => pa (cd_zero w hp.1 ao))
  have read := law p k hp (rpow_count pow)
  obtain ⟨u,loc⟩ := read.1
  obtain ⟨y,uv,_⟩ := am_total w (am_star_axis w (whole_real w (read.2.1 u loc))) v
  exact ⟨y,bu_push block loc prev uv⟩

theorem bu_unit (w : rw_marked Q e o f M D P)
    (prod : BUProduct Q e o L x y) (xe : SameRow Q x e) : SameRow Q y e := by
  refine prod (fun a u => SameRow Q a e → SameRow Q u e) (fun _ _ _ ue _ => ue) ?_ xe
  intro p k d a x u v y block _ _ _ xe
  obtain ⟨hd,_,ne,_⟩ := bx_block_info w block
  obtain ⟨_,_,_,ha,_,da⟩ := block
  exact (ne (factor_one w hd ha (am_move w da am_refl am_refl xe)).1).elim

/-- Strip the same prime from both readings. Only the index power
    needs cancellation, so a zero coefficient causes no exception. -/
theorem bu_unique (w : rw_marked Q e o f M D P) (law : BULaw Q e o L)
    (left : BUProduct Q e o L x y) (right : BUProduct Q e o L x v) :
    SameRow Q y v := by
  refine left (fun a u => ∀ v, BUProduct Q e o L a v → SameRow Q u v) ?_ ?_ v right
  · exact fun _ _ ae ue _ t => am_trans ue (am_rev (bu_unit w t ae))
  intro p k d a x u v y block loc ih uv t other
  obtain ⟨_,_,_,_,_,pd,_⟩ := bx_block_info w block
  obtain ⟨hp,_,pow,ha,_,da⟩ := id block
  have px := cd_trans w pd (show CountDvd Q e o d x from ⟨a,ha,da⟩)
  obtain ⟨j,b,m,r,s,second,entry,prev,rs⟩ := bu_strip w law other hp px
  obtain ⟨kj,_,agree⟩ := bx_block_same w block second
  have ur := (law p k hp (rpow_count pow)).2.2 p j u r am_refl kj loc entry
  exact am_congr w uv rs ur (ih s (bu_move w prev (am_rev agree) am_refl))

/-- The same positive indices and signed readings can now be used
    in every divisor scan of the order test. -/
theorem bu_data (w : rw_marked Q e o f M D P) (law : BULaw Q e o L) :
    BOData Q e o (BUProduct Q e o L) := by
  refine ⟨fun _ => bu_exists w law,?_,?_⟩
  · intro x y _ _ prod
    refine prod (fun _ b => Whole Q e o b)
      (fun _ _ _ be => .inl (count_move w (count_one w) (am_rev be))) ?_
    intro p k d a x u v y block loc ih uv
    have read := law p k block.1 (rpow_count block.2.2.1)
    exact whole_mul w (read.2.1 u loc) ih uv
  intro x y u v _ _ xy left right
  exact bu_unique w law left (bu_move w right (am_rev xy) am_refl)

#print axioms bu_exists
#print axioms bu_unit
#print axioms bu_unique
#print axioms bu_data
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
