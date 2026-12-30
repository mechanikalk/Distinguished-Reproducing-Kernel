import BCnBackwardEdge

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f l m n r d u : X}

/-- At endpoint i the difference between i a and l times the
    ordinary total is twice the sum of the earlier a's. Each step
    adds exactly two copies of the preceding a to that difference. -/
theorem bcn_backward_run (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hl : rc_count Q e o l) (hm : rc_count Q e o m)
    (cover : BACovers Q e o n l) (rr : IntrinsicSum Q r r d)
    (small : ∀ i a x, rc_count Q e o i → Within Q e o i n →
      BOTotal Q e o (BSpSlice Q e o G l) i a → am_mul Q e o m a x → Box Q e o x r)
    (total : BOTotal Q e o G n u) :
    ∃ a t y g x h, BCnBackwardEdge Q e o G l n a ∧
      am_mul Q e o n a t ∧ am_mul Q e o l u y ∧ IntrinsicSum Q y g t ∧
      am_mul Q e o m g x ∧ am_mul Q e o n d h ∧ Box Q e o x h := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rl := cd_axis w hl
  have rm := cd_axis w hm
  refine total (fun i p => Within Q e o i n →
    ∃ a t y g x h, BCnBackwardEdge Q e o G l i a ∧
      am_mul Q e o i a t ∧ am_mul Q e o l p y ∧ IntrinsicSum Q y g t ∧
      am_mul Q e o m g x ∧ am_mul Q e o i d h ∧ Box Q e o x h) ?_ ?_ (bo_inside w)
  · intro i p io po _
    have oo : IntrinsicSum Q o o o := (rc_add_zero w am_refl).mpr am_refl
    have lo := am_zero_right w rl
    refine ⟨o,o,o,o,o,o,⟨bo_start io am_refl,o,o,o,o,bo_start io am_refl,
      bo_start io am_refl,lo,oo,?_⟩,am_move w am_zero_left (am_rev io) am_refl am_refl,
      am_move w lo am_refl (am_rev po) am_refl,oo,am_zero_right w rm,
      am_move w am_zero_left (am_rev io) am_refl am_refl,be_self w (rc_null am_refl)⟩
    exact fun _ ij => am_zero_right w (cd_axis w (rc_succ (rc_null io) ij))
  intro i j p P' hi prev ij step jn
  have hj := rc_succ hi ij
  have rj := cd_axis w hj
  have lim : Within Q e o i n := within_trans w ⟨e,count_one w,ij⟩ jn
  obtain ⟨a,t,y,g,x,h,edge,ia,lp,yg,mg,id',bound⟩ := prev lim
  obtain ⟨_,s,read,ps⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨b,H,v,q,next,aH,ls,jH,va⟩ :=
    bcn_backward_edge w data hl hi ij (cover j hj (roc_live w hi ij) jn) edge read
  obtain ⟨T,jb,_⟩ := am_total w rj b
  obtain ⟨Y,lP,_⟩ := am_total w rl P'
  obtain ⟨A,ja,_⟩ := am_total w rj a
  obtain ⟨f',ga⟩ := plus g a
  obtain ⟨g',fa⟩ := plus f' a
  have yf := az_rotate w yg ga (ad_right w grp ij ia am_one_left ja)
  have Yg := bp_grid w yf va (ag_distrib w aH ja jH jb) (ag_distrib w ps lp ls lP) fa
  obtain ⟨x',mg',_⟩ := am_total w rm g'
  obtain ⟨D,jd,_⟩ := am_total w rj d
  obtain ⟨B,ma,_⟩ := am_total w rm a
  obtain ⟨C,aa⟩ := plus a a
  obtain ⟨E,mC,_⟩ := am_total w rm C
  have box := small i a B hi lim edge.1 ma
  have pair := be_plus w box box (ag_distrib w aa ma ma mC) rr
  exact ⟨b,T,Y,g',x',D,next,jb,lP,Yg,mg',jd,be_plus w bound pair
    (ag_distrib w (az_rotate w ga aa fa) mg mC mg') (ad_right w grp ij id' am_one_left jd)⟩

#print axioms bcn_backward_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
