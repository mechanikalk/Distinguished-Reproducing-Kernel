import BEOrder
import BESquare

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- For a prime distinct from two, write p = k + 2 with k positive.
    Then p k is at least p, so the gap from 2p to p² contains two. -/
theorem be_trace_radius (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e b) (odd : ¬ SameRow Q p b)
    (pp : am_mul Q e o p p m) (add : IntrinsicSum Q p p r) :
    ∃ d, rc_count Q e o d ∧ IntrinsicSum Q d b m ∧ Within Q e o b r ∧ Within Q e o r d := by
  obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ni : ¬ SameRow Q i o := fun io =>
    hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  obtain ⟨k,hk,ke⟩ := (rc_cases hi).resolve_left ni
  have kb := az_rotate w ke two ie
  have nk : ¬ SameRow Q k o := fun ko => odd (am_rev ((rc_add_zero w ko).mp (an_swap w kb)))
  have bp : Within Q e o b p := ⟨k,hk,an_swap w kb⟩
  obtain ⟨j,_,pk⟩ := cd_mul w hp.1 hk
  have pj := be_mono w hp.1 (be_pos w hk nk) (am_one_right w (cd_axis w hp.1)) pk
  obtain ⟨z,hz,bz⟩ := within_trans w bp pj
  have jr := ad_right w (an_group w) kb (aq_comm w pk (cd_axis w hk))
    ((ri_double w two).mpr add) pp
  obtain ⟨d,rz⟩ := (an_group w).reversible.toProbeSum.total r z
  exact ⟨d,count_add w (count_add w hp.1 hp.1 add) hz rz,
    defect_assoc w rz (an_swap w bz) (an_swap w jr),
    within_trans w bp ⟨p,hp.1,add⟩,z,hz,rz⟩

/-- For 0 ≤ s ≤ m and b ≤ r ≤ d with d + b = m, the difference
    s − r fits in the box of radius d on either side of zero. -/
theorem be_trace_box (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hs : rc_count Q e o s) (sm : Within Q e o s m)
    (db : IntrinsicSum Q d b m) (br : Within Q e o b r) (rd : Within Q e o r d)
    (sum : IntrinsicSum Q r c s) : Box Q e o c d := by
  have grp := an_group w
  obtain ⟨q,hq,rq|sq⟩ := rc_distance w hr hs
  · obtain ⟨k,hk,bk⟩ := br
    obtain ⟨g,hg,sg⟩ := sm
    obtain ⟨l,kq⟩ := grp.reversible.toProbeSum.total k q
    have bl := az_rotate w bk kq rq
    have lg := an_swap w (az_difference w sg (an_swap w db) bl)
    exact ⟨q,hq,within_trans w ⟨k,hk,an_swap w kq⟩ ⟨g,hg,lg⟩,
      .inl (grp.cancel sum rq am_refl)⟩
  have zero := (grp.reversible.toProbeSum.zero (ra_origin w) s).2
  exact ⟨q,hq,within_trans w ⟨s,hs,an_swap w sq⟩ rd,
    .inr (an_swap w (az_difference w sum zero sq))⟩

/-- Combining the original filter with its opposite gives a filter
    at p² whose displacement is bounded by p² − 2. -/
theorem be_trace (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e b) (odd : ¬ SameRow Q p b)
    (box : Box Q e o a p) (rel : BEFilter Q e o p a F G) :
    ∃ m c d u H, am_mul Q e o p p m ∧ rc_count Q e o d ∧ IntrinsicSum Q d b m ∧
      Box Q e o c d ∧ IntrinsicSum Q a u o ∧ BOData Q e o H ∧
      BEFilter Q e o p u G H ∧ BEFilter Q e o m c F H := by
  have ha : Whole Q e o a := by
    obtain ⟨x,hx,_,ax|xa⟩ := box
    · exact .inl (count_move w hx (am_rev ax))
    exact .inr ⟨x,hx,xa⟩
  have grp := an_group w
  obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨r,add⟩ := grp.reversible.toProbeSum.total p p
  obtain ⟨d,hd,db,br,rd⟩ := be_trace_radius w hp two odd pp add
  obtain ⟨s,aa,_⟩ := am_total w (bx_box_axis w box) a
  obtain ⟨c,sum⟩ := grp.reversible.onto r s
  have bound := be_trace_box w (count_add w hp.1 hp.1 add) (whole_square w ha aa)
    (bk_upper w (bq_box_mul w box box aa pp)) db br rd sum
  obtain ⟨u,au⟩ := grp.reversible.onto a o
  obtain ⟨H,hH,rev,even⟩ := be_square w data out hp.1 hp.2.1 ha rel pp aa add sum au
  exact ⟨m,c,d,u,H,pp,hd,db,bound,au,hH,rev,even⟩

#print axioms be_trace_radius
#print axioms be_trace_box
#print axioms be_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
