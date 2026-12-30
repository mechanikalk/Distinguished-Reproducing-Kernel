import BNExpand

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b g h j l m n q : X}

/-- At l=6 and h=31, the relations h+l=l²+1 and h+1=4(l+2)
    make the form h(h+l)+l² equal to 7 times the square of 13. -/
theorem bn_six (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qq : IntrinsicSum Q q q l)
    (me : IntrinsicSum Q m e l) (le : IntrinsicSum Q l e g)
    (ml : am_mul Q e o m l b) (be : IntrinsicSum Q b e h) :
    ∃ k F H, IntrinsicSum Q l l H ∧ IntrinsicSum Q H e k ∧ BNForm Q e o h l F ∧
      ∃ u, am_mul Q e o k k u ∧ am_mul Q e o g u F := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have aj := am_closed w nn (ad_axis w nn)
  have al := an_sum_axis w (ad_axis w ml) am_unit me
  have ah := an_sum_axis w (am_closed w ml al) am_unit be
  have jn := bp_grid w (an_swap w en) (an_swap w en) qq ((ri_double w two).mp nn) two
  obtain ⟨_,je⟩ := plus j e
  have eq := rc_injective w (defect_assoc w je two jn) me am_refl
  have jm := (ag_rows w am_refl am_refl eq).mp je
  obtain ⟨d,jl,_⟩ := am_total w aj l
  have dg := az_rotate w (ad_right w grp jm jl am_one_left ml) le be
  obtain ⟨a,jj⟩ := plus j j
  have ln := defect_assoc w jn ((ri_double w two).mp nn) jj
  have ge := defect_assoc w le two ln
  obtain ⟨p,he⟩ := plus h e
  obtain ⟨_,raw,_⟩ := am_total w aj a
  have add := ag_distrib w ln jl (aq_comm w ((ri_double w two).mpr jj) aj) raw
  have ja := am_move w raw am_refl am_refl (grp.single add (az_rotate w dg ge he))
  obtain ⟨L,ll,_⟩ := am_total w al l
  obtain ⟨v,Le⟩ := plus L e
  have hl := bp_swap w (ad_right w grp me ml am_one_left ll) Le be
  obtain ⟨t,hv,_⟩ := am_total w ah v
  obtain ⟨F,tL⟩ := plus t L
  obtain ⟨_,hL,_⟩ := am_total w ah L
  obtain ⟨R,pL,_⟩ := am_total w (an_sum_axis w ah am_unit he) L
  have Rh := bp_swap w (ag_distrib w Le hL (am_one_right w ah) hv) tL
    (ad_right w grp he hL am_one_left pL)
  obtain ⟨H,dbl⟩ := plus l l
  obtain ⟨k,He⟩ := plus H e
  exact ⟨k,F,H,dbl,He,⟨v,t,L,hl,hv,ll,tL⟩,bn_expand w two nn le ge dbl He jl dg ja ll pL Rh⟩

#print axioms bn_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
