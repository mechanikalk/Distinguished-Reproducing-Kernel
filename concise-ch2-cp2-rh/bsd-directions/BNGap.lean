import BNCube

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h l n q s t u x y z A B H K W : X}

/-- Changing W to y adds s(x+y+W) to the form. The remaining
    summand in s(x+y+z) is exactly the product st. -/
theorem bn_gap (w : rw_marked Q e o f M D P)
    (first : BNForm Q e o x W A) (second : BNForm Q e o x y B)
    (diff : IntrinsicSum Q W s y) (xy : IntrinsicSum Q x y l)
    (lz : IntrinsicSum Q l z u) (wt : IntrinsicSum Q W t z)
    (su : am_mul Q e o s u H) (st : am_mul Q e o s t K) :
    ∃ a, IntrinsicSum Q A H a ∧ IntrinsicSum Q B K a := by
  obtain ⟨a,b,c,xW,xa,ww,bc⟩ := first
  obtain ⟨d,m,g,xd,xm,yy,mg⟩ := second
  have plus := (an_group w).reversible.toProbeSum.total
  have rs := ad_axis w su
  obtain ⟨p,sx,_⟩ := am_total w rs x
  have bp := ag_distrib w (bp_sum w xW xd diff) xa (aq_comm w sx (ad_axis w xa)) xm
  obtain ⟨v,Wy⟩ := plus W y
  obtain ⟨r,sv,_⟩ := am_total w rs v
  have cr := bp_square_gap w ww yy Wy diff sv
  obtain ⟨i,lW⟩ := plus l W
  obtain ⟨j,si,_⟩ := am_total w rs i
  have xv := az_rotate w xy (an_swap w Wy) lW
  have Aj := bp_grid w bp cr mg bc (ag_distrib w xv sx sv si)
  have jK := ag_distrib w (defect_assoc w lW wt lz) si st su
  obtain ⟨v',BK⟩ := plus B K
  exact ⟨v',az_rotate w Aj jK BK,BK⟩

/-- On the diagonal the two summands are twice the square
    and the square itself. -/
theorem bn_diagonal (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (form : BNForm Q e o W W A) (ww : am_mul Q e o W W h) :
    am_mul Q e o q h A := by
  obtain ⟨i,j,v,wi,wj,sq,sum⟩ := form
  have grp := an_group w
  have hh := ag_distrib w wi ww ww wj
  have vh := am_congr w sq ww am_refl am_refl
  have rq := an_sum_axis w am_unit (an_sum_axis w am_unit am_unit two) en
  obtain ⟨_,qh,_⟩ := am_total w rq h
  have add := ad_right w grp (an_swap w en) ((ri_double w two).mpr hh) am_one_left qh
  exact am_move w qh am_refl am_refl (grp.single add ((ag_rows w am_refl vh am_refl).mp sum))

#print axioms bn_gap
#print axioms bn_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
