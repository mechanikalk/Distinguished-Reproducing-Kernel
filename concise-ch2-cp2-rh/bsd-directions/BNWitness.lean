import BNFirst
import BNSecond
import BNSix
import BNReduce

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- At six, the successor and the complementary factor of
    the cube plus one supply the two different readings. -/
theorem bn_witness (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qq : IntrinsicSum Q q q l) :
  ∃ m g b h d c W x U y V r s a, IntrinsicSum Q m e l ∧ IntrinsicSum Q l e g ∧
    am_mul Q e o m l b ∧ IntrinsicSum Q b e h ∧ am_mul Q e o g h d ∧
    rc_count Q e o d ∧ ¬ SameRow Q d o ∧ hs_cube Q e o d c ∧ IntrinsicSum Q W d o ∧
    am_mul Q e o l g a ∧ IntrinsicSum Q a x o ∧ am_mul Q e o l d y ∧
    IntrinsicSum Q x d r ∧ IntrinsicSum Q y d s ∧ ¬ SameRow Q r o ∧ ¬ SameRow Q s o ∧
    ¬ BNBase Q e o q r ∧ ¬ BNBase Q e o q s ∧
    (∃ t, am_mul Q e o r s t ∧ ¬ BNBase Q e o q t) ∧ BNSeparate Q e o d c W x U y V := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hn := rc_succ (count_one w) two
  have hq := count_add w (count_one w) hn en
  have hl := count_add w hq hq qq
  have hj := count_mul w hn hn nn
  have jn := bp_grid w (an_swap w en) (an_swap w en) qq ((ri_double w two).mp nn) two
  obtain ⟨m,jm⟩ := plus j e
  have me := defect_assoc w jm two jn
  have hm := rc_succ hj jm
  have nm := roc_live w hj jm
  obtain ⟨g,le⟩ := plus l e
  have hg := rc_succ hl le
  have ng := roc_live w hl le
  obtain ⟨b,hb,ml⟩ := cd_mul w hm hl
  obtain ⟨h,be⟩ := plus b e
  have hh := rc_succ hb be
  obtain ⟨d,hd,gh⟩ := cd_mul w hg hh
  have nd := aq_live w gh ng (roc_live w hb be)
  obtain ⟨c,cube,_⟩ := denominator_cube w (cd_axis w hd)
  obtain ⟨W,dW⟩ := grp.reversible.onto d o
  have nW := fun wo => nd ((rc_add_zero w wo).mp dW)
  obtain ⟨Y,dd,dc⟩ := id cube
  have anchor := bn_negs w hd (rc_null am_refl) dd dc am_zero_left
    (grp.reversible.toProbeSum.zero (ra_origin w) c).2 dW
  obtain ⟨k,F,H,ll,He,form,u,kk,gu⟩ := bn_six w two en nn qq me le ml be
  have hk := rc_succ (count_add w hl hl ll) He
  obtain ⟨a,_,lg⟩ := cd_mul w hl hg
  obtain ⟨x,ax⟩ := grp.reversible.onto a o
  obtain ⟨v,hv,mm⟩ := cd_mul w hm hm
  have lv := an_swap w (az_rotate w (ag_distrib w me mm (am_one_right w (cd_axis w hm)) ml) me be)
  obtain ⟨U,pt⟩ := bn_first w hl hg hh hm hk form kk gu gh lg mm lv cube ax
  obtain ⟨y,_,ly⟩ := cd_mul w hl hd
  have other := bn_second w hl hd me le ml be gh cube ly dd
  obtain ⟨r,_,gv⟩ := cd_mul w hg hv
  obtain ⟨s,_,gd⟩ := cd_mul w hg hd
  have ar := ag_distrib w lv (aq_comm w lg (cd_axis w hg)) gv gh
  have xr := an_swap w (ro_back w (an_swap w ar) ax)
  have ys := ad_right w grp le ly am_one_left gd
  have excluded := bn_three w two en nn qq hm me le ml be gh
  exact ⟨m,g,b,h,d,c,W,x,U,y,Y,r,s,a,me,le,ml,be,gh,hd,nd,cube,an_swap w dW,lg,ax,ly,
    xr,ys,aq_live w gv ng (aq_live w mm nm nm),aq_live w gd ng nd,
    bn_reduce w two en (zr_whole w (.inl hg)) ng (zr_whole w (.inl hm)) nm
      mm gh gv gd excluded (an_swap w dW) anchor nW pt other xr ys⟩

#print axioms bn_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
