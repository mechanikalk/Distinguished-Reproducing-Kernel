import BZDual

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f j k l n q E W : X}

/-- At (−2,8) the sum is four. Its square gives the discriminant
    −32 and hence the required square 64. The first coordinate
    cannot itself be the square of a rational row. -/
theorem bz_extra (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (qq : IntrinsicSum Q q q l) (eight : hs_cube Q e o n E)
    (Wn : IntrinsicSum Q W n o) :
    ¬ SameRow Q W o ∧ BZDual Q e o l k W E ∧ ¬ BPSquare Q e o W := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hn := rc_succ (count_one w) two
  have rn := zr_whole w (.inl hn)
  have rW := zr_neg w rn (an_swap w Wn)
  have Wq := az_rotate w Wn (an_swap w en) (zero e).1
  have ej := az_rotate w two en ((ri_double w two).mp nn)
  have Wl := az_rotate w Wq qq ej
  obtain ⟨a,na,nE⟩ := eight
  have nj := am_move w nE am_refl (am_congr w na nn am_refl am_refl) am_refl
  have rE := zr_mul w rn (zr_mul w rn rn nn) nj
  have aj := am_closed w nn (ad_axis w nn)
  obtain ⟨z,jj,_⟩ := am_total w aj j
  obtain ⟨v,qz,_⟩ := am_total w (ad_axis w qj) z
  obtain ⟨h,Wz,_⟩ := am_total w (zr_axis w rW) z
  obtain ⟨g,jz,_⟩ := am_total w aj z
  obtain ⟨u,nk,_⟩ := am_total w (ad_axis w nn) k
  have jk := aq_comm w (am_compose w qj jj qz) aj
  have nu := bhc_assoc w nn nk jk
  have vh := ad_right w grp (an_swap w Wq) qz Wz am_one_left
  have delta : BZDelta Q e o k j h :=
    ⟨z,u,v,jj,(ri_double w two).mp nk,(ri_double w two).mp nu,vh⟩
  have Wh := bhc_assoc w (bs_neg_sq w nn (an_swap w Wn)) Wz jz
  refine ⟨fun wo => ri_two_live w two ((rc_add_zero w wo).mp (an_swap w Wn)),
    ⟨rW,rE,j,h,g,Wl,delta,Wh,aq_quad w nn jj nj nj jz⟩,?_⟩
  rintro ⟨x,rx,xx⟩
  exact ri_two_live w two (ro_proper w ⟨x,zr_real w rx,xx⟩ (roc_nonnegative w hn) Wn).2

#print axioms bz_extra
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
