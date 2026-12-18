import RHGapCone

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J U V W Y Z : X}

/-- The forward step retains a unit of work. Scaling by n contributes
    n−1 more, and both increments from the position and flux are in the cone. -/
theorem gap_forward (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (pn : ro_positive Q e o n) (pa : ro_real_square Q e o a)
    (ae : IntrinsicSum Q a e n) (step : NormStep Q e o z n u h x j)
    (hu : ap_value Q e o h u b) (ec : IntrinsicSum Q e c b) (hc : WorkCone Q e o z c) :
    ∃ B C, ap_value Q e o j x B ∧ IntrinsicSum Q e C B ∧ WorkCone Q e o z C := by
  obtain ⟨_,_,zu,hj,nu,bx⟩ := step
  have total := (an_group w).reversible.toProbeSum.total
  have rn := ad_axis w nu
  obtain ⟨d,nc,_⟩ := am_total w rn c
  obtain ⟨l,nb,_⟩ := am_total w rn b
  obtain ⟨k,ad⟩ := total a d
  have ek := az_rotate w (an_swap w ae) ad (ag_distrib w ec (am_one_right w rn) nc nb)
  have pk := gap_add w (gap_work w rz pa) (gap_scale w pn.1 hc nc) ad
  obtain ⟨m,v,p,q,B,pm,pv,zp,lp,qv,jx⟩ := edge_gain w pn (ro_unit w) nu zu hj
    am_one_left bx (aq_second w hu (ro_self w pn.1) nu nb)
  obtain ⟨s,kp⟩ := total k p
  obtain ⟨C,sv⟩ := total s v
  exact ⟨B,C,jx,az_rotate w (az_rotate w ek kp lp) sv qv,
    gap_add w (gap_add w pk (gap_mass w pm zp) kp) (gap_work w rz pv) sv⟩

/-- The flux norm is the last summand in the step. Cancel it on
    both sides of j x* + n F + c = N(j), then remove the step scale.
    This preserves both the initial mass and the terminal flux. -/
theorem gap_backward (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (pn : ro_positive Q e o n) (step : NormStep Q e o z n u h x j)
    (nf : am_mul Q e o n F G) (jx : ap_value Q e o j x b)
    (jj : ap_value Q e o j j v) (bg : IntrinsicSum Q b G I)
    (ic : IntrinsicSum Q I c v) (hc : WorkCone Q e o z c) :
    ∃ B m p A U C, ap_value Q e o h u B ∧ ap_value Q e o u u m ∧
      am_mul Q e o z m p ∧ IntrinsicSum Q B p A ∧ IntrinsicSum Q A F U ∧
      IntrinsicSum Q U C o ∧ WorkCone Q e o z C := by
  obtain ⟨_,_,zu,hj,nu,bx⟩ := step
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have rn := ad_axis w nu
  obtain ⟨B,hu,_⟩ := ap_total w h u
  obtain ⟨m,uu,_⟩ := ap_total w u u
  obtain ⟨p,zm,_⟩ := am_total w rz m
  obtain ⟨A,bp⟩ := total B p
  have ju := ap_add w hu (ap_linear w uu zu zm) hj bp
  obtain ⟨d,na,_⟩ := am_total w rn A
  obtain ⟨_,dv⟩ := total d v
  have db := ap_unique w (ah_add_right w (aq_second w ju (ro_self w pn.1) nu na) jj bx dv) jx
  obtain ⟨U,af⟩ := total A F
  obtain ⟨H,nu',_⟩ := am_total w rn U
  have vh := az_rotate w (an_swap w ((ag_rows w am_refl am_refl db).mp dv))
    (ag_distrib w af na nf nu') bg
  obtain ⟨_,hc'⟩ := total H c
  have zero := group.cancel (az_rotate w vh hc' ic)
    (group.reversible.toProbeSum.zero (ra_origin w) v).2 am_refl
  obtain ⟨C,uc,_⟩ := group.inverse U
  obtain ⟨_,nc,_⟩ := am_total w rn C
  have same := group.cancel (ag_distrib w uc nu' nc (am_zero_right w rn)) hc' (am_rev zero)
  exact ⟨B,m,p,A,U,C,hu,uu,zm,bp,af,uc,gap_divide w pn hc (am_move w nc am_refl am_refl same)⟩

#print axioms gap_forward
#print axioms gap_backward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
