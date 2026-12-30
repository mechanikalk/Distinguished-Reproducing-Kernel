import RHRadiusGain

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
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Remove one step while carrying the terminal contribution n F.
    The extra work l and the divided remainder both stay in the cone. -/
theorem radius_backward (w : rw_marked Q e o f M D P) (scale : RadiusScale Q e o a b c m)
    (zc : IntrinsicSum Q z c t) (bt : am_mul Q e o b t Z)
    (pn : ro_positive Q e o n) (pr : ro_real_square Q e o r) (mr : IntrinsicSum Q m r n)
    (step : NormStep Q e o z n u h x j)
    (rz : Aligned Q e Z)
    (next : RadiusFlux Q e o a x j J) (last : RadiusPair Q e o b x J B)
    (nf : am_mul Q e o n F G) (jj : ap_value Q e o J J v)
    (bg : IntrinsicSum Q B G I) (ic : IntrinsicSum Q I C v) (hc : WorkCone Q e o Z C) :
    ∃ H A d p y U E, RadiusFlux Q e o a u h H ∧ RadiusPair Q e o b u H A ∧
      ap_value Q e o u u d ∧ am_mul Q e o Z d p ∧ IntrinsicSum Q A p y ∧
      IntrinsicSum Q y F U ∧ IntrinsicSum Q U E o ∧ WorkCone Q e o Z E := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨H,old⟩ := radius_flux w (ad_axis w scale.2.2.2.1) u h
  obtain ⟨A,init⟩ := radius_pairing w (ad_axis w bt) u H
  obtain ⟨d,p,l,y,k,q,uu,zp,pl,ap,yl,nk,qv⟩ :=
    radius_gain w scale zc bt pn pr mr step old next init last jj
  obtain ⟨T,kf⟩ := total k F
  obtain ⟨N,nt,_⟩ := am_total w (ad_axis w nk) T
  have vh := az_rotate w (an_swap w qv) (ag_distrib w kf nk nf nt) bg
  obtain ⟨_,nc⟩ := total N C
  have zo := group.cancel (az_rotate w vh nc ic)
    (group.reversible.toProbeSum.zero (ra_origin w) v).2 am_refl
  obtain ⟨R,tr,_⟩ := group.inverse T
  obtain ⟨_,nr,_⟩ := am_total w (ad_axis w nk) R
  have same := group.cancel (ag_distrib w tr nt nr (am_zero_right w (ad_axis w nk))) nc (am_rev zo)
  have hr := gap_divide w pn hc (am_move w nr am_refl am_refl same)
  obtain ⟨U,yf⟩ := total y F
  obtain ⟨E,lr⟩ := total l R
  have ul := an_swap w (az_rotate w (an_swap w yl) yf kf)
  exact ⟨H,A,d,p,y,U,E,old,init,uu,zp,ap,yf,az_rotate w ul lr tr,gap_add w (gap_work w rz pl) hr lr⟩

/-- The first step from (0,1) has x=j=1 on rows, so J=b and
    J (b x)*=2. Keep one unit and put the other in the cone. -/
theorem radius_first (w : rw_marked Q e o f M D P) (scale : RadiusScale Q e o a b c m)
    (rz : Aligned Q e Z) (step : NormStep Q e o z n o e x j) :
    ∃ J B C, RadiusFlux Q e o a x j J ∧ RadiusPair Q e o b x J B ∧
      IntrinsicSum Q e C B ∧ WorkCone Q e o Z C := by
  obtain ⟨_,_,zo,ej,no,nj⟩ := step
  have je := (rc_add_zero w ((am_zero w zo).mpr (.inr am_refl))).mp ej
  have ex := am_trans je ((rc_add_zero w ((am_zero w no).mpr (.inr am_refl))).mp (an_swap w nj))
  obtain ⟨ee,ea,bb,aa,_,pb,_⟩ := scale
  have ax := am_move w (am_one_right w (ad_axis w aa)) am_refl ex am_refl
  have bx := am_move w (am_one_right w (ad_axis w bb)) am_refl ex am_refl
  exact ⟨b,m,e,⟨a,ax,(ag_rows w je am_refl am_refl).mp ea⟩,
    ⟨b,bx,norm_pair_axis w ⟨b,ro_self w pb.1,bb⟩⟩,ee,gap_work w rz (ro_unit w).1⟩

#print axioms radius_backward
#print axioms radius_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
