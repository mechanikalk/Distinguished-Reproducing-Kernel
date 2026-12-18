import RHRadiusFlux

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

/-- The transformed pairing is J (b x)*. -/
def RadiusPair (Q : X → X → Prop) (e o b x J B : X) : Prop :=
  ∃ X', am_mul Q e o b x X' ∧ ap_value Q e o J X' B

theorem radius_pairing (w : rw_marked Q e o f M D P) (rb : Aligned Q e b) (x J : X) :
    ∃ B, RadiusPair Q e o b x J B := by
  obtain ⟨X',bx,_⟩ := am_total w rb x
  obtain ⟨B,jx,_⟩ := ap_total w J X'
  exact ⟨B,X',bx,jx⟩

/-- B = n(A + Z N(u) + l) + N(J), where l = a(n−2)N(u) ≥ 0.
    The same gain will be read forwards and backwards. -/
theorem radius_gain (w : rw_marked Q e o f M D P) (scale : RadiusScale Q e o a b c m)
    (zc : IntrinsicSum Q z c t) (bt : am_mul Q e o b t Z)
    (pn : ro_positive Q e o n) (pr : ro_real_square Q e o r) (mr : IntrinsicSum Q m r n)
    (step : NormStep Q e o z n u h x j)
    (old : RadiusFlux Q e o a u h H) (next : RadiusFlux Q e o a x j J)
    (init : RadiusPair Q e o b u H A) (last : RadiusPair Q e o b x J B)
    (jj : ap_value Q e o J J v) :
    ∃ d p l y k q, ap_value Q e o u u d ∧ am_mul Q e o Z d p ∧
      ro_real_square Q e o l ∧ IntrinsicSum Q A p y ∧ IntrinsicSum Q y l k ∧
      am_mul Q e o n k q ∧ IntrinsicSum Q q v B := by
  have total := (an_group w).reversible.toProbeSum.total
  have pa := scale.2.2.2.2.1
  have pb := scale.2.2.2.2.2.1
  obtain ⟨R,ar,_⟩ := am_total w (am_star_axis w (ro_self w pa.1)) r
  obtain ⟨U,X',F,G,V,Y,nu,bx,uj,bH,Zu,ru,fg,yv⟩ :=
    radius_step w scale zc bt mr ar step old next
  obtain ⟨d,uu,_⟩ := ap_total w u u
  obtain ⟨p,zp,_⟩ := am_total w (ad_axis w Zu) d
  obtain ⟨l,rl,_⟩ := am_total w (ad_axis w ru) d
  obtain ⟨y,ap⟩ := total A p
  obtain ⟨k,yl⟩ := total y l
  obtain ⟨q,nk,_⟩ := am_total w (ad_axis w nu) k
  obtain ⟨_,bu,hu⟩ := init
  obtain ⟨r',hh,_⟩ := ap_total w H u
  obtain ⟨_,br,_⟩ := am_total w (ad_axis w bu) r'
  have br' := am_move w br am_refl am_refl
    (ap_unique w (aq_second w hh (ro_self w pb.1) bu br) hu)
  have yu := ap_add w (ap_linear w hh bH br') (ap_linear w uu Zu zp) fg ap
  have ju := ap_add w yu (ap_linear w uu ru rl) yv yl
  obtain ⟨_,qv⟩ := total q v
  obtain ⟨_,bx',jx⟩ := last
  have jx' := ah_add_right w (aq_second w ju (ro_self w pn.1) nu nk) jj uj qv
  exact ⟨d,p,l,y,k,q,uu,zp,ro_product w (ro_product w pa.1 pr ar) (ro_diag w uu) rl,ap,yl,nk,
    (ag_rows w am_refl am_refl (ap_unique w (ap_compat w jx' am_refl
      (am_congr w bx bx' am_refl am_refl) am_refl) jx)).mp qv⟩

theorem radius_forward (w : rw_marked Q e o f M D P) (scale : RadiusScale Q e o a b c m)
    (zc : IntrinsicSum Q z c t) (bt : am_mul Q e o b t Z)
    (pn : ro_positive Q e o n) (pr : ro_real_square Q e o r) (mr : IntrinsicSum Q m r n)
    (step : NormStep Q e o z n u h x j)
    (rz : Aligned Q e Z)
    (old : RadiusFlux Q e o a u h H) (init : RadiusPair Q e o b u H A)
    (es : IntrinsicSum Q e s A) (hs : WorkCone Q e o Z s) :
    ∃ J B C, RadiusFlux Q e o a x j J ∧ RadiusPair Q e o b x J B ∧
      IntrinsicSum Q e C B ∧ WorkCone Q e o Z C := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨J,next⟩ := radius_flux w (ad_axis w scale.2.2.2.1) x j
  obtain ⟨B,last⟩ := radius_pairing w (ad_axis w bt) x J
  obtain ⟨v,jj,_⟩ := ap_total w J J
  obtain ⟨d,p,l,y,k,q,uu,zp,pl,ap,yl,nk,qv⟩ :=
    radius_gain w scale zc bt pn pr mr step old next init last jj
  obtain ⟨i,sp⟩ := total s p
  obtain ⟨g,il⟩ := total i l
  have eg := az_rotate w (az_rotate w es sp ap) il yl
  have hg := gap_add w (gap_add w hs (gap_mass w (ro_diag w uu) zp) sp) (gap_work w rz pl) il
  obtain ⟨t',er⟩ := total e r
  have en := az_rotate w scale.1 er mr
  obtain ⟨T,ng,_⟩ := am_total w (ad_axis w nk) g
  obtain ⟨u',tu⟩ := total t' T
  have eu := az_rotate w en tu (ag_distrib w eg (am_one_right w (ad_axis w nk)) ng nk)
  have hu := gap_add w (gap_work w rz (ro_add w (ro_unit w).1 pr er)) (gap_scale w pn.1 hg ng) tu
  obtain ⟨C,uv⟩ := total u' v
  exact ⟨J,B,C,next,last,az_rotate w eu uv qv,gap_add w hu (gap_work w rz (ro_diag w jj)) uv⟩

#print axioms RadiusPair
#print axioms radius_pairing
#print axioms radius_gain
#print axioms radius_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
