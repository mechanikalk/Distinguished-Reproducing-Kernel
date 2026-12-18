import RHRadiusCross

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

/-- The radius c is less than two. -/
theorem radius_two (w : rw_marked Q e o f M D P) (scale : RadiusScale Q e o a b c m) :
    ∃ u, ro_positive Q e o u ∧ IntrinsicSum Q c u m := by
  obtain ⟨ee,ea,bb,aa,pa,pb,_⟩ := scale
  obtain ⟨i,ba,_⟩ := am_total w (ad_axis w bb) a
  have ac := ad_right w (an_group w) ea am_one_left aa ba
  have bi := ag_distrib w ea (am_one_right w (ad_axis w bb)) ba bb
  obtain ⟨u,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨u,ro_rise w pa.1 pb ab,az_rotate w (an_swap w ac) ab (an_swap w bi)⟩

/-- If N(d)+i≤c, then Z+Z* is at least 2i.
    Indeed Z+Z* = b ((d+d*)² + 2(c−N(d))) and b=1+a. -/
theorem radius_margin (w : rw_marked Q e o f M D P) (scale : RadiusScale Q e o a b c m)
    (dd : am_mul Q e o d d z) (dn : NormAt Q e o d n)
    (zc : IntrinsicSum Q z c t) (bt : am_mul Q e o b t Z)
    (pi : ro_positive Q e o i) (pl : ro_real_square Q e o l)
    (ni : IntrinsicSum Q n i k) (kl : IntrinsicSum Q k l c) (ii : IntrinsicSum Q i i j) :
    ∃ Y R u, am_star Q e o Z Y ∧ IntrinsicSum Q Z Y R ∧
      ro_real_square Q e o u ∧ IntrinsicSum Q j u R := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨_,ea,_,aa,pa,pb,pc⟩ := scale
  obtain ⟨f',df,nf⟩ := dn
  have rf := am_star_axis w (am_star_rev w df)
  obtain ⟨y,ff,_⟩ := am_total w rf f'
  obtain ⟨x,dx⟩ := total d f'
  have sx := ap_star_add w df (am_star_rev w df) dx (an_swap w dx)
  obtain ⟨r,xx,_⟩ := am_total w (am_star_axis w sx) x
  obtain ⟨v,zy⟩ := total z y
  obtain ⟨g,nn⟩ := total n n
  have vg := residual_square w df nf dd ff dx xx zy nn
  obtain ⟨q,yc⟩ := total y c
  have tq := ap_star_add w (ac_star_product w df df dd ff) (ro_self w pc.1) zc yc
  obtain ⟨Y,bq,_⟩ := am_total w (ad_axis w bt) q
  have st := ac_star_product w (ro_self w pb.1) tq bt bq
  obtain ⟨h,cc⟩ := total c c
  obtain ⟨p,kk⟩ := total k k
  obtain ⟨s,ll⟩ := total l l
  obtain ⟨A,vh⟩ := total v h
  have tqA := raq_medial w zy cc zc yc vh
  have gp := raq_medial w ni ni nn ii kk
  have ps := raq_medial w kl kl kk ll cc
  obtain ⟨B,js⟩ := total j s
  have gB := az_rotate w gp js ps
  have rb := defect_assoc w vg gB vh
  obtain ⟨C,sr⟩ := total s r
  have jc := az_rotate w js sr (an_swap w rb)
  have pC := ro_add w (ro_add w pl pl ll) ⟨x,sx,xx⟩ sr
  have pA := ro_add w (ro_add w pi.1 pi.1 ii) pC jc
  obtain ⟨E,aA,_⟩ := am_total w (ad_axis w aa) A
  obtain ⟨R,bA,_⟩ := am_total w (ad_axis w bt) A
  obtain ⟨u,ce⟩ := total C E
  exact ⟨Y,R,u,st,ag_distrib w tqA bt bq bA,ro_add w pC (ro_product w pa.1 pA aA) ce,
    az_rotate w jc ce (ad_right w group ea am_one_left aA bA)⟩

#print axioms radius_two
#print axioms radius_margin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
