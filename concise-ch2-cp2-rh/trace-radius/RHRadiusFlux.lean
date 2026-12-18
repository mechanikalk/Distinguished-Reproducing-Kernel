import RHRadiusScale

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

/-- Change only the flux coordinate, by J=j+a x. -/
def RadiusFlux (Q : X → X → Prop) (e o a x j J : X) : Prop :=
  ∃ y, am_mul Q e o a x y ∧ IntrinsicSum Q j y J

theorem radius_flux (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (x j : X) :
    ∃ J, RadiusFlux Q e o a x j J := by
  obtain ⟨y,ay,_⟩ := am_total w ra x
  obtain ⟨J,jy⟩ := (an_group w).reversible.toProbeSum.total j y
  exact ⟨J,y,ay,jy⟩

/-- Write n=m+r. Then b(a+c)+ar=an, since a+c=ba and b²=m. -/
theorem radius_excess (w : rw_marked Q e o f M D P) (scale : RadiusScale Q e o a b c m)
    (mr : IntrinsicSum Q m r n) (ba : am_mul Q e o b a A)
    (bc : am_mul Q e o b c C) (ar : am_mul Q e o a r R) (an : am_mul Q e o a n N) :
    ∃ i, IntrinsicSum Q A C i ∧ IntrinsicSum Q i R N := by
  obtain ⟨_,ea,bb,aa,_⟩ := scale
  have ra := ad_axis w aa
  have rb := ad_axis w bb
  obtain ⟨i,bA,_⟩ := am_total w rb A
  have ac := ad_right w (an_group w) ea am_one_left aa ba
  have ma := am_compose w bb ba bA
  exact ⟨i,ag_distrib w ac ba bc bA,ag_distrib w mr (aq_comm w ma ra) ar an⟩

/-- With H=h+a u and Z=b(z+c), the original step gives
    b x=n u+J and J=b H+Z u+ar u. This is an identity on that step. -/
theorem radius_step (w : rw_marked Q e o f M D P) (scale : RadiusScale Q e o a b c m)
    (zc : IntrinsicSum Q z c t) (bt : am_mul Q e o b t Z)
    (mr : IntrinsicSum Q m r n) (ar : am_mul Q e o a r R)
    (step : NormStep Q e o z n u h x j)
    (old : RadiusFlux Q e o a u h H) (next : RadiusFlux Q e o a x j J) :
    ∃ U X F G V Y, am_mul Q e o n u U ∧ am_mul Q e o b x X ∧ IntrinsicSum Q U J X ∧
      am_mul Q e o b H F ∧ am_mul Q e o Z u G ∧ am_mul Q e o R u V ∧
      IntrinsicSum Q F G Y ∧ IntrinsicSum Q Y V J := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨_,ea,bb,aa,_⟩ := id scale
  have ra := ad_axis w aa
  have rb := ad_axis w bb
  obtain ⟨l,U,zu,hj,nu,uj⟩ := step
  obtain ⟨p,au,hp⟩ := old
  obtain ⟨q,ax,jq⟩ := next
  obtain ⟨X,bx,_⟩ := am_total w rb x
  have uJ := az_rotate w uj jq (ad_right w group ea am_one_left ax bx)
  obtain ⟨A,ba,_⟩ := am_total w rb a
  obtain ⟨C,bc,_⟩ := am_total w rb c
  obtain ⟨N,an,_⟩ := am_total w ra n
  obtain ⟨i,ac,ir⟩ := radius_excess w scale mr ba bc ar an
  obtain ⟨L,bu,_⟩ := am_total w rb p
  obtain ⟨W,cu,_⟩ := am_total w (am_closed w bc (am_closed w aa ra)) u
  obtain ⟨V,ru,_⟩ := am_total w (am_closed w ar
    (az_diff_axis w (am_closed w bb rb) (ad_axis w nu) mr)) u
  obtain ⟨B,bh,_⟩ := am_total w rb h
  obtain ⟨F,bH,_⟩ := am_total w rb H
  obtain ⟨E,bl,_⟩ := am_total w rb l
  obtain ⟨G,Zu,_⟩ := am_total w (am_closed w bt
    (an_sum_axis w (ad_axis w zu) (am_closed w aa ra) zc)) u
  obtain ⟨T,bj,_⟩ := am_total w rb j
  obtain ⟨D',bz,_⟩ := am_total w rb z
  have ew := ad_right w group (ag_distrib w zc bz bc bt) (am_compose w bz zu bl) cu Zu
  obtain ⟨I,iu,_⟩ := am_total w (an_sum_axis w (am_closed w ba ra) (ad_axis w cu) ac) u
  have lw := ad_right w group ac (am_compose w ba au bu) cu iu
  obtain ⟨P',aU,_⟩ := am_total w ra U
  have iv := ad_right w group ir iu ru (am_compose w an nu aU)
  obtain ⟨K',aj,_⟩ := am_total w ra j
  have tp := defect_assoc w (ad_right w group ea am_one_left aj bj)
    (an_swap w (ag_distrib w uj aU aj ax)) jq
  obtain ⟨Y,ti⟩ := total T I
  have tj := defect_assoc w ti iv tp
  exact ⟨U,X,F,G,V,Y,nu,bx,uJ,bH,Zu,ru,raq_medial w (ag_distrib w hj bh bl bj) lw
    (ag_distrib w hp bh bu bH) ew ti,tj⟩

#print axioms RadiusFlux
#print axioms radius_flux
#print axioms radius_excess
#print axioms radius_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
