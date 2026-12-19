import HVReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h k l : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ρ : α → X}
variable {Y : (X × (α → X)) × (X × (α → X))}

/-- Against any valid test, opposite signs cancel the response and
    contribute the common position reading twice. -/
theorem hw_cancel (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (plus : HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)))
    (minus : HTEigen Q e o F R g ((e,φ),(l,ρ)) ((g,φ),(e,ρ)))
    (hg : IntrinsicSum Q h g o) (nh : ¬ SameRow Q h o) (ry : HTValid Q e Y)
    (p : HTPair Q e o F ((e,φ),(k,ρ)) Y a)
    (m : HTPair Q e o F ((e,φ),(l,ρ)) Y b)
    (base : HTPair Q e o F ((e,φ),(o,ρ)) Y c)
    (ab : IntrinsicSum Q a b d) : IntrinsicSum Q c c d := by
  obtain ⟨u,x,pu,px,ux⟩ := p
  obtain ⟨v,y,mv,my,vy⟩ := m
  obtain ⟨j,z,bj,bz,jz⟩ := base
  obtain ⟨rp,sp,_⟩ := ht_symmetric w idx plus.1
  obtain ⟨rm,sm,_⟩ := ht_symmetric w idx minus.1
  obtain ⟨r,out⟩ := ht_read_total (A:=(e,ρ)) (B:=Y.2) w idx am_unit ry.2
  let A := (o,φ)
  have test : HTValid Q e (A,Y.2) := ⟨am_null w,ry.2⟩
  have hx := plus.2.2 (A,Y.2) test x r
    ((ht_pad (A:=A) w idx rp am_refl (am_null w)).2 _ x px)
    ((ht_pad (A:=A) w idx sp am_refl (am_null w)).2 _ r out)
  have gy := minus.2.2 (A,Y.2) test y r
    ((ht_pad (A:=A) w idx rm am_refl (am_null w)).2 _ y my)
    ((ht_pad (A:=A) w idx sm am_refl (am_null w)).2 _ r out)
  have grp := an_group w
  obtain ⟨s,xy⟩ := grp.reversible.toProbeSum.total x y
  obtain ⟨_,hy,_⟩ := am_total w (ad_axis w hx) y
  obtain ⟨_,hs,_⟩ := am_total w (ad_axis w hx) s
  have zero := an_swap w (ad_right w grp hg hy gy am_zero_left)
  have so := (am_cancel w nh hs (am_zero_right w (ad_axis w hx))).mpr
    (grp.single (ag_distrib w xy hx hy hs) zero)
  obtain ⟨_,uv⟩ := grp.reversible.toProbeSum.total u v
  have td := (rc_add_zero w so).mp (raq_medial w ux vy uv xy ab)
  have jc := (rc_add_zero w (ht_read_zero w bz (.inl am_refl))).mp jz
  exact (ag_rows w (am_trans (ht_read_single w idx pu bj) jc)
    (am_trans (ht_read_single w idx mv bj) jc) td).mp uv

#print axioms hw_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
