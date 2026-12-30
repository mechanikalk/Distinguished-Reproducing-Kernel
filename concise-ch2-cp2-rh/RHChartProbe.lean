import RHPlaneJacobian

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Evaluation against a second point with the sign of the chosen face. -/
def SignedProbe (Q : X → X → Prop) (e o : X) (sign : Bool) (y x a : X) :=
  ∃ i, ap_value Q e o x y i ∧ hs_sign Q o sign i a

theorem signed_total (w : rw_marked Q e o f M D P) (sign : Bool) (y x : X) :
    ∃ a, SignedProbe Q e o sign y x a := by
  obtain ⟨i,r,_⟩ := ap_total w x y
  obtain ⟨a,s⟩ := hs_sign_total w sign i
  exact ⟨a,i,r,s⟩

theorem signed_axis (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) : Aligned Q e a := by
  obtain ⟨_,r,s⟩ := h
  exact hs_sign_axis w r.1 s

theorem signed_unique (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) (k : SignedProbe Q e o sign y x b) : SameRow Q a b := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,r',s'⟩ := k
  exact hs_sign_unique w s s' (ap_unique w r r')

theorem signed_scale (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) (ux : am_mul Q e o u x z)
    (ua : am_mul Q e o u a c) : SignedProbe Q e o sign y z c := by
  obtain ⟨i,r,s⟩ := h
  obtain ⟨j,ui,_⟩ := am_total w (ad_axis w ux) i
  exact ⟨j,ap_linear w r ux ui,hs_sign_scale w s ui ua⟩

theorem signed_sum (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) (k : SignedProbe Q e o sign y z b)
    (xz : IntrinsicSum Q x z u) (ab : IntrinsicSum Q a b c) : SignedProbe Q e o sign y u c := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,r',s'⟩ := k
  obtain ⟨i,jm,ic⟩ := hp_sign_sum w (hs_reverse_sign w s) (hs_reverse_sign w s') ab
  exact ⟨i,ap_add w r r' xz jm,ic⟩

theorem signed_base (w : rw_marked Q e o f M D P)
    (dxy : hs_pair Q e o sign e x e y d) (p : SignedProbe Q e o sign y x a) :
    IntrinsicSum Q e a d := by
  obtain ⟨i,b,xi,ib,eb⟩ := (hs_affine w).mp dxy
  exact (ag_rows w am_refl (signed_unique w (show SignedProbe Q e o sign y x b from ⟨i,xi,ib⟩) p)
    am_refl).mp eb

/-- I + x φ, where φ is the signed evaluation against y. -/
def Tilt (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ∃ a b, SignedProbe Q e o sign y u a ∧ am_mul Q e o a x b ∧ IntrinsicSum Q u b v

theorem tilt_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y u : X) :
    ∃ v, Tilt Q e o sign x y u v := by
  obtain ⟨a,pa⟩ := signed_total w sign y u
  obtain ⟨b,ax,_⟩ := am_total w (signed_axis w pa) x
  obtain ⟨v,ub⟩ := (an_group w).reversible.toProbeSum.total u b
  exact ⟨v,a,b,pa,ax,ub⟩

theorem tilt_unique (w : rw_marked Q e o f M D P)
    (h : Tilt Q e o sign x y u v) (k : Tilt Q e o sign x y u z) : SameRow Q v z := by
  obtain ⟨_,_,p,b,c⟩ := h
  obtain ⟨_,_,p',b',c'⟩ := k
  exact (an_group w).single ((ag_rows w am_refl (am_congr w b b' (signed_unique w p p') am_refl)
    am_refl).mp c) c'

theorem tilt_scale (w : rw_marked Q e o f M D P)
    (h : Tilt Q e o sign x y u v) (au : am_mul Q e o a u p) (av : am_mul Q e o a v q) :
    Tilt Q e o sign x y p q := by
  obtain ⟨b,c,pb,bx,uc⟩ := h
  obtain ⟨i,ab,_⟩ := am_total w (ad_axis w au) b
  obtain ⟨j,ac,_⟩ := am_total w (ad_axis w au) c
  exact ⟨i,j,signed_scale w pb au ab,am_compose w ab bx ac,ag_distrib w uc au ac av⟩

theorem tilt_sum (w : rw_marked Q e o f M D P)
    (h : Tilt Q e o sign x y u v) (k : Tilt Q e o sign x y p q)
    (up : IntrinsicSum Q u p a) (vq : IntrinsicSum Q v q b) :
    Tilt Q e o sign x y a b := by
  obtain ⟨c,i,pc,cx,ui⟩ := h
  obtain ⟨d,j,pd,dx,pj⟩ := k
  obtain ⟨r,rr,cd,_⟩ := ah_sum w (ad_axis w cx) (ad_axis w dx)
  obtain ⟨s,rx,_⟩ := am_total w rr x
  exact ⟨r,s,signed_sum w pc pd up cd,rx,raq_medial w ui pj up
    (ad_right w (an_group w) cd cx dx rx) vq⟩

theorem tilt_linear (w : rw_marked Q e o f M D P)
    (s : FrameSum Q e o e f a b p)
    (eu : Tilt Q e o sign x y e u) (fv : Tilt Q e o sign x y f v)
    (pq : Tilt Q e o sign x y p q) : FrameSum Q e o u v a b q := by
  obtain ⟨i,j,ai,bj,ij⟩ := s
  obtain ⟨k,ak,_⟩ := am_total w (ad_axis w ai) u
  obtain ⟨l,bl,_⟩ := am_total w (ad_axis w bj) v
  obtain ⟨z,kl⟩ := (an_group w).reversible.toProbeSum.total k l
  have t := tilt_sum w (tilt_scale w eu ai ak) (tilt_scale w fv bj bl) ij kl
  exact ⟨k,l,ak,bl,(ag_rows w am_refl am_refl (tilt_unique w t pq)).mp kl⟩

#print axioms SignedProbe
#print axioms signed_total
#print axioms signed_axis
#print axioms signed_unique
#print axioms signed_scale
#print axioms signed_sum
#print axioms signed_base
#print axioms Tilt
#print axioms tilt_total
#print axioms tilt_unique
#print axioms tilt_scale
#print axioms tilt_sum
#print axioms tilt_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
