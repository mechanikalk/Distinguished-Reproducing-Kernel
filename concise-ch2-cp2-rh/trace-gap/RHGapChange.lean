import RHGapRadius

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

/-- Relate the two real defects when r moves to s=r+x.
    If d=2s−1 and j=2r−1 then d=j+2x. -/
theorem gap_change (w : rw_marked Q e o f M D P)
    (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (rb : IntrinsicSum Q r b e) (bj : IntrinsicSum Q b j r)
    (rx : IntrinsicSum Q r x s) (xx : IntrinsicSum Q x x u) :
    IntrinsicSum Q j u d := by
  have group := an_group w
  have ax := az_difference w sa rb rx
  obtain ⟨v,xj⟩ := group.reversible.toProbeSum.total x j
  obtain ⟨z,vx⟩ := group.reversible.toProbeSum.total v x
  have az := az_rotate w (az_rotate w ax xj bj) vx rx
  exact (ag_rows w am_refl am_refl (group.cancel az ad am_refl)).mp
    (az_rotate w (an_swap w xj) xx vx)

/-- Near s, a sufficiently small squared real defect at r also makes
    the squared real defect at s small. Only the compact comparison
    measures the allowed movement. -/
theorem gap_continuity (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (dj : am_star Q e o d j) (dx : IntrinsicSum Q d j x) (xx : am_mul Q e o x x h)
    (pa : ro_positive Q e o A) :
    ∃ b, ro_positive Q e o b ∧
    ∀ r k u v y l n, Aligned Q e r → IntrinsicSum Q r k e → IntrinsicSum Q k u r →
      am_star Q e o u v → IntrinsicSum Q u v y → am_mul Q e o y y l →
      RadialGram Q e o true s r n → ro_less Q e o n b → ro_less Q e o l b → ro_less Q e o h A := by
  obtain ⟨B,pb,_,last⟩ := gap_radius w pa
  obtain ⟨C,pc,cb,middle⟩ := gap_radius w pb
  obtain ⟨b,small,bc,first⟩ := gap_radius w pc
  refine ⟨b,small,?_⟩
  intro r k u v y l n rr rk ku uv uy yy dist lt low
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨p,rp⟩ := group.reversible.onto r s
  have rp' := az_diff_axis w rr rs rp
  obtain ⟨_,ns⟩ := scalar_norm w rs
  obtain ⟨_,nr⟩ := scalar_norm w rr
  obtain ⟨_,⟨i,pi,pn⟩⟩ := scalar_norm w rp'
  have same := (residual_distance w ns nr rp ⟨i,pi,pn⟩).mp dist
  have np : NormAt Q e o p n := ⟨i,pi,am_move w pn am_refl am_refl (am_rev same)⟩
  obtain ⟨q,pp⟩ := total p p
  have uq := gap_change w sa ad rk ku rp pp
  obtain ⟨Q',⟨t,qt,nq⟩⟩ := scalar_norm w (an_sum_axis w rp' rp' pp)
  have qsmall := first p p q n n Q' pp np np ⟨t,qt,nq⟩ lt lt
  have rt := am_star_axis w (am_star_rev w qt)
  have nt : NormAt Q e o t Q' := ⟨q,am_star_rev w qt,aq_comm w nq rt⟩
  obtain ⟨m,qm⟩ := total q t
  obtain ⟨N,nm⟩ := scalar_norm w (an_sum_axis w (ad_axis w nq) rt qm)
  have msmall := middle q t m Q' Q' N qm ⟨t,qt,nq⟩ nt nm qsmall qsmall
  obtain ⟨_,vt⟩ := total v t
  have vj := (ag_rows w am_refl am_refl (am_star_congr w (ap_star_add w uv qt uq vt) dj am_refl)).mp vt
  have ym := raq_medial w uq vj uy qm dx
  have sy := ap_star_add w uv (am_star_rev w uv) uy (an_swap w uy)
  have sx := ap_star_add w dj (am_star_rev w dj) dx (an_swap w dx)
  exact last y m x l N h ym ⟨y,sy,yy⟩ nm ⟨x,sx,xx⟩ (cb l (bc l low)) msmall

#print axioms gap_change
#print axioms gap_continuity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
