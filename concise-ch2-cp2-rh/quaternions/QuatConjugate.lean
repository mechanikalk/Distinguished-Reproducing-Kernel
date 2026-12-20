import QuatProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b n m : X}

/-- Sum the two scalar norms using the recovered adjoint and addition. -/
def QuatNorm (Q : X → X → Prop) (e o a b n : X) : Prop :=
  ∃ p q, NormAt Q e o a p ∧ NormAt Q e o b q ∧ IntrinsicSum Q p q n

theorem quat_norm_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) : ∃ n, QuatNorm Q e o a b n := by
  obtain ⟨c,_,ac,_⟩ := am_star_total w ra
  obtain ⟨d,_,bd,_⟩ := am_star_total w rb
  obtain ⟨p,ap,_⟩ := am_total w ra c
  obtain ⟨q,bq,_⟩ := am_total w rb d
  obtain ⟨n,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨n,p,q,⟨c,ac,ap⟩,⟨d,bd,bq⟩,pq⟩

theorem quat_norm_unique (w : rw_marked Q e o f M D P)
    (p : QuatNorm Q e o a b n) (q : QuatNorm Q e o a b m) : SameRow Q n m := by
  obtain ⟨_,_,ha,hb,xy⟩ := p
  obtain ⟨_,_,ka,kb,uv⟩ := q
  exact (an_group w).single
    ((ag_rows w (norm_unique w ha ka) (norm_unique w hb kb) am_refl).mp xy) uv

theorem quat_norm_nonnegative (w : rw_marked Q e o f M D P)
    (p : QuatNorm Q e o a b n) : ro_real_square Q e o n := by
  obtain ⟨_,_,⟨_,ac,ax⟩,⟨_,bd,by'⟩,xy⟩ := p
  exact ro_add w (rr_norm w ac ax) (rr_norm w bd by') xy

theorem quat_norm_fixed (w : rw_marked Q e o f M D P)
    (p : QuatNorm Q e o a b n) : am_star Q e o n n :=
  ro_self w (quat_norm_nonnegative w p)

theorem quat_norm_zero (w : rw_marked Q e o f M D P)
    (p : QuatNorm Q e o a b n) : SameRow Q n o ↔ SameRow Q a o ∧ SameRow Q b o := by
  obtain ⟨x,y,ha,hb,xy⟩ := p
  have xa := norm_zero w ha
  have yb := norm_zero w hb
  constructor
  · intro no
    obtain ⟨_,ac,ax⟩ := ha
    obtain ⟨_,bd,by'⟩ := hb
    have z := ro_proper w (rr_norm w ac ax) (rr_norm w bd by')
      ((ag_rows w am_refl am_refl no).mp xy)
    exact ⟨xa.mp z.1,yb.mp z.2⟩
  rintro ⟨ao,bo⟩
  have g := an_group w
  exact g.single ((ag_rows w (xa.mpr ao) (yb.mpr bo) am_refl).mp xy)
    (g.reversible.toProbeSum.zero g.origin o).1

/-- The same pair (a*, -b) cancels the second coordinate in both
    orders of multiplication. Both first coordinates give the norm. -/
theorem quat_conjugate (w : rw_marked Q e o f M D P)
    (p : QuatNorm Q e o a b n) :
    ∃ c d, am_star Q e o a c ∧ IntrinsicSum Q b d o ∧
      QuatMul Q e o a b c d n o ∧ QuatMul Q e o c d a b n o := by
  obtain ⟨x,y,⟨c,ac,ax⟩,⟨g,bg,by'⟩,xy⟩ := p
  have law := an_group w
  have ra := am_star_axis w ac
  have rb := am_star_axis w bg
  have ca := am_star_rev w ac
  have rc := am_star_axis w ca
  obtain ⟨d,bd,_⟩ := law.inverse b
  have rd := az_diff_axis w rb (am_null w) bd
  obtain ⟨h,_,dh,_⟩ := am_star_total w rd
  obtain ⟨t,gt⟩ := law.reversible.toProbeSum.total g h
  have to' := am_star_congr w (ap_star_add w bg dh bd gt) am_star_zero am_refl
  have gh := (ag_rows w am_refl am_refl to').mp gt
  have sub : ∀ z, IntrinsicSum Q y z o → IntrinsicSum Q n z x :=
    fun _ yz => az_difference w (law.reversible.toProbeSum.zero law.origin n).1 (an_swap w xy) yz
  refine ⟨c,d,ac,bd,?_,?_⟩
  · obtain ⟨q,bh,_⟩ := am_total w rb h
    obtain ⟨r,ad,_⟩ := am_total w ra d
    obtain ⟨s,ab,_⟩ := am_total w ra b
    exact ⟨a,h,x,q,r,s,ca,dh,ax,bh,ad,aq_comm w ab rb,
      sub q (ag_distrib w gh by' bh (am_zero_right w rb)),
      an_swap w (ag_distrib w bd ab ad (am_zero_right w ra))⟩
  obtain ⟨q,dg,_⟩ := am_total w rd g
  obtain ⟨r,cb,_⟩ := am_total w rc b
  obtain ⟨s,cd,_⟩ := am_total w rc d
  exact ⟨c,g,x,q,r,s,ac,bg,aq_comm w ax rc,dg,cb,aq_comm w cd rd,
    sub q (ad_right w law bd by' dg am_zero_left),
    ag_distrib w bd cb cd (am_zero_right w rc)⟩

#print axioms QuatNorm
#print axioms quat_norm_total
#print axioms quat_norm_unique
#print axioms quat_norm_nonnegative
#print axioms quat_norm_fixed
#print axioms quat_norm_zero
#print axioms quat_conjugate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
