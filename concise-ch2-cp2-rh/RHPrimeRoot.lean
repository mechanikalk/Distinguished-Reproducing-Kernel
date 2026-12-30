import RHFirst
import RHNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p t r n d h : X}

/-- Multiplying the one-step equation by the mark gives the norm
    equation. Its reciprocal recovers the original equation. -/
theorem prime_step_iff (w : rw_marked Q e o f M D P)
    (pt : am_star Q e o p t) (pr : am_mul Q e o p r e)
    (pn : NormAt Q e o p n) (rd : am_mul Q e o r d h) :
    IntrinsicSum Q t h o ↔ IntrinsicSum Q n d o := by
  obtain ⟨u,pu,m⟩ := pn
  have mult := am_move w m am_refl (am_star_congr w pu pt am_refl) am_refl
  constructor
  · intro th
    obtain ⟨_,ph,_⟩ := am_total w (ad_axis w pr) h
    have eq := am_congr w (am_compose w pr rd ph) am_one_left am_refl am_refl
    exact ag_distrib w th mult (am_move w ph am_refl am_refl eq)
      (am_zero_right w (ad_axis w pr))
  intro nd
  obtain ⟨_,rn,_⟩ := am_total w (ad_axis w rd) n
  have eq := am_congr w (am_compose w (am_reverse w pr) mult rn) am_one_left am_refl am_refl
  exact ag_distrib w nd (am_move w rn am_refl am_refl eq) rd
    (am_zero_right w (ad_axis w rd))

/-- The one-step equation has a root for every invertible mark.
    Rotate a square root of the norm plus one to obtain z = −(n + 1),
    then recover the Casimir and the reciprocal displacement. -/
theorem prime_root (w : rw_marked Q e o f M D P)
    (pt : am_star Q e o p t) (pr : am_mul Q e o p r e)
    (pn : NormAt Q e o p n) :
    ∃ s c z d h, Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
      IntrinsicSum Q e z d ∧ am_mul Q e o r d h ∧
      IntrinsicSum Q t h o ∧ IntrinsicSum Q n d o := by
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  obtain ⟨a,pa,prod⟩ := pn
  obtain ⟨b,ne⟩ := plus n e
  have sq := ro_add w (rr_norm w pa prod) (ro_unit w).1 ne
  obtain ⟨z,bz,_⟩ := group.inverse b
  obtain ⟨s,y,x,rs,sy,diff,xx⟩ := first_square w sq bz
  obtain ⟨q,syq,_⟩ := am_total w rs y
  obtain ⟨u,neg,_⟩ := group.inverse q
  obtain ⟨v,twice⟩ := plus u u
  obtain ⟨c,four⟩ := plus v v
  obtain ⟨_,shift⟩ := plus c e
  have eq := am_congr w (shift_square w sy syq neg twice four shift diff) xx am_refl am_refl
  have cz := (ag_rows w am_refl am_refl eq).mp shift
  obtain ⟨d,ez⟩ := plus e z
  have nd := az_rotate w ne ez bz
  obtain ⟨h,rd,_⟩ := am_total w (ad_axis w (am_reverse w pr)) d
  exact ⟨s,c,z,d,h,⟨y,q,u,v,sy,syq,neg,twice,four⟩,cz,ez,rd,
    (prime_step_iff w pt pr ⟨a,pa,prod⟩ rd).mpr nd,nd⟩

#print axioms prime_step_iff
#print axioms prime_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
