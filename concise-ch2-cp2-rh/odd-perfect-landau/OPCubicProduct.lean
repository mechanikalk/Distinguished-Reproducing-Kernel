import OPCubicGap


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- The two copies of n read as pu·x. Hence the gap from
    2n to u·p³ is pu·y. Scaling that gap by H gives p·z,
    which is strictly below p³. -/
theorem op_cubic_product {A R C H : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : rc_count Q e o A) (hR : rc_count Q e o R)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (hH : rc_count Q e o H)
    (pm : am_mul Q e o p m n) (ar : am_mul Q e o A R m)
    (rr : IntrinsicSum Q R R g) (qu : am_mul Q e o q u g)
    (aq : am_mul Q e o A q x) (pp : am_mul Q e o p p a)
    (pa : am_mul Q e o p a b) (hy : rc_count Q e o y)
    (ny : ¬ SameRow Q y o) (xy : IntrinsicSum Q x y a)
    (hu' : am_mul Q e o H u C) (cy : am_mul Q e o C y z)
    (za : Smaller Q e o z a) :
    ∃ i j k l, IntrinsicSum Q n n i ∧ am_mul Q e o u b j ∧ rc_count Q e o k ∧
      (¬ SameRow Q k o) ∧ IntrinsicSum Q i k j ∧ am_mul Q e o H k l ∧ Smaller Q e o l b := by
  obtain ⟨t,ht,ag⟩ := cd_mul w hA (count_add w hR hR rr)
  obtain ⟨i,_,pt⟩ := cd_mul w hp.1 ht
  have nn := ag_distrib w (ag_distrib w rr ar ar ag) pm pm pt
  obtain ⟨v,hv,pu⟩ := cd_mul w hp.1 hu
  have ux := aq_comm w (am_compose w aq qu ag) (cd_axis w hu)
  have vx := am_compose w pu ux pt
  obtain ⟨j,_,ub⟩ := cd_mul w hu (count_mul w hp.1 (count_mul w hp.1 hp.1 pp) pa)
  have va := am_compose w (aq_comm w pu (cd_axis w hu)) pa ub
  obtain ⟨k,hk,vy⟩ := cd_mul w hv hy
  have nk := aq_live w vy (aq_live w pu hp.2.1 nu) ny
  obtain ⟨s,_,uy⟩ := cd_mul w hu hy
  have ps := op_reassociate w pu uy vy
  have hs := op_reassociate w hu' uy cy
  obtain ⟨l,_,pz⟩ := cd_mul w hp.1 (count_mul w (count_mul w hH hu hu') hy cy)
  obtain ⟨r,_,ph⟩ := cd_mul w hp.1 hH
  have hk' := az_exchange w ph (aq_comm w ph (cd_axis w hH)) hs ps pz
  exact ⟨i,j,k,l,nn,ub,hk,nk,ag_distrib w xy vx vy va,hk',
    op_growth_three_scale w hp.1 hp.2.1 za pz pa⟩

#print axioms op_cubic_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
