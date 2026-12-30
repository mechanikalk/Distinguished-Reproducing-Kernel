import AbcTriTest
import AbcTriSmall
import AbcTriViews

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

variable {H K R S : X}

/-- One of the three readings is available after multiplying R by
    a positive i ≤ S. Every representative of that product works. -/
theorem abc_tri_fit (w : rw_marked Q e o f M D P)
    (hit : AbcTriHit Q e o R k K j)
    (kl : IntrinsicSum Q k e l) (hR : rc_count Q e o R)
    (hH : rc_count Q e o H) (KH : Within Q e o K H)
    (hS : rc_count Q e o S) (SH : Within Q e o S H)
    (SS : am_mul Q e o S S z) (zS : am_mul Q e o z S u)
    (ul : rpow_at Q e o u l v) (Hk : rpow_at Q e o H k v) :
    rc_count Q e o K ∧ rc_count Q e o j ∧ Within Q e o j H ∧
    ∃ i, rc_count Q e o i ∧ (¬ SameRow Q i o) ∧ Within Q e o i S ∧
      ∀ t, am_mul Q e o R i t → AbcTriRead Q e o t K ∧ AbcSmooth Q e o t j := by
  obtain ⟨s,q,m,x,y,b,L,r,p,ht,hj,nj,hq,nq,Rq,sm,jj,xj,yq,kL,Kk,bL,rp⟩ := hit
  obtain ⟨hK,_,_,ns,_⟩ := abc_tri_data w ht
  obtain ⟨a,b',c,n,r',d,i,l',m',point,_,_,lift⟩ := ht
  obtain ⟨A,B,C,T,hA,hB,hC,AB,TC,views⟩ := abc_tri_views w point lift
  have hb := count_mul w (count_mul w (count_mul w hj hj jj) hj xj) hq yq
  have hu := count_mul w (count_mul w hS hS SS) hS zS
  have bl := rpow_move w bL am_refl ((an_group w).single kL kl) am_refl
  have bu := (abc_order w hu hb).resolve_left (fun ub =>
    read_no_back w rp (within_trans w (abc_power_mono w hK hH KH Kk Hk)
      (abc_power_mono w hu hb ub ul bl)))
  obtain ⟨a',t,ha,na,aS,ja,Ra,side⟩ :=
    abc_tri_small w hA hB hC AB TC ns hR hq nq Rq sm hj nj jj xj yq hS SS zS bu
  refine ⟨hK,hj,within_trans w (divisor_within w hj na ja) (within_trans w aS SH),
    a',ha,na,aS,?_⟩
  intro t' prod
  have tt := am_congr w Ra prod am_refl am_refl
  have at' : CountDvd Q e o a' t' := ⟨R,hR,aq_comm w prod (cd_axis w ha)⟩
  refine ⟨views t' ?_,hj,nj,fun _ _ pj => cd_trans w (cd_trans w pj ja) at'⟩
  rcases side with hit|hit|hit
  · exact .inl (cd_move w hit am_refl tt)
  · exact .inr (.inl (cd_move w hit am_refl tt))
  exact .inr (.inr (cd_move w hit am_refl tt))

#print axioms abc_tri_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
