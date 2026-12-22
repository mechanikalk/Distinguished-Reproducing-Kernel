import AbcFirstGrowth
import AbcQuietDecide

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

/-- The length first determines p = 2^t and a width parameter m.
    Only then choose the starting index. Both choices of upper
    endpoint work with the very same final index. -/
theorem abc_first_tower (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : rc_count Q e o t) :
    ∃ p m, rc_count Q e o p ∧ (¬ SameRow Q p o) ∧ rpow_at Q e o d t p ∧
      rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
      ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
        ∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ AbcFirstGrowth Q e o d t k j p m ∧
          ∀ l, IntrinsicSum Q k e l → ∃ i, IntrinsicSum Q j e i ∧ am_mul Q e o p l i := by
  let G := fun s => ∃ p m, rc_count Q e o p ∧ (¬ SameRow Q p o) ∧ rpow_at Q e o d s p ∧
    rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
    ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
      ∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ AbcFirstGrowth Q e o d s k j p m ∧
        ∀ l, IntrinsicSum Q k e l → ∃ i, IntrinsicSum Q j e i ∧ am_mul Q e o p l i
  have he := count_one w
  have ne := am_one_live w
  have hd := rc_succ he two
  refine rc_induct ht G ?_ ?_
  · intro s so
    refine ⟨e,e,he,ne,rpow_null (cd_axis w hd) so am_refl,he,ne,?_⟩
    intro k hk nk
    refine ⟨k,hk,nk,⟨?_,?_⟩,fun l kl => ⟨l,kl,am_one_left⟩⟩
    · intro a b c u hit cu
      have start := hit
      obtain ⟨_,_,_,point,_⟩ := hit
      have hc := (abc_positive w point).1
      exact ⟨a,b,abc_layer_point_move w start (abc_power_count w hc cu)
        (rpow_unique w (rpow_one w (cd_axis w hc)) cu)⟩
    intro a b c z u v hit _ _ cu _
    obtain ⟨_,_,_,point,_⟩ := hit
    have hu := abc_power_count w (abc_positive w point).1 cu
    refine ⟨e,e,he,ne,?_,rpow_null (cd_axis w hu) so am_refl,abc_within_self w e,?_,
      fun _ base _ => base⟩
    · rintro i hi _ ⟨q,hq,iq⟩
      exact (factor_one w hi hq iq).1
    rintro _ _ _ p hp ⟨q,hq,pq⟩
    exact (hp.2.2.1 (factor_one w hp.1 hq pq).1).elim
  rintro i s hi ⟨p,m,hp,np,pow,hm,_,all⟩ is'
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,pp⟩ := plus p p
  obtain ⟨a,ha,dm⟩ := cd_mul w hd hm
  obtain ⟨h,hh,da⟩ := cd_mul w hd ha
  obtain ⟨n,hn⟩ := plus h e
  refine ⟨q,n,count_add w hp hp pp,abc_add_live w hp hp np pp,
    rpow_succ pow is' ((ri_double w two).mpr pp),rc_succ hh hn,roc_live w hh hn,?_⟩
  intro k hk _
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨K,lK⟩ := plus l k
  have hl := rc_succ hk kl
  obtain ⟨j,hj,nj,prev,degree⟩ :=
    all K (count_add w hl hk lK) (abc_add_live w hl hk (roc_live w hk kl) lK)
  refine ⟨j,hj,nj,abc_first_step w two hi is' kl lK hp pp hm dm da hn prev,?_⟩
  intro r kr
  obtain ⟨L,ll⟩ := plus l l
  obtain ⟨i,ji,pi⟩ := degree L (an_swap w (az_rotate w (an_swap w kl) (an_swap w lK) ll))
  have qi := am_compose w (aq_comm w ((ri_double w two).mpr pp) (cd_axis w hp))
    ((ri_double w two).mpr ll) pi
  exact ⟨i,ji,am_move w qi am_refl ((an_group w).single kl kr) am_refl⟩

#print axioms abc_first_tower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
