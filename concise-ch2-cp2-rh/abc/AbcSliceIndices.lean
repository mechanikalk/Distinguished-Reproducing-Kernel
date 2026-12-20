import AbcOutputLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d f' k l N : X}

/-- At scale D' = 4N + 2, the positive multiple kD' contains two
    unit steps. Taking the first of these after v gives V + 1 = kD'. -/
theorem abc_slice_indices (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kl : IntrinsicSum Q k e l)
    (hN : rc_count Q e o N) (two : IntrinsicSum Q e e d) (four : IntrinsicSum Q d d f') :
    ∃ a D' m p v V, am_mul Q e o N f' a ∧ IntrinsicSum Q a d D' ∧
      am_mul Q e o l D' m ∧ am_mul Q e o k D' p ∧ IntrinsicSum Q v d p ∧
      IntrinsicSum Q v e V ∧ rc_count Q e o D' ∧ rc_count Q e o m ∧
      (¬ SameRow Q m o) ∧ rc_count Q e o v ∧ Within Q e o V p := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨a,ha,Nf⟩ := cd_mul w hN (count_add w hd hd four)
  obtain ⟨D',ad⟩ := plus a d
  have hD := count_add w ha hd ad
  have nD := abc_add_live w hd ha (roc_live w (count_one w) two) (an_swap w ad)
  obtain ⟨m,hm,lD⟩ := cd_mul w (rc_succ hk kl) hD
  obtain ⟨p,_,kD⟩ := cd_mul w hk hD
  have dD : Within Q e o d D' := ⟨a,ha,an_swap w ad⟩
  have Dp := divisor_within w hD (aq_live w kD nk nD)
    ⟨k,hk,aq_comm w kD (cd_axis w hD)⟩
  obtain ⟨v,hv,dv⟩ := within_trans w dD Dp
  obtain ⟨V,vV⟩ := plus v e
  have vd := an_swap w dv
  exact ⟨a,D',m,p,v,V,Nf,ad,lD,kD,vd,vV,hD,hm,aq_live w lD (roc_live w hk kl) nD,
    hv,e,count_one w,(rc_add_step w two vV).mp vd⟩

#print axioms abc_slice_indices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
