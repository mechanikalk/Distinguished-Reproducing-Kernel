import OPOrbitStepSquare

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

/-- Take the next quotient after dividing x by k. The lower threshold
    v*k forces the quotient q to reach v. Hence (t+n)*m = (q+v)*m
    is at most (q+q)*m = k*q, while k*n already exceeds x. -/
theorem op_orbit_size (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : IntrinsicSum Q m m k) (kk : IntrinsicSum Q k k t)
    (te : IntrinsicSum Q t e v) (vk : am_mul Q e o v k a)
    (hx : rc_count Q e o x) (low : Within Q e o a x) :
    ∃ n y j z, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧ am_mul Q e o k n y ∧
      Smaller Q e o x y ∧ IntrinsicSum Q t n j ∧ am_mul Q e o j m z ∧ Within Q e o z x := by
  have hk := count_add w hm hm mm
  have nk : ¬ SameRow Q k o := fun ko => nm (ro_proper w (roc_nonnegative w hm)
    (roc_nonnegative w hm) ((ag_rows w am_refl am_refl ko).mp mm)).1
  have ht := count_add w hk hk kk
  have hv := rc_succ ht te
  obtain ⟨q,r,hq,hr,⟨b,hb,nb,rb⟩,u,kq,ur⟩ := residue_exists w hx hk nk
  obtain ⟨n,qe⟩ := (an_group w).reversible.toProbeSum.total q e
  have hn := rc_succ hq qe
  obtain ⟨y,_,kn⟩ := cd_mul w hk hn
  have uk := ag_distrib w qe kq (am_one_right w (cd_axis w hk)) kn
  have xy : Smaller Q e o x y := ⟨b,hb,nb,bezout_translate w rb ur uk⟩
  have vq := (op_bound w hv hq).resolve_right fun qv =>
    read_no_back w xy (within_trans w
      (op_within_mul w hk (op_many_succ w qv qe) kn (aq_comm w vk (cd_axis w hk))) low)
  obtain ⟨j,tn⟩ := (an_group w).reversible.toProbeSum.total t n
  obtain ⟨z,_,jm⟩ := cd_mul w (count_add w ht hn tn) hm
  obtain ⟨c,_,qm⟩ := cd_mul w hq hm
  obtain ⟨d,_,vm⟩ := cd_mul w hv hm
  have qv := an_swap w (bezout_translate w (an_swap w qe) te tn)
  have cd := ad_right w (an_group w) qv qm vm jm
  have cc := ag_distrib w mm qm qm (aq_comm w kq (cd_axis w hq))
  have dc := op_within_mul w hm vq (aq_comm w vm (cd_axis w hm)) (aq_comm w qm (cd_axis w hm))
  exact ⟨n,y,j,z,hn,roc_live w hq qe,kn,xy,tn,jm,
    within_trans w ((op_shift w cd cc).mpr dc) ⟨r,hr,ur⟩⟩

#print axioms op_orbit_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
