import OPScanCeiling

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

/-- If the single prime is no larger than the multiplier, the
    doubled cofactor exceeds its square. -/
theorem op_cycle_low (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (vp : Smaller Q e o p v) (pe : IntrinsicSum Q p e q)
    (qv : am_mul Q e o q v z) (pp : am_mul Q e o p p a) :
    Smaller Q e o a z := by
  obtain ⟨s,hs,_,ps⟩ := vp
  obtain ⟨u,_,pv⟩ := cd_mul w hp.1 hv
  have uv := ad_right w (an_group w) pe pv am_one_left qv
  exact (op_bound w (count_mul w (rc_succ hp.1 pe) hv qv)
    (count_mul w hp.1 hp.1 pp)).resolve_left (fun za =>
      read_no_back w (show Smaller Q e o u z from ⟨v,hv,nv,uv⟩)
        (within_trans w za (op_within_mul w hp.1 ⟨s,hs,ps⟩ pp pv)))

/-- For A < p the two equal halves give 2m=(p+1)A < p². -/
theorem op_cycle_high (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hp : CountPrime Q e o p) (ap : Smaller Q e o a p)
    (pe : IntrinsicSum Q p e q) (qa : am_mul Q e o q a z)
    (pp : am_mul Q e o p p b) : Smaller Q e o z b := by
  obtain ⟨i,hi,ni,ai⟩ := id ap
  have law := an_group w
  obtain ⟨u,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨v,_,pi⟩ := cd_mul w hp.1 hi
  have ua := ad_right w law pe pa am_one_left qa
  have uv := ag_distrib w ai pa pi pp
  have pv := divisor_within w hp.1 (aq_live w pi hp.2.1 ni) ⟨i,hi,pi⟩
  exact (op_bound w (count_mul w hp.1 hp.1 pp)
    (count_mul w (rc_succ hp.1 pe) ha qa)).resolve_left (fun bz =>
      read_no_back w ap (within_trans w pv ((op_shift w uv ua).mp bz)))

/-- Scale either strict comparison by the prime. -/
theorem op_cycle_cubes (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pm : am_mul Q e o p m n)
    (ap : am_mul Q e o a p b)
    (mm : IntrinsicSum Q m m z) (nn : IntrinsicSum Q n n s) :
    (Smaller Q e o a z → Smaller Q e o b s) ∧
      (Smaller Q e o z a → Smaller Q e o s b) := by
  have pa := aq_comm w ap (cd_axis w hp.1)
  obtain ⟨j,pz,_⟩ := am_total w (cd_axis w hp.1) z
  have ps := am_move w pz am_refl am_refl ((an_group w).single (ag_distrib w mm pm pm pz) nn)
  exact ⟨fun h => op_growth_three_scale w hp.1 hp.2.1 h pa ps,
    fun h => op_growth_three_scale w hp.1 hp.2.1 h ps pa⟩

#print axioms op_cycle_low
#print axioms op_cycle_high
#print axioms op_cycle_cubes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
