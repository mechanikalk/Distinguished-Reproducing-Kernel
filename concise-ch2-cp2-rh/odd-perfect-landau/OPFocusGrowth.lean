import OPFocusCount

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


/-- The pure divisor sum is bounded by the original multiplier.
    Once it has H distinct contributions we have r^H ≤ v.
    On the other side v ≤ Wp < (2W)A, where A = r^k. -/
theorem op_focus_growth {H W F J U C : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hW : rc_count Q e o W) (nw : ¬ SameRow Q W o) (wd : am_mul Q e o W d J)
    (wp : am_mul Q e o W p F) (vf : Within Q e o v F)
    (hp : CountPrime Q e o p) (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (nv : ¬ SameRow Q v o) (uv : CountDvd Q e o U v)
    (ru : rpow_at Q e o r y U) (scan : DivisorRead Q e o C c U)
    (rows : OPFocusRows Q e o d r C H) :
    ∀ z, rc_count Q e o z → IntrinsicSum Q z J g → Within Q e o g H → Smaller Q e o z k := by
  have one := count_one w
  have hd := rc_succ one two
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  have pb := divisor_within w hp.1 (divisor_prefix_live w ha power.2 power.1).2 ⟨j,hj,pj⟩
  have dr := op_twice w one hr.2.1 ⟨r,hr.1,am_one_left⟩ hr.2.2.1 two
  obtain ⟨s,hs,da⟩ := cd_mul w hd ha
  have ps := op_limit_strict w hp.1 hs pb (op_scan_ceiling w hr pow power one two dr am_one_left da)
  obtain ⟨t,_,ja⟩ := cd_mul w (count_mul w hW hd wd) ha
  have ft := op_growth_three_scale w hW nw ps wp (op_reassociate w wd da ja)
  have hu := op_period_power_count w hr.1 ru
  have uf := within_trans w (divisor_within w hu nv uv) vf
  intro z hz zj gh
  refine (op_bound w (rpow_count pow) hz).resolve_left fun kz => ?_
  have hJ := count_mul w hW hd wd
  obtain ⟨u,_,rj,_⟩ := rpow_total w (cd_axis w hr.1) hJ
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k J
  obtain ⟨x,_,ax⟩ := cd_mul w ha (op_period_power_count w hr.1 rj)
  have rx := (rpow_add_iff w pow rj kl).mpr ax
  have lg := op_limit_add w kz (show Within Q e o J J from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩) kl zj
  have ly := within_trans w lg (within_trans w gh (op_focus_count w hr ru scan rows))
  have xu := op_cap_envelope_exp w hr.1 hr.2.1 rx ru ly
  have er : Smaller Q e o e r := by
    obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
    exact ⟨l,hl,fun lo => hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le))),an_swap w le⟩
  have tx := op_within_mul w ha (op_pow_covers w hr.1 er rj) (aq_comm w ja (cd_axis w ha)) ax
  exact read_no_back w ft (within_trans w tx (within_trans w xu uf))

#print axioms op_focus_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
