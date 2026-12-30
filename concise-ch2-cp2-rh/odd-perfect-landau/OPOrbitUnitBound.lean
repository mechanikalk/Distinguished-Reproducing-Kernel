import OPOrbitUnitSign

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- For h=q−1 and k positive, cancellation in
    qY ≤ (h+q)h^k + 1 ≤ 2q h^k ≤ q·q h^k
    puts Y below q^(k+1). -/
theorem op_orbit_unit_bound {H U Y : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q j Y) (qy : am_mul Q e o q Y U)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (ht : IntrinsicSum Q h q t) (nk : ¬ SameRow Q k o)
    (hk : rpow_at Q e o h k H) (th : am_mul Q e o t H s)
    (se : IntrinsicSum Q s e z) (uz : Within Q e o U z) :
    Within Q e o j k := by
  have one := count_one w
  have hd := rc_succ one two
  have nh : ¬ SameRow Q h o := fun ho =>
    hq.2.2.1 (am_rev ((rc_add_zero w ho).mp (an_swap w he)))
  have low : Within Q e o d q := op_many_succ w ⟨h,hh,nh,an_swap w he⟩ two
  have hH := op_period_power_count w hh hk
  obtain ⟨i,hi,ie⟩ := (rc_cases hH).resolve_left (op_pow_live w nh hk)
  obtain ⟨a,ha,dq⟩ := cd_mul w hd hq.1
  obtain ⟨b,_,ah⟩ := cd_mul w ha hH
  have te := bezout_translate w he (an_swap w ht) ((ri_double w two).mp dq)
  have sh := ad_right w (an_group w) te th am_one_left ah
  have zb := (op_shift w se sh).mpr ⟨i,hi,an_swap w ie⟩
  obtain ⟨v,hv,qh⟩ := cd_mul w hq.1 hH
  obtain ⟨g,_,qv⟩ := cd_mul w hq.1 hv
  have dv := op_reassociate w dq qh ah
  have bg := op_within_mul w hv low (aq_comm w dv (cd_axis w hv)) (aq_comm w qv (cd_axis w hv))
  have yv := op_limit_cancel w hq.1 hq.2.1 (op_period_power_count w hq.1 full) hv qy qv
    (within_trans w uz (within_trans w zb bg))
  refine (op_bound w (rpow_count full) (rpow_count hk)).resolve_right ?_
  intro kj
  obtain ⟨u,_,qk,_⟩ := rpow_total w (cd_axis w hq.1) (rpow_count hk)
  obtain ⟨l,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨c,_,qu⟩ := cd_mul w hq.1 (op_period_power_count w hq.1 qk)
  have hu := (op_repeated_grow w hh hq ⟨e,one,am_one_live w,he⟩ hk qk).2 nk
  have vc := op_growth_three_scale w hq.1 hq.2.1 hu qh qu
  have cy := op_cap_envelope_exp w hq.1 hq.2.1 (rpow_succ qk ke qu) full (op_many_succ w kj ke)
  exact read_no_back w vc (within_trans w cy yv)

#print axioms op_orbit_unit_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
