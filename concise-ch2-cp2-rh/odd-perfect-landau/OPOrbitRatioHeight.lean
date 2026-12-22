import OPOrbitSign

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

/-- The next power after C fits inside the divisor sum, hence below
    twice Y. Multiply Y ≤ C+gH by r, remove two copies of Y and
    cancel the remaining coefficient g. -/
theorem op_orbit_ratio_height {Y C H T A : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y l b)
    (rx : rpow_at Q e o r x b) (cd : Smaller Q e o c x) (pc : rpow_at Q e o r c C)
    (hH : rc_count Q e o H) (gh : am_mul Q e o g H T)
    (cy : IntrinsicSum Q C T s) (ys : Within Q e o Y s) (rh : am_mul Q e o r H A) :
    Within Q e o Y A := by
  have one := count_one w
  have hd := rc_succ one two
  have hY := (count_read_counts w scan.2).1
  have hC := op_period_power_count w hr.1 pc
  have hT := count_mul w hg hH gh
  have ng : ¬ SameRow Q g o := fun go' =>
    read_no_back w eg ⟨e,one,an_swap w ((rc_add_zero w go').mpr am_refl)⟩
  obtain ⟨i,ci⟩ := (an_group w).reversible.toProbeSum.total c e
  obtain ⟨a,_,rc⟩ := cd_mul w hr.1 hC
  have ab := op_cap_envelope_exp w hr.1 hr.2.1 (rpow_succ pc ci rc) rx (op_many_succ w cd ci)
  obtain ⟨v,_,dy⟩ := cd_mul w hd hY
  have dq := op_twice w one hq.2.1 ⟨q,hq.1,am_one_left⟩ hq.2.2.1 two
  obtain ⟨m,hm,_,bm⟩ := op_scan_ceiling w hq full scan one two dq am_one_left dy
  obtain ⟨p,_,ry⟩ := cd_mul w hr.1 hY
  obtain ⟨n,_,gy⟩ := cd_mul w hg hY
  obtain ⟨z,_,rt⟩ := cd_mul w hr.1 hT
  obtain ⟨t,_,rs⟩ := cd_mul w hr.1 (count_add w hC hT cy)
  obtain ⟨u,vz⟩ := (an_group w).reversible.toProbeSum.total v z
  have tu := (op_shift w (an_swap w (ag_distrib w cy rc rt rs)) (an_swap w vz)).mpr
    (within_trans w ab ⟨m,hm,bm⟩)
  have nz := (op_shift w (ad_right w (an_group w) dg dy gy ry) vz).mp
    (within_trans w (op_within_mul w hr.1 ys ry rs) tu)
  obtain ⟨k,_,rg⟩ := cd_mul w hr.1 hg
  have ga := az_exchange w rg (aq_comm w rg (cd_axis w hg)) gh rh rt
  exact op_limit_cancel w hg ng hY (count_mul w hr.1 hH rh) gy ga nz

#print axioms op_orbit_ratio_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
