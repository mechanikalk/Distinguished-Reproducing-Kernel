import OPAheadDelay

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


/-- A multiplier missed by r can be cancelled modulo every power
    of r. Any common divisor is itself a power of r and must be one. -/
theorem op_tower_cancel (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k m)
    (ha : rc_count Q e o a) (ra : ¬ CountDvd Q e o r a)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ax : am_mul Q e o a x t) (ay : am_mul Q e o a y u)
    (tu : CongruentCount Q e o m t u) : CongruentCount Q e o m x y := by
  have hm := op_period_power_count w hr.1 pow
  have nm := op_pow_live w hr.2.1 pow
  have cop : CountCoprime Q e o a m := by
    intro c hc ca cm
    obtain ⟨g,rg⟩ := op_local_factor w hr pow hc cm
    rcases rc_cases (rpow_count rg) with go|⟨j,hj,je⟩
    · exact rpow_congr w rg (rpow_zero (cd_axis w hr.1)) am_refl go
    obtain ⟨v,_,rj,_⟩ := rpow_total w (cd_axis w hr.1) hj
    have rc : CountDvd Q e o r c :=
      ⟨v,op_period_power_count w hr.1 rj,(rpow_step w rj je).mp rg⟩
    exact (ra (cd_trans w rc ca)).elim
  obtain ⟨b,hb,g,ab,ge⟩ := count_inverse w ha hm nm cop
  have ba := aq_comm w ab (cd_axis w hb)
  have ht := count_mul w ha hx ax
  have hu := count_mul w ha hy ay
  obtain ⟨i,_,bt⟩ := cd_mul w hb ht
  obtain ⟨l,_,bu⟩ := cd_mul w hb hu
  have ix := residue_mul_right w hm nm ge hx (am_compose w ba ax bt) am_one_left
  have ly := residue_mul_right w hm nm ge hy (am_compose w ba ay bu) am_one_left
  have il := residue_mul_right w hm nm tu hb
    (aq_comm w bt (cd_axis w ht)) (aq_comm w bu (cd_axis w hu))
  exact residue_trans w hm (residue_symm ix) (residue_trans w hm il ly)

/-- If offsets agree modulo a power of r while multipliers differ
    there, the weight is divisible by the base prime. -/
theorem op_tower_line (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k m)
    (ha : rc_count Q e o a) (hz : rc_count Q e o z)
    (line : OPRootLine Q e o a z b v u) (bv : CongruentCount Q e o m b v)
    (diff : ¬ CongruentCount Q e o m a z) : CountDvd Q e o r u := by
  have hm := op_period_power_count w hr.1 pow
  have nm := op_pow_live w hr.2.1 pow
  obtain ⟨hu,c,d,h,au,zu,cb,dv⟩ := line
  have hc := count_mul w ha hu au
  have hd := count_mul w hz hu zu
  obtain ⟨t,cv⟩ := (an_group w).reversible.toProbeSum.total c v
  have th := residue_add_right w hm nm (residue_symm bv) hc (an_swap w cv) (an_swap w cb)
  have cd := op_residue_remove w hm nm hc hd cv dv th
  refine (cd_decide w hr.1 hu).resolve_right ?_
  intro ru
  exact diff (op_tower_cancel w hr pow hu ru ha hz (aq_comm w au (cd_axis w hu))
    (aq_comm w zu (cd_axis w hu)) cd)

#print axioms op_tower_cancel
#print axioms op_tower_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
