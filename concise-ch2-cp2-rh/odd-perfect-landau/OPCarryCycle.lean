import OPCarryParity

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

/-- One exact contribution suffices to exclude the cycle.
    There is no parity hypothesis on the second endpoint. -/
theorem op_carry_cycle (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x c u) (ua : SameRow Q u a)
    (pe : IntrinsicSum Q p e n) (xx : IntrinsicSum Q x x n) : False := by
  obtain ⟨q',_,rr⟩ := cd_mul w hr.1 hr.1
  have hx := (count_read_counts w second.2).1
  have xe := (op_cycle_once w two hr rd pow first hp bp hx pe xx rr).1
  have ha := (count_read_counts w first.2).1
  have dv := cd_move w (cd_self w ha) (am_rev ua) am_refl
  obtain ⟨q,j,y,i,v,hq,qx,tj,qj,left,vr⟩ :=
    op_cycle_donor w two hr rd pow first hp bp second ua pe xx
  obtain ⟨z,_,_,_,hz,zx,tz,qz,_⟩ :=
    op_length_repeat w two hr rd pow rr second dv xe hq qx tj qj left vr
  obtain ⟨j',s,m,h',v',c',d',t',zj',_,_,right,rest,_,vd⟩ := op_split_read w hz second
  have zj := rpow_move w zj' am_refl (tally_unique w (hit_weight w z) t' tz) am_refl
  have va : CountDvd Q e o v' a :=
    ⟨d',(count_read_counts w rest.2).2.2,am_move w vd am_refl am_refl ua⟩
  obtain ⟨i',ri⟩ := op_repeated_power w hr pow (count_read_counts w right.2).2.2 va
  obtain ⟨g,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨f',_,rg,_⟩ := rpow_total w (cd_axis w hr.1) (rc_succ (rpow_count pow) ke)
  obtain ⟨z',rf⟩ := (an_group w).reversible.toProbeSum.total r f'
  have zd := op_orbit_sum w two hr pow first ((ag_rows w bp am_refl am_refl).mpr pe)
    xx hz zx ke rg rf
  have dq := op_carry_donor w two three hq hz hr qj left vr zj right ri qz rg rf zd
  exact op_carry_parity w two hr rd pow first bp hx pe xx hq qx qj
    ((multiplicity_support w hq tj).mp qx) left vr dq

#print axioms op_carry_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
