import OPCapSmall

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

/-- A proper factor of the reading of a prime power fits inside the power.
    Its double fits inside the reading, which falls below twice the power. -/
theorem op_cap_base {Y W : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y h W)
    (hg : rc_count Q e o g) (ge : ¬ SameRow Q g e)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (gx : am_mul Q e o g x W) :
    Within Q e o x Y := by
  have one := count_one w
  have hd := rc_succ one two
  have hY := (count_read_counts w scan.2).1
  have nW := (divisor_prefix_live w hY scan.2 scan.1).2
  have xg := aq_comm w gx (cd_axis w hx)
  have wx : ¬ SameRow Q W x := fun eq =>
    ge ((am_cancel w nx xg (am_one_right w (cd_axis w hx))).mpr eq)
  obtain ⟨y,_,dx⟩ := cd_mul w hd hx
  obtain ⟨z,_,dy⟩ := cd_mul w hd hY
  have low := op_twice w hx nW ⟨g,hg,xg⟩ wx ((ri_double w two).mp dx)
  have dq := op_twice w one hq.2.1 ⟨q,hq.1,am_one_left⟩ hq.2.2.1 two
  obtain ⟨m,hm,_,wm⟩ := op_scan_ceiling w hq full scan one two dq am_one_left dy
  exact op_limit_cancel w hd (roc_live w one two) hx hY dx dy (within_trans w low ⟨m,hm,wm⟩)

/-- Removing a positive prime power leaves room for twice the remaining factor. -/
theorem op_cap_half {C D' Y : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pc : rpow_at Q e o p c C) (pd : rpow_at Q e o p r D')
    (nr : ¬ SameRow Q r o) (cd : am_mul Q e o C D' x) (xy : Within Q e o x Y)
    (cc : IntrinsicSum Q C C i) : Within Q e o i Y := by
  have hc := op_period_power_count w hp.1 pc
  have hd := op_period_power_count w hp.1 pd
  have nc := op_pow_live w hp.2.1 pc
  have nx := aq_live w cd nc (op_pow_live w hp.2.1 pd)
  refine within_trans w (op_twice w hc nx ⟨D',hd,cd⟩ ?_ cc) xy
  intro eq
  have de := (am_cancel w nc cd (am_one_right w (cd_axis w hc))).mpr eq
  have hit := (multiplicity_support w hp ((multiplicity_power w hp pd p).1 am_refl)).mpr nr
  obtain ⟨u,hu,pu⟩ := cd_move w hit am_refl de
  exact hp.2.2.1 (factor_one w hp.1 hu pu).1

#print axioms op_cap_base
#print axioms op_cap_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
