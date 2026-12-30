import OPOrbitLess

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


/-- The rectangle cannot exceed the number of exponent rows
    at any positive return x. No minimality of x is required. -/
theorem op_orbit_limit {K N T R L W : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (hs : rc_count Q e o s) (es : Smaller Q e o e s) (rs : ¬ CountDvd Q e o r s)
    (rr : am_mul Q e o r r t) (st : Within Q e o s t)
    (rv : rpow_at Q e o r L v) (sv : CongruentCount Q e o q s v)
    (nx : ¬ SameRow Q x o) (rx : rpow_at Q e o r x y) (ye : CongruentCount Q e o q y e)
    (hk : rc_count Q e o K) (hn : rc_count Q e o N) (nn : ¬ SameRow Q N o)
    (kk : IntrinsicSum Q K K l) (ln : IntrinsicSum Q l N T)
    (rt : rpow_at Q e o r T R) (rq : Within Q e o R q)
    (kn : am_mul Q e o K N W) : Within Q e o W x := by
  refine (op_bound w (count_mul w hk hn kn) (rpow_count rx)).resolve_right fun xw => ?_
  obtain ⟨i,j,a,b,u,u',f',g,hi,ik,hj,jn,ha,ak,hb,bn,diff,li,uj,la,ub,fg⟩ :=
    op_orbit_rect w (rpow_count rv) hk hn nx (rpow_count rx) nn kn xw
  obtain ⟨A,B,z,c,si,rj,ab,rc,zc⟩ := op_orbit_entry w hr hq hs rv sv hi hj li uj
  obtain ⟨C,D',p,d,sa,rb,cd,rd,pd⟩ := op_orbit_entry w hr hq hs rv sv ha hb la ub
  have zq := op_orbit_less w hr hq hs rr st hk hn kk ln rt rq ik jn si rj ab
  have pq := op_orbit_less w hr hq hs rr st hk hn kk ln rt rq ak bn sa rb cd
  have zp := residue_trans w hq.1 zc (residue_trans w hq.1
    (op_orbit_reduce w hq hr.1 rx ye rc rd fg) (residue_symm pd))
  have hz := count_mul w (op_period_power_count w hs si) (op_period_power_count w hr.1 rj) ab
  have hp := count_mul w (op_period_power_count w hs sa) (op_period_power_count w hr.1 rb) cd
  exact diff (op_orbit_unique w hr hs es rs si rj sa rb ab cd
    (residue_small_eq w hq.1 hz hp zq pq zp))

#print axioms op_orbit_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
