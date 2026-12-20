import OPCorrection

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

/-- When the reading at q^j is r, the next power is 1+r(q−1).
    Taking its jth power gives the correction j(q−1) for the
    original endpoint at length j+1. -/
theorem op_correction_donor (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (scan : DivisorRead Q e o y h b) (br : SameRow Q b r)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e q)
    (je : IntrinsicSum Q j e k) (jl : am_mul Q e o j l u) :
    OPCorrection Q e o r t y k u := by
  have hj := rpow_count full
  have hk := rc_succ hj je
  have hy := (count_read_counts w scan.2).1
  obtain ⟨g,hg,rl⟩ := cd_mul w hr.1 hl
  have lb := am_move w (aq_comm w rl (cd_axis w hl)) am_refl (am_rev br) am_refl
  obtain ⟨n,hn,qy⟩ := cd_mul w hq.1 hy
  have eg := an_swap w (op_geometric w hq full scan le qy lb)
  obtain ⟨a,_,nj,_⟩ := rpow_total w (cd_axis w hn) hj
  obtain ⟨i,_,yk,_⟩ := rpow_total w (cd_axis w hy) hk
  obtain ⟨m,_,jk⟩ := cd_mul w hj hk
  have ia := rpow_congr w (op_iterated_power w full yk jk)
    (op_iterated_power w (rpow_succ full je qy) nj (aq_comm w jk (cd_axis w hk))) am_refl am_refl
  obtain ⟨v,_,gj⟩ := cd_mul w hg hj
  obtain ⟨c,ev⟩ := (an_group w).reversible.toProbeSum.total e v
  have ru := op_reassociate w rl (aq_comm w jl (cd_axis w hl)) gj
  exact ⟨count_mul w hj hl jl,a,v,c,rpow_move w yk am_refl am_refl ia,ru,ev,
    op_square_linear w hr rr hg ⟨l,hl,rl⟩ eg nj gj ev⟩

/-- A return to the unit contributes zero at its own exponent.
    The exponent still misses r. -/
theorem op_correction_period (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (_rr : am_mul Q e o r r t)
    (back : OPFreePeriod Q e o r t y) :
    ∃ k, (¬ CountDvd Q e o r k) ∧ OPCorrection Q e o r t y k o := by
  obtain ⟨k,a,free,yk,ae⟩ := back
  exact ⟨k,free,rc_null am_refl,a,o,e,yk,am_zero_right w (cd_axis w hr.1),
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2,ae⟩

#print axioms op_correction_donor
#print axioms op_correction_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
