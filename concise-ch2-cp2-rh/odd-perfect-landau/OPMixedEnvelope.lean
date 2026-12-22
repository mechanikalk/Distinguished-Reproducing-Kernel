import OPMixedBase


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


/-- The bound on q and the signed comparison at the common
    modulus give a bound on x using m alone. -/
theorem op_mixed_envelope {U Y B H W A F E J T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y l b)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (gr : Within Q e o g r)
    (rx : rpow_at Q e o r x B) (gb : am_mul Q e o g B b)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q) (gh : am_mul Q e o g h a)
    (pv : rpow_at Q e o a v H) (ur : Within Q e o U r)
    (lr : am_mul Q e o U r A) (ah : am_mul Q e o A H F) (yf : Within Q e o Y F)
    (pw : rpow_at Q e o r i W) (qw : Within Q e o q W)
    (hm : rc_count Q e o m) (vm : Within Q e o v m)
    (ie : IntrinsicSum Q i e E) (em : am_mul Q e o E m J)
    (tj : IntrinsicSum Q t J T) : Smaller Q e o x T := by
  have one := count_one w
  have hd := rc_succ one two
  have dr := op_twice w one hr.2.1 ⟨r,hr.1,am_one_left⟩ hr.2.2.1 two
  have dr' := op_twice w one hq.2.1 ⟨q,hq.1,am_one_left⟩ hq.2.2.1 two
  have hY := (count_read_counts w scan.2).1
  obtain ⟨N,hN,dy⟩ := cd_mul w hd hY
  have bn := op_scan_ceiling w hq full scan one two dr' am_one_left dy
  have nn := op_limit_strict w (op_period_power_count w hr.1 rx) hN
    (op_isolate_gap w hg ng (op_period_power_count w hr.1 rx) gb) bn
  obtain ⟨S,hS,rw⟩ := cd_mul w hr.1 (op_period_power_count w hr.1 pw)
  have as' := op_mul_limits w hr.1 hh gr (within_trans w ⟨e,one,he⟩ qw) gh rw
  obtain ⟨V,_,sv,_⟩ := rpow_total w (cd_axis w hS) (rpow_count pv)
  obtain ⟨L,_,sm,_⟩ := rpow_total w (cd_axis w hS) hm
  have hl := within_trans w (op_pow_base w (count_mul w hg hh gh) pv sv as')
    (op_cap_envelope_exp w hS (aq_live w rw hr.2.1 (op_pow_live w hr.2.1 pw)) sv sm vm)
  have rj := op_iterated_power w (rpow_succ pw ie rw) sm em
  obtain ⟨D',hD,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨C,hC,rd⟩ := cd_mul w hr.1 hD
  obtain ⟨G,_,dl⟩ := cd_mul w hD (op_period_power_count w hS sm)
  obtain ⟨Z,_,cl⟩ := cd_mul w hC (op_period_power_count w hS sm)
  have ad := op_within_mul w hr.1 ur (aq_comm w lr (cd_axis w hr.1)) rr
  have yg := within_trans w yf (op_mul_limits w hD (op_period_power_count w (count_mul w hg hh gh) pv)
    ad hl ah dl)
  have nz := op_mul_limits w hr.1 hY dr yg dy (op_reassociate w rd dl cl)
  have rt := rpow_succ (rpow_succ (rpow_one w (cd_axis w hr.1)) two rr) three rd
  have rz := (rpow_add_iff w rt rj tj).mpr cl
  exact (op_bound w (rpow_count rz) (rpow_count rx)).resolve_left fun tx =>
    read_no_back w nn (within_trans w nz (op_cap_envelope_exp w hr.1 hr.2.1 rz rx tx))

#print axioms op_mixed_envelope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
