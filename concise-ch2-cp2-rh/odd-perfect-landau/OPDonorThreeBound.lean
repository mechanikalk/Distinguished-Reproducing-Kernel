import OPGrowthThree

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If (1+y)^n = 1+yb with y and n positive, then b ≤ n forces
    n = 1. At the preceding index k, the quotient s is at least k.
    The last step adds the whole previous power to s. -/
theorem op_donor_three_bound (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (py : CountDvd Q e o p y) (ey : IntrinsicSum Q e y x)
    (pow : rpow_at Q e o x n v) (nn : ¬ SameRow Q n o)
    (yb : am_mul Q e o y b a) (ea : IntrinsicSum Q e a v)
    (bn : Within Q e o b n) : SameRow Q n e := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨k,hk,kn⟩ := (rc_cases (rpow_count pow)).resolve_left nn
  obtain ⟨r,_,xr,_⟩ := rpow_total w pow.1 hk
  have step := (rpow_step w xr kn).mp pow
  obtain ⟨g,h,s,l,_,_,_,hg,yg,kh,ys,el,_⟩ := op_return_triangle w hp hy py ey xr
  have hh := count_mul w hy hg yg
  have hs := count_add w hk hh kh
  have hl := count_mul w hy hs ys
  have hr := count_add w (count_one w) hl el
  obtain ⟨u,sr⟩ := plus s r
  obtain ⟨m,_,yu⟩ := cd_mul w hy (count_add w hs hr sr)
  obtain ⟨j,_,yr⟩ := cd_mul w hy hr
  have em := az_rotate w el (ag_distrib w sr ys yr yu) (ad_right w law ey am_one_left yr step)
  have ub := (am_cancel w ny yu yb).mpr (law.cancel em ea am_refl)
  have sb := (ag_rows w am_refl am_refl ub).mp sr
  obtain ⟨q,se⟩ := plus s e
  have nq := (op_shift w (an_swap w kn) (an_swap w se)).mpr ⟨h,hh,kh⟩
  have re := count_bound_antisymm w ((op_shift w sb se).mp (within_trans w bn nq)) ⟨l,hl,el⟩
  have lo := law.cancel ((ag_rows w am_refl am_refl re).mp el)
    (law.reversible.toProbeSum.zero (ra_origin w) e).2 am_refl
  have so := ((am_zero w ys).mp lo).resolve_left ny
  have ko := (ro_proper w (roc_nonnegative w hk) (roc_nonnegative w hh)
    ((ag_rows w am_refl am_refl so).mp kh)).1
  exact am_rev ((rc_add_zero w ko).mp (an_swap w kn))

/-- When the multiplier b is a power of the odd prime p, the
    return test forces b to divide n. The size comparison then
    rules out every positive return index other than one. -/
theorem op_donor_three_return (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pk : rpow_at Q e o p k b) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (pt : CountDvd Q e o p t) (hu : rc_count Q e o u) (free : ¬ CountDvd Q e o p u)
    (tu : am_mul Q e o t u y) (ey : IntrinsicSum Q e y x)
    (tb : am_mul Q e o t b a) (pow : rpow_at Q e o x n v) (nn : ¬ SameRow Q n o)
    (ua : am_mul Q e o u a z) (ez : IntrinsicSum Q e z v) : SameRow Q n e := by
  obtain ⟨hb,nb⟩ := tally_input w ((multiplicity_power w hp pk p).1 am_refl)
  have ha := count_mul w ht hb tb
  have na := aq_live w tb nt nb
  have ve := residue_symm (residue_add_multiple w (count_one w) ha na hu
    (aq_comm w ua (cd_axis w ha)) ez)
  have bn := op_return_order w two hp odd pk ht nt pt hu free tu ey tb pow ve
  have hy := count_mul w ht hu tu
  have ny := aq_live w tu nt (fun uo => free (cd_zero w hp.1 uo))
  exact op_donor_three_bound w hp hy ny (cd_trans w pt ⟨u,hu,tu⟩) ey pow nn
    (am_compose w (aq_comm w tu (cd_axis w hu)) tb ua) ez (divisor_within w hb nn bn)

#print axioms op_donor_three_bound
#print axioms op_donor_three_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
