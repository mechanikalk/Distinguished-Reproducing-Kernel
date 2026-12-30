import OPOrbitRect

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


/-- If tm ≤ x and j+1 ≤ m, the t-th power of r is at most q.
    A larger base would dominate the scan already at exponent j,
    then exceed r^x by exponent m. -/
theorem op_orbit_compare {R : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q j a) (power : DivisorRead Q e o a i b)
    (rx : rpow_at Q e o r x b) (le : IntrinsicSum Q j e l)
    (lm : Within Q e o l m) (hm : rc_count Q e o m)
    (tm : am_mul Q e o t m z) (zx : Within Q e o z x)
    (ry : rpow_at Q e o r t R) : Within Q e o R q := by
  have hR := op_period_power_count w hr.1 ry
  refine (op_bound w hR hq.1).resolve_right ?_
  intro qr
  obtain ⟨g,hg,ge⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have big := op_limit_strict w (count_one w) hR ⟨g,hg,an_swap w ge⟩ qr
  obtain ⟨u,_,rj,_⟩ := rpow_total w (rpow_axis w ry) (rpow_count full)
  obtain ⟨v,_,rm,_⟩ := rpow_total w (rpow_axis w ry) hm
  have bu := (op_repeated_scan w hq full power).2 R u hR qr rj
  have vb := op_cap_envelope_exp w hr.1 hr.2.1 (op_iterated_power w ry rm tm) rx zx
  obtain ⟨n,hn,ln⟩ := lm
  obtain ⟨p,ne⟩ := (an_group w).reversible.toProbeSum.total n e
  have jm : Smaller Q e o j m := ⟨p,rc_succ hn ne,roc_live w hn ne,
    az_rotate w le (an_swap w ne) ln⟩
  exact read_no_back w (op_pow_rise w hR big rj rm jm) (within_trans w vb bu)

#print axioms op_orbit_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
