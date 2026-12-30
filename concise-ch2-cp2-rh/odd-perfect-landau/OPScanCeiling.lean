import OPImageCost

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

/-- A lower bound c+1 on the base gives c·σ(a) < (c+1)·a.
    The same extra multiple is compared on both sides. -/
theorem op_scan_ceiling (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hc : rc_count Q e o c) (ce : IntrinsicSum Q c e d) (dr : Within Q e o d r)
    (cb : am_mul Q e o c b x) (da : am_mul Q e o d a y) : Smaller Q e o x y := by
  have law := an_group w
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨s,hs,ds⟩ := dr
  obtain ⟨m,sc⟩ := law.reversible.toProbeSum.total s c
  have me := bezout_translate w ce sc (an_swap w ds)
  obtain ⟨i,_,sa⟩ := cd_mul w hs ha
  obtain ⟨j,_,sb⟩ := cd_mul w hs hb
  obtain ⟨z,_,ra⟩ := cd_mul w hr.1 ha
  obtain ⟨u,_,mb⟩ := cd_mul w (count_add w hs hc sc) hb
  have ue := op_geometric w hr pow power me ra mb
  have ij := op_within_mul w hs (op_sum_bound w power) sa sb
  have iy := ad_right w law (an_swap w ds) sa da ra
  have jx := ad_right w law sc sb cb mb
  obtain ⟨v,ix⟩ := law.reversible.toProbeSum.total i x
  apply (op_bound w (count_mul w (rc_succ hc ce) ha da) (count_mul w hc hb cb)).resolve_left
  intro yx
  exact read_no_back w ⟨e,count_one w,am_one_live w,ue⟩
    (within_trans w ((op_shift w iy ix).mpr yx)
      ((op_shift w (an_swap w ix) (an_swap w jx)).mpr ij))

/-- A doubled donor bound forces the exceptional prime below the
    complementary multiplier. -/
theorem op_donor_light (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (jv : am_mul Q e o j v u)
    (ac : IntrinsicSum Q a a c) (cu : Within Q e o c u) : Smaller Q e o p v := by
  obtain ⟨i,hi,ie⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have ni : ¬ SameRow Q i o := fun io =>
    hr.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  obtain ⟨l,hl,le⟩ := (rc_cases hi).resolve_left ni
  have dr : Within Q e o d r := ⟨l,hl,an_swap w (az_rotate w le two ie)⟩
  have bc := op_scan_ceiling w hr pow power (count_one w) two dr am_one_left ((ri_double w two).mpr ac)
  exact (op_bound w hv hp.1).resolve_left (fun vp => read_no_back w bc
    (within_trans w cu (op_within_mul w hj vp jv (aq_comm w pj (cd_axis w hj)))))

#print axioms op_scan_ceiling
#print axioms op_donor_light
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
