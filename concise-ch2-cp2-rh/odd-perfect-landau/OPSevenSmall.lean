import OPSevenBack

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

/-- At j+1=2r the base three would put five in the
    odd reading of a power of three. Thus r reaches five
    and j reaches nine. -/
theorem op_seven_small {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e L) (five : IntrinsicSum Q t d F)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (jb : CountDvd Q e o j b)
    (le : IntrinsicSum Q l e r) (lr : IntrinsicSum Q l r j)
    (tt : am_mul Q e o t t n) : (¬ CountDvd Q e o r t) ∧ Within Q e o n j := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have lf := bezout_translate w two four five
  have hf := op_five_prime w two three four lf
  have diff : ¬ SameRow Q r t := by
    intro rt
    have ld := rc_injective w le three rt
    have jf := (an_group w).single ((ag_rows w rt ld am_refl).mp (an_swap w lr)) five
    have dk := (cd_decide w hd (rpow_count pow)).resolve_right
      (fun miss => ob ((op_power_parity w two hr odd pow power).mpr miss))
    obtain ⟨m,ke⟩ := (an_group w).reversible.toProbeSum.total k e
    have re := (op_five_hit w two three four lf hr hf pow power ke dk
      (cd_move w jb jf am_refl)).1
    have fd := residue_gap_dvd w hf.1 hd
      ((ag_rows w am_refl am_refl (am_rev rt)).mp (an_swap w three)) (residue_symm re)
    exact read_no_back w ⟨t,ht.1,ht.2.1,an_swap w five⟩
      (divisor_within w hf.1 (roc_live w one two) fd)
  have fr := (op_odd_prime_gap w two three five hr odd).2.resolve_left diff
  have Ll := (op_shift w (an_swap w lf) (an_swap w le)).mp fr
  obtain ⟨u,_,dt⟩ := cd_mul w hd ht.1
  have fu := bezout_translate w three five ((ri_double w two).mp dt)
  have fL := az_rotate w fu (an_swap w four) (ad_right w (an_group w) three dt am_one_left tt)
  obtain ⟨v,fv⟩ := (an_group w).reversible.toProbeSum.total F l
  exact ⟨op_distinct_free w ht hr (fun tr => diff (am_rev tr)),
    within_trans w ((op_shift w fL fv).mpr Ll)
      ((op_shift w (an_swap w fv) lr).mpr fr)⟩

#print axioms op_seven_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
