import OPOrbitBound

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

/-- The same exponent a gives two incompatible comparisons.
    The repeated sum gives q^a ≤ z. The two modular returns
    give z ≤ 4^a. Thus the smaller base cannot exceed four. -/
theorem op_orbit_donor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n) (four : IntrinsicSum Q n e l)
    (hq : CountPrime Q e o q) (hz : CountPrime Q e o z) (hr : CountPrime Q e o r)
    (first : rpow_at Q e o q j x) (left : DivisorRead Q e o x h u)
    (ur : SameRow Q u r) (second : rpow_at Q e o z j y)
    (right : DivisorRead Q e o y i b) (ra : rpow_at Q e o r a b)
    (qz : Smaller Q e o q z) (rg : rpow_at Q e o r g p)
    (rp : IntrinsicSum Q r p c) (cm : CongruentCount Q e o z c m) :
    Within Q e o q l := by
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  apply (op_bound w hq.1 hl).resolve_right
  intro lq
  obtain ⟨s,je⟩ := (an_group w).reversible.toProbeSum.total j e
  have hs := op_exact_length w hq first left hr ur je
  have nj : ¬ SameRow Q j o := fun jo =>
    hs.2.2.1 (am_rev ((rc_add_zero w jo).mp (an_swap w je)))
  have hb := (count_read_counts w right.2).2.2
  have rb := op_donor_power_hit w hr ra hz second right nj (cd_self w hb)
  have na : ¬ SameRow Q a o := by
    intro ao
    have be := (rpow_zero_iff w (cd_axis w hr.1) ao).mp ra
    obtain ⟨t,ht,rt⟩ := cd_move w rb am_refl be
    exact hr.2.2.1 (factor_one w hr.1 ht rt).1
  have ne := (op_repeated_return w hq hz hr first left ur second right rb qz).2
  obtain ⟨v,hv,ve⟩ := (rc_cases hb).resolve_left (divisor_prefix_live w
    (count_read_counts w right.2).1 right.2 right.1).2
  obtain ⟨d,hd,zd,_⟩ := op_sum_predecessor w hz second right nj am_refl ve
  have be := residue_symm (residue_add_multiple w (count_one w) hz.1 hz.2.1 hd zd (an_swap w ve))
  obtain ⟨t,_,qa,_⟩ := rpow_total w (cd_axis w hq.1) (rpow_count ra)
  obtain ⟨f',_,la,_⟩ := rpow_total w (cd_axis w hl) (rpow_count ra)
  have tz := op_repeated_size w hq hz hr first left ur second right ra qa
  have low := (op_repeated_grow w hl hq lq la qa).2 na
  have high := op_orbit_bound w two three four hr.1 hr.2.1 hz rg rp cm na ra be la ne
  exact read_no_back w low (within_trans w tz high)

#print axioms op_orbit_donor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
