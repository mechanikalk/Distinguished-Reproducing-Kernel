import OPHexHalf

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

/-- The first nonunit prime in the unit class at four is
    at least five, so it cannot contain three. -/
theorem op_hex_lower {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hs : CountPrime Q e o s) (sl : CongruentCount Q e o l s e) :
    Within Q e o F s ∧ ¬ SameRow Q s t := by
  have one := count_one w
  have hd := rc_succ one two
  have hl := rc_succ (rc_succ hd three) four
  obtain ⟨j,hj,je⟩ := (rc_cases hs.1).resolve_left hs.2.1
  have nj : ¬ SameRow Q j o := fun jo => hs.2.2.1 (am_rev ((rc_add_zero w jo).mp (an_swap w je)))
  have lj := divisor_within w hl nj (residue_gap_dvd w hl hj (an_swap w je) (residue_symm sl))
  have fs := (op_shift w (an_swap w five) (an_swap w je)).mpr lj
  exact ⟨fs,fun st => read_no_back w ⟨d,hd,roc_live w one two,az_rotate w four two five⟩
    (within_trans w fs ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr st⟩)⟩

/-- If s is at least five and s^(i+1)+1 divides six, then s
    is five and its original exponent i+(i+1) is one. -/
theorem op_hex_five {F S : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (fe : IntrinsicSum Q F e S)
    (hs : CountPrime Q e o s) (fs : Within Q e o F s)
    (short : rpow_at Q e o s i x) (il : IntrinsicSum Q i e l) (ij : IntrinsicSum Q i l j)
    (sx : am_mul Q e o s x z) (ze : IntrinsicSum Q z e g) (gs : CountDvd Q e o g S) :
    SameRow Q s F ∧ SameRow Q j e := by
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hs short s).1 am_refl)
  have sz := divisor_within w hs.1 (aq_live w sx hs.2.1 nx) ⟨x,hx,sx⟩
  have hg := rc_succ (count_mul w hs.1 hx sx) ze
  have zf := (op_shift w (an_swap w ze) (an_swap w fe)).mp
    (divisor_within w hg (roc_live w hF fe) gs)
  have zs := count_bound_antisymm w (within_trans w zf fs) sz
  have xe := (am_cancel w hs.2.1 sx (am_one_right w (cd_axis w hs.1))).mpr zs
  have io : SameRow Q i o := by
    refine (hs_row_cases w i o).resolve_right ?_
    intro ni
    have hit := (multiplicity_support w hs ((multiplicity_power w hs short s).1 am_refl)).mpr ni
    obtain ⟨u,hu,su⟩ := cd_move w hit am_refl xe
    exact hs.2.2.1 (factor_one w hs.1 hu su).1
  exact ⟨count_bound_antisymm w (within_trans w sz zf) fs,
    am_trans (am_rev ((rc_add_zero w io).mp (an_swap w ij)))
      (am_rev ((rc_add_zero w io).mp (an_swap w il)))⟩

#print axioms op_hex_lower
#print axioms op_hex_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
