import OPDecaBack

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

/-- A positive multiple z of a prime s at least five cannot have
    z+1 dividing ten. A divisor above five must be ten itself,
    making z the square of three. -/
theorem op_deca_back_ten {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (ten : IntrinsicSum Q F F S) (hs : CountPrime Q e o s) (fs : Within Q e o F s)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (sx : am_mul Q e o s x z) (ze : IntrinsicSum Q z e g) (gs : CountDvd Q e o g S) :
    False := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := count_prime_three w two three
  have hf := rc_succ (rc_succ ht.1 four) five
  have ns := aq_live w ((ri_double w two).mpr ten) nd (roc_live w (rc_succ ht.1 four) five)
  have hg := rc_succ (count_mul w hs.1 hx sx) ze
  have fz := within_trans w fs (divisor_within w hs.1 (aq_live w sx hs.2.1 nx) ⟨x,hx,sx⟩)
  have eq : SameRow Q S g := by
    refine (hs_row_cases w S g).resolve_right ?_
    intro diff
    obtain ⟨u,gg⟩ := (an_group w).reversible.toProbeSum.total g g
    have gf := op_limit_cancel w hd nd hg hf ((ri_double w two).mpr gg)
      ((ri_double w two).mpr ten) (op_twice w hg ns gs diff gg)
    exact read_no_back w ⟨e,count_one w,am_one_live w,ze⟩ (within_trans w gf fz)
  obtain ⟨N,_,tt⟩ := cd_mul w ht.1 ht.1
  have ne := (rc_add_step w five (op_deca_back_nine w two three four five tt)).mp ten
  have zn := rc_injective w ze ne (am_rev eq)
  have sn : CountDvd Q e o s N := ⟨x,hx,am_move w sx am_refl am_refl zn⟩
  have st := (count_euclid w hs ht.1 ht.1 tt sn).elim (fun hit => hit) (fun hit => hit)
  exact read_no_back w ⟨d,hd,nd,az_rotate w four two five⟩
    (within_trans w fs (divisor_within w hs.1 ht.2.1 st))

/-- An odd return for the exceptional block excludes multiplier ten.
    Its odd exponent is 2i+1, so the reading contains s^(i+1)+1.
    The odd return forces that divisor into ten. -/
theorem op_deca_impossible {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (ten : IntrinsicSum Q F F S) (pd : CountPrime Q e o d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (ps : ¬ CountDvd Q e o p S)
    (sa : am_mul Q e o S a u) (hs : CountPrime Q e o s)
    (fs : Within Q e o F s) (oj : ¬ CountDvd Q e o d j)
    (full : rpow_at Q e o s j y) (power : DivisorRead Q e o y h b)
    (bu : CountDvd Q e o b u) (back : OPFreePeriod Q e o d p y) : False := by
  have one := count_one w
  have hf := rc_succ (rc_succ (rc_succ pd.1 three) four) five
  have ed : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  obtain ⟨i,m,hi,di,me⟩ := (count_class_quotient w pd.1 pd.2.1 one ed).mp
    (op_odd w two (rpow_count full) oj)
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hs.1) hi
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hs short s).1 am_refl)
  obtain ⟨z,_,sx⟩ := cd_mul w hs.1 hx
  obtain ⟨n,il⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨g,ze⟩ := (an_group w).reversible.toProbeSum.total z e
  have ij := az_rotate w ((ri_double w two).mp di) il me
  have gs := op_hex_half w two pd hp odd pow (count_add w hf hf ten) ps sa hs oj full power bu
    back short il ij sx ze
  exact op_deca_back_ten w two three four five ten hs fs hx nx sx ze gs

#print axioms op_deca_back_ten
#print axioms op_deca_impossible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
