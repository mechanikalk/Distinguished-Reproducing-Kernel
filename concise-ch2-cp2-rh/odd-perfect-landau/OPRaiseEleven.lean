import OPRaiseMiss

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

/-- The next odd multiplier is the prime eleven, one step beyond
    twice the odd prime five. It lies below the fourth power of three. -/
theorem op_raise_eleven (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (tt : am_mul Q e o t t z) (zd : IntrinsicSum Q z d x) :
    ∃ E S W, CountPrime Q e o E ∧ CountPrime Q e o x ∧ IntrinsicSum Q l e E ∧
      IntrinsicSum Q E E S ∧ IntrinsicSum Q S e x ∧ rpow_at Q e o t l W ∧
      Smaller Q e o x W ∧ Within Q e o d l ∧ (¬ CountDvd Q e o d E) := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hz := count_mul w ht ht tt
  have dd := az_rotate w three two four
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨E,five⟩ := plus l e
  obtain ⟨a,six⟩ := plus t t
  obtain ⟨b,seven⟩ := plus t l
  have at' := ad_right w (an_group w) three ((ri_double w two).mpr six) am_one_left tt
  have bd := bezout_translate w (an_swap w three) (bezout_translate w four six seven) at'
  have eleven := az_rotate w bd dd zd
  obtain ⟨k,_,tl⟩ := cd_mul w ht hl
  obtain ⟨prime,xe⟩ := op_class_eleven_prime w two three four five seven eleven tl
  obtain ⟨_,S,_,_,_,ze,de,_,_⟩ := op_nine_scale w two three four
    (az_rotate w four two five) six seven tt zd
  obtain ⟨W,hW,zz⟩ := cd_mul w hz hz
  have sq := rpow_succ (rpow_one w (cd_axis w ht)) two tt
  have dt : Within Q e o d t := ⟨e,one,three⟩
  have lz := op_mul_limits w ht hd dt dt (op_four w two three four) tt
  have tz := within_trans w ⟨e,one,four⟩ lz
  have kw := op_mul_limits w hz hl tz lz tl zz
  have xw := (op_bound w hW prime.1).resolve_left fun wx =>
    read_no_back w ⟨e,one,am_one_live w,xe⟩ (within_trans w kw wx)
  refine ⟨E,S,W,op_five_prime w two three four five,prime,five,(ri_double w two).mp de,
    bezout_translate w two ze zd,rpow_add w sq sq dd zz,xw,⟨d,hd,dd⟩,?_⟩
  intro hit
  obtain ⟨u,hu,du⟩ := cd_diff w hd one ⟨d,hd,op_four w two three four⟩ hit five
  exact am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hu du).1)

#print axioms op_raise_eleven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
