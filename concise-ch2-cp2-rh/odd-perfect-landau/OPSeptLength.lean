import OPSeptLengthOrder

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

/-- The fourth power of seven in m leaves a cube in B after
    cancellation in 2m = 7B. Thus the length is divisible by 49. -/
theorem op_sept_length_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l s)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (om : ¬ CountDvd Q e o d m) (base : DivisorRead Q e o m c u)
    (sa : am_mul Q e o s a u) (sb : am_mul Q e o s b z) (mm : IntrinsicSum Q m m z)
    (ss : am_mul Q e o s s r) : CountDvd Q e o r j := by
  have one := count_one w
  have hd := rc_succ one two
  have hs := op_seven_prime w two three four seven
  obtain ⟨F,five⟩ := (an_group w).reversible.toProbeSum.total l e
  have hl := rc_succ (rc_succ hd three) four
  have sd := fixed_small_nonmultiple w hs.1 hs.2.1 hd (roc_live w one two)
    ⟨F,rc_succ hl five,roc_live w hl five,az_rotate w three (an_swap w five) seven⟩
  have hb := (count_read_counts w first.2).2.2
  have sm := (count_euclid w hs hd (count_mul w hy hy yy) ((ri_double w two).mpr mm)
    ⟨b,hb,sb⟩).resolve_left sd
  have os : ¬ CountDvd Q e o d s := fun ds => om (cd_trans w ds sm)
  have ry := op_sept_length_root w two three four seven hp pl pow base sa hy yy sm ss
  have hr := count_mul w hs.1 hs.1 ss
  obtain ⟨v,hv,sr⟩ := cd_mul w hs.1 hr
  obtain ⟨x,_,rr⟩ := cd_mul w hr hr
  have xm := op_pair_dvd w hr hy ry ry rr yy
  have vb := op_unscale w hs.2.1 hv (op_reassociate w ss sr rr) sb (cd_add w xm xm mm)
  exact op_sept_length_order w two hp pow first ke hs os sm base sa ss sr vb

/-- The length bound needed in the sevenfold growth comparison. -/
theorem op_sept_length {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (om : ¬ CountDvd Q e o d m) (base : DivisorRead Q e o m c u)
    (sa : am_mul Q e o S a u) (sb : am_mul Q e o S b z) (mm : IntrinsicSum Q m m z)
    (gg : am_mul Q e o F F g) : Within Q e o g j := by
  have hd := rc_succ (count_one w) two
  have hF := rc_succ (rc_succ (rc_succ hd three) four) five
  have hs := op_seven_prime w two three four seven
  obtain ⟨r,hr,ss⟩ := cd_mul w hs.1 hs.1
  have rj := op_sept_length_square w two three four seven hp pl pow first ke hy yy om base sa sb mm ss
  have fs : Within Q e o F S := ⟨d,hd,an_swap w (az_rotate w three (an_swap w five) seven)⟩
  exact within_trans w (op_mul_limits w hs.1 hF fs fs gg ss)
    (divisor_within w hr (roc_live w (rpow_count pow) ke) rj)

#print axioms op_sept_length_square
#print axioms op_sept_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
