import OPNonaFloor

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

/-- Compare 25 and 27 at the same row 24 = 4·6 = 8·3.
    The first adds one and the second adds three. -/
theorem op_nona_twenty_seven {F N V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (gg : am_mul Q e o F F g) (tt : am_mul Q e o t t N) (tn : am_mul Q e o t N V) :
    IntrinsicSum Q g d V := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  obtain ⟨i,hi,dt⟩ := cd_mul w hd ht
  obtain ⟨q,_,lf⟩ := cd_mul w hl hF
  obtain ⟨x,_,li⟩ := cd_mul w hl hi
  have six := (ri_double w two).mp dt
  have fi := bezout_translate w three (az_rotate w four two five) six
  have ql := ag_distrib w fi lf (am_one_right w (cd_axis w hl)) li
  have qf := ad_right w law five lf am_one_left gg
  have xe := bezout_translate w five ql qf
  obtain ⟨b,_,dl⟩ := cd_mul w hd hl
  have id' := raq_medial w four four six two ((ri_double w two).mp dl)
  have it := ad_right w law three dt am_one_left tt
  have be := bezout_translate w three id' it
  have bt := am_compose w (aq_comm w dl (cd_axis w hl)) dt li
  have xt := ad_right w law be bt am_one_left (aq_comm w tn (cd_axis w (count_mul w ht ht tt)))
  exact bezout_translate w (an_swap w three) xe xt

/-- The full cube of three divides the half-length since three
    misses the doubling factor. Thus the half-length reaches 25. -/
theorem op_nona_half {F N V L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (gg : am_mul Q e o F F g) (tt : am_mul Q e o t t N) (tn : am_mul Q e o t N V)
    (hJ : rc_count Q e o j) (nJ : ¬ SameRow Q j o)
    (jj : IntrinsicSum Q j j L) (vl : CountDvd Q e o V L) : Within Q e o g j := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hv := count_mul w ht.1 (count_mul w ht.1 ht.1 tt) tn
  have cube := rpow_succ (rpow_succ (rpow_one w (cd_axis w ht.1)) two tt) three tn
  have td : ¬ CountDvd Q e o t d := fixed_small_nonmultiple w ht.1 ht.2.1 hd
    (roc_live w one two) ⟨e,one,am_one_live w,three⟩
  have vj := op_power_cancel w ht cube hd hJ td ((ri_double w two).mpr jj) vl
  exact within_trans w ⟨d,hd,op_nona_twenty_seven w two three four five gg tt tn⟩
    (divisor_within w hv nJ vj)

#print axioms op_nona_twenty_seven
#print axioms op_nona_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
