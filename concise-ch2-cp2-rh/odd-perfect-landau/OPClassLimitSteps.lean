import OPClassEleven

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

/-- Compare four times five, three times seven and twice
    eleven. Two more successors reach four times six, whose
    successor is the square of five. -/
theorem op_class_steps {F S I E T J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (eleven : IntrinsicSum Q S l I)
    (ts : am_mul Q e o t S x) (double : am_mul Q e o d I E)
    (lf : am_mul Q e o l F T) (ff : am_mul Q e o F F J) (ei : IntrinsicSum Q E e i) :
    IntrinsicSum Q T e x ∧ IntrinsicSum Q x e E ∧
      ∃ r, IntrinsicSum Q i e r ∧ CountDvd Q e o l r ∧ IntrinsicSum Q r e J := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have dd := op_four w two three four
  have td := az_rotate w four two five
  have fd := bezout_translate w ((ri_double w two).mp dd) td seven
  obtain ⟨b,ten⟩ := law.reversible.toProbeSum.total S t
  have twice := az_rotate w fd (an_swap w td) ten
  have be := bezout_translate w four ten eleven
  have db := op_reassociate w dd ((ri_double w two).mpr twice) lf
  have te := ag_distrib w be db (am_one_right w (cd_axis w hd)) double
  have xe := op_class_eleven_product w two three four seven eleven double ts
  obtain ⟨a,ta⟩ := law.reversible.toProbeSum.total T e
  have ax := rc_injective w (bezout_translate w two ta te) xe am_refl
  obtain ⟨q,six⟩ := law.reversible.toProbeSum.total t t
  have hq := count_add w ht ht six
  obtain ⟨r,_,lq⟩ := cd_mul w hl hq
  have fq := bezout_translate w three td six
  have tl := ag_distrib w fq lf (am_one_right w (cd_axis w hl)) lq
  have tf := ad_right w law five lf am_one_left ff
  have er := bezout_translate w ((ri_double w two).mp dd) te tl
  exact ⟨(ag_rows w am_refl am_refl ax).mp ta,xe,r,bezout_translate w two ei er,
    ⟨q,hq,lq⟩,bezout_translate w five tl tf⟩

/-- Twenty-three misses two and three. Every prime divisor
    reaches five, ruling out a split below its square. -/
theorem op_class_twenty_three {F S I E J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hs : rc_count Q e o S) (hi : rc_count Q e o I)
    (ts : am_mul Q e o t S x) (double : am_mul Q e o d I E)
    (ff : am_mul Q e o F F J) (xe : IntrinsicSum Q x e E) (ei : IntrinsicSum Q E e i)
    (ir : IntrinsicSum Q i e r) (rj : IntrinsicSum Q r e J) : CountPrime Q e o i := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have he := count_mul w hd hi double
  have oi := op_oct_successor w two ⟨I,hi,double⟩ ei
  have free : ¬ CountDvd Q e o t i := by
    intro ti
    exact fixed_small_nonmultiple w ht.1 ht.2.1 hd (roc_live w one two)
      ⟨e,one,am_one_live w,three⟩ (cd_diff w ht.1 hd ⟨S,hs,ts⟩ ti (az_rotate w xe two ei))
  have ne : ¬ SameRow Q i e := fun ie =>
    roc_live w (count_mul w ht.1 hs ts) xe
      (rc_injective w ei ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ie)
  refine op_low_prime w (rc_succ he ei) (roc_live w he ei) ne (rc_succ (rc_succ ht.1 four) five)
    ff ⟨d,hd,roc_live w one two,az_rotate w ir two rj⟩ ?_
  intro q hq qi
  have oq : ¬ CountDvd Q e o d q := fun dq => oi (cd_trans w dq qi)
  have fq := (op_odd_prime_gap w two three (az_rotate w four two five) hq oq).2.resolve_left
    (fun qt => free (cd_move w qi qt am_refl))
  exact ⟨fq,fq⟩

#print axioms op_class_steps
#print axioms op_class_twenty_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
