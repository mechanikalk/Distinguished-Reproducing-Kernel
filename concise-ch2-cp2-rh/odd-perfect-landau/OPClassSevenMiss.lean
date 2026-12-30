import OPClassSevenSource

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

/-- A square return to one would make x read two and the factor read three. -/
theorem op_class_seven_miss {S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (hp : CountPrime Q e o p) (free : ¬ CountDvd Q e o S p)
    (pow : rpow_at Q e o p h x) (sq : am_mul Q e o x x g)
    (hc : rc_count Q e o c) (same : ∀ y, IntrinsicSum Q g e y → IntrinsicSum Q c x y)
    (sc : CountDvd Q e o S c) :
    (¬ CountDvd Q e o t h) ∧ ∀ u, IntrinsicSum Q p e u → ¬ CountDvd Q e o S u := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  have miss : ¬ CongruentCount Q e o S g e := by
    intro unit
    obtain ⟨y,ge⟩ := plus g e
    obtain ⟨i,hi,si⟩ := sc
    have cx := same y ge
    have xy := residue_add_multiple w (op_period_power_count w hp.1 pow) hs.1 hs.2.1 hi si (an_swap w cx)
    have xd := residue_trans w hs.1 xy (residue_add_right w hs.1 hs.2.1 unit one ge two)
    have gl := residue_mul w hs.1 hs.2.1 xd xd sq (op_four w two three four)
    obtain ⟨z,five⟩ := plus l e
    obtain ⟨v,cv⟩ := plus c d
    have yv := residue_add_right w hs.1 hs.2.1 xd hc (an_swap w cx) (an_swap w cv)
    have yz := residue_add_right w hs.1 hs.2.1 gl one ge five
    have ct := op_residue_remove w hs.1 hs.2.1 hc ht.1 cv (az_rotate w four two five)
      (residue_trans w hs.1 (residue_symm yv) yz)
    exact read_no_back w ⟨l,rc_succ ht.1 four,roc_live w ht.1 four,seven⟩
      (divisor_within w hs.1 ht.2.1 (residue_dvd_transport w hs.1 ct ⟨i,hi,si⟩))
  constructor
  · intro th
    obtain ⟨i,hi,dt⟩ := cd_mul w hd ht.1
    obtain ⟨j,_,dh⟩ := cd_mul w hd (rpow_count pow)
    obtain ⟨v,_,pv,_⟩ := rpow_total w (cd_axis w hp.1) hi
    have ie := bezout_translate w four ((ri_double w two).mp dt) seven
    have ij := op_pair_dvd w ht.1 (rpow_count pow) (cd_self w hd) th dt dh
    exact miss (op_multiple_return w hp.1 hs.1 hs.2.1 pv
      (rpow_add w pow pow ((ri_double w two).mp dh) sq) ij (op_prime_return w hs ie hp.1 free pv))
  intro u pe su
  obtain ⟨a,_,pp⟩ := cd_mul w hp.1 hp.1
  exact miss (op_unit_power w hs (op_negate_mul w hs hp.1 hp.1 pe pe su su pp)
    ((rpow_product w pp pow pow).mpr sq))

/-- The reading at nine is 3·4+1. Its successor is twice seven. -/
theorem op_class_seven_thirteen {S N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (tt : am_mul Q e o t t N) (scan : DivisorRead Q e o N i x)
    (xe : IntrinsicSum Q x e u) : CountDvd Q e o S u := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  obtain ⟨q,v,tq,tv,ve⟩ := op_square_terms w two ht (rpow_succ (rpow_one w (cd_axis w ht.1)) two tt) scan am_refl
  have tl := am_move w tv am_refl ((an_group w).single tq four) am_refl
  obtain ⟨j,_,td⟩ := cd_mul w ht.1 hd
  have six := (ri_double w two).mp (aq_comm w td (cd_axis w hd))
  have je := bezout_translate w four six seven
  have jj := ag_distrib w ((ri_double w two).mp (op_four w two three four)) td td tl
  exact cd_add w (cd_self w hs.1) (cd_self w hs.1) (raq_medial w jj two je je (az_rotate w ve two xe))

#print axioms op_class_seven_miss
#print axioms op_class_seven_thirteen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
