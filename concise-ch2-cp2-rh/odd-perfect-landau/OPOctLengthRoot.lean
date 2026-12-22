import OPOctLengthShort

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

/-- When the reading of the square is A or 3A, the full power of
    three contributes a divisor of A since its reading misses three. -/
theorem op_oct_length_scan (w : rw_marked Q e o f M D P)
    (ht : CountPrime Q e o t) (ha : rc_count Q e o a)
    (base : DivisorRead Q e o r c v) (va : am_mul Q e o t a v ∨ SameRow Q v a)
    (full : rpow_at Q e o t i z) (hx : rc_count Q e o x)
    (miss : ¬ CountDvd Q e o t x) (xx : am_mul Q e o x x u) (zu : am_mul Q e o z u r) :
    ∃ j b, DivisorRead Q e o z j b ∧ CountDvd Q e o b a := by
  obtain ⟨hz,nz⟩ := tally_input w ((multiplicity_power w ht full t).1 am_refl)
  have nu : ¬ SameRow Q u o := fun uo => base.1 ((am_zero w zu).mpr (.inr uo))
  obtain ⟨j,b,scan,_,hb,_⟩ := divisor_read_exists w hz nz
  obtain ⟨l,g,rest,_,hg,_⟩ := divisor_read_exists w (count_mul w hx hx xx) nu
  have free : ¬ CountDvd Q e o t u := fun tu => (count_euclid w ht hx hx xx tu).elim miss miss
  obtain ⟨tb,bg⟩ := op_chain_product w ht full free zu scan rest base
  have bv : CountDvd Q e o b v := ⟨g,hg,bg⟩
  exact ⟨j,b,scan,va.elim (fun ta => op_peel w ht ha ta hb tb bv)
    (fun eq => cd_move w bv am_refl eq)⟩

/-- The first three in the root forces a second. This puts nine
    into B and fixes the class of p, excluding the reading at 3⁴. -/
theorem op_oct_length_root {F N E L V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) (ke : IntrinsicSum Q k e L)
    (dk : CountDvd Q e o d k) (ol : ¬ CountDvd Q e o d L)
    (hs : CountPrime Q e o s) (os : ¬ CountDvd Q e o d s)
    (pick : SameRow Q s F ∨ IntrinsicSum Q s e E) (sb : CountDvd Q e o s b)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y r) (nr : CountDvd Q e o N r)
    (rest : DivisorRead Q e o r c v) (va : am_mul Q e o t a v ∨ SameRow Q v a)
    (rm : CountDvd Q e o r m) (nb : am_mul Q e o N b m) (tn : am_mul Q e o t N V) :
    CongruentCount Q e o t p e ∧ CountDvd Q e o V y := by
  have ht := count_prime_three w two three
  have hN := count_mul w ht.1 ht.1 tt
  have ha := (count_read_counts w first.2).1
  have sq := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  obtain ⟨x,hx,tx⟩ := op_gap_square_divisor w ht.1 ht.2.1 hy tt yy nr
  obtain ⟨u,_,xx⟩ := cd_mul w hx hx
  have nu := aq_quad w tx tx tt xx yy
  have hit : CountDvd Q e o t x := by
    apply (cd_decide w ht.1 hx).resolve_right
    intro miss
    obtain ⟨i,g,scan,ga⟩ := op_oct_length_scan w ht ha rest va sq hx miss xx nu
    exact op_oct_length_two w two three four five tt de hp pow first ke ol hs os pick sb scan ga
  obtain ⟨q,hq,tq⟩ := hit
  have nq := am_compose w tt tq tx
  obtain ⟨z,_,nn⟩ := cd_mul w hN hN
  have ny : CountDvd Q e o N y := ⟨q,hq,nq⟩
  have zm := cd_trans w (op_pair_dvd w hN hy ny ny nn yy) rm
  have nb' := op_unscale w (aq_live w tt ht.2.1 ht.2.1) hN nn nb zm
  have tb := cd_trans w (show CountDvd Q e o t N from ⟨t,ht.1,tt⟩) nb'
  have pe := (op_donor_three_class w two three hp pow first dk ke tb).1
  obtain ⟨j,hj,tj⟩ := (cd_decide w ht.1 hq).resolve_right (by
    intro miss
    obtain ⟨g,_,qq⟩ := cd_mul w hq hq
    have fourth := rpow_add w sq sq (az_rotate w three two four) nn
    obtain ⟨i,b',scan,ba⟩ := op_oct_length_scan w ht ha rest va fourth hq miss qq
      (aq_quad w nq nq nn qq yy)
    exact op_oct_length_four w two three four tt hp pe pow fourth scan ba)
  exact ⟨pe,j,hj,am_compose w (aq_comm w tn (cd_axis w hN)) tj nq⟩

#print axioms op_oct_length_scan
#print axioms op_oct_length_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
