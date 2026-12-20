import OPLowPrime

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

/-- From C(3) = 13 and C(13) = 3·61 recover the two primes
    thirteen and sixty-one. The same comparisons order them
    above seven in the unit class modulo three. -/
theorem op_low_values (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l r)
    (six : IntrinsicSum Q t t i) (twelve : IntrinsicSum Q i i j) (thirteen : IntrinsicSum Q j e m)
    (ten : IntrinsicSum Q r t k) (sixty : am_mul Q e o i k a) (step : IntrinsicSum Q a e b)
    (tj : am_mul Q e o t l j)
    (mb : ∃ x y z, IntrinsicSum Q m e x ∧ IntrinsicSum Q r r x ∧ am_mul Q e o m x y ∧
      IntrinsicSum Q y e z ∧ am_mul Q e o t b z) :
    CountPrime Q e o m ∧ CountPrime Q e o b ∧ CongruentCount Q e o t r e ∧
      CongruentCount Q e o t m e ∧ CongruentCount Q e o t b e ∧
      Smaller Q e o r m ∧ Smaller Q e o m b := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hr := op_seven_prime w two three four seven
  have hi := count_add w ht.1 ht.1 six
  have hj := count_add w hi hi twelve
  have hm := rc_succ hj thirteen
  have hk := count_add w hr.1 ht.1 ten
  have hb := rc_succ (count_mul w hi hk sixty) step
  have ir := bezout_translate w four six seven
  have ni : ¬ SameRow Q i o := fun io => hr.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ir)))
  have rm : Smaller Q e o r m := ⟨i,hi,ni,an_swap w (az_rotate w twelve ir thirteen)⟩
  have unit : ∀ x y, CountDvd Q e o t x → IntrinsicSum Q x e y → CongruentCount Q e o t y e := by
    rintro x y ⟨u,hu,tu⟩ xe
    exact residue_symm (residue_add_multiple w one ht.1 ht.2.1 hu tu (an_swap w xe))
  have ti := cd_add w (cd_self w ht.1) (cd_self w ht.1) six
  have re := unit i r ti ir
  have me := unit j m ⟨l,hl,tj⟩ thirteen
  have be := unit a b (cd_trans w ti ⟨k,hk,sixty⟩) step
  obtain ⟨x,y,z,mx,rr,prod,ye,tb⟩ := mb
  obtain ⟨u,_,du⟩ := cd_mul w hd hr.1
  have dr := am_move w du am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) two am_one_left am_one_left du) rr)
  have prime : CountPrime Q e o m := by
    have nj := aq_live w tj ht.2.1 (roc_live w ht.1 four)
    have ne : ¬ SameRow Q m e := fun eq => nj
      (rc_injective w thirteen ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
    apply op_low_prime w hm (roc_live w hj thirteen) ne hd dr ⟨e,one,am_one_live w,mx⟩
    intro p hp pm
    have pe := op_low_hit w two three ht.1 four tj thirteen (cd_self w hm) me hp pm
    have rp := op_at_least_seven w two three four seven hp pe
    have dt : Within Q e o d t := ⟨e,one,three⟩
    exact ⟨within_trans w dt (within_trans w ⟨l,hl,seven⟩ rp),rp⟩
  have other := op_low_sixty_one w two three four seven hi ir ten sixty step hm mx rr prod ye tb re be
  refine ⟨prime,other,re,me,be,rm,(op_bound w hb hm).resolve_left ?_⟩
  intro bm
  obtain ⟨v,_,dk⟩ := cd_mul w hd hk
  have xv := op_within_mul w hd ⟨t,ht.1,ten⟩ dr dk
  have di : Within Q e o d i := within_trans w (show Within Q e o d t from ⟨e,one,three⟩) ⟨t,ht.1,six⟩
  have vb := op_target_bound w hk di dk sixty (show Within Q e o a b from ⟨e,one,step⟩)
  exact read_no_back w ⟨e,one,am_one_live w,mx⟩ (within_trans w xv (within_trans w vb bm))

#print axioms op_low_values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
