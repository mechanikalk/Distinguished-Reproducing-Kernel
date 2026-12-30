import OPPeriodFiveClass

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

/-- A prime in both unit classes has a positive predecessor divisible
    by twenty. The first multiple is excluded by 21 = 3·(5+2). -/
theorem op_at_least_forty (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pg : CongruentCount Q e o g p e)
    (lg : am_mul Q e o l g m) (dm : am_mul Q e o d m n) : Within Q e o n p := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hg := op_five_prime w two three four five
  obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ni : ¬ SameRow Q i o := fun io => hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  have li := residue_gap_dvd w hl hi (an_swap w ie) (residue_symm pl)
  have gi := residue_gap_dvd w hg.1 hi (an_swap w ie) (residue_symm pg)
  have cop : CountCoprime Q e o l g := by
    intro r hr rl rg
    obtain ⟨v,hv,rv⟩ := cd_diff w hr one rl rg five
    exact (factor_one w hr hv rv).1
  have mi := crt_product_dvd w hl hg.1 lg cop li gi
  have diff : ¬ SameRow Q i m := by
    intro eq
    have me := (ag_rows w eq am_refl am_refl).mp ie
    obtain ⟨j,_,tg⟩ := cd_mul w ht.1 hg.1
    obtain ⟨k,ge⟩ := plus g e
    obtain ⟨h,gd⟩ := plus g d
    have hh := count_add w hg.1 hd gd
    have tt := az_rotate w (az_rotate w four two five) three ge
    have td := aq_comm w ((ri_double w two).mpr tt) (cd_axis w ht.1)
    have jk := az_rotate w (ad_right w law four tg am_one_left lg) ge me
    obtain ⟨z,_,th⟩ := cd_mul w ht.1 hh
    have zp := law.single (ag_distrib w gd tg td th) jk
    have he := (hp.2.2.2 t h ht.1 hh (am_move w th am_refl am_refl zp)).resolve_left ht.2.2.1
    exact hg.2.2.1 ((count_partition w hg.1 hd ((ag_rows w am_refl am_refl he).mp gd)).resolve_left
      (fun bad => hg.2.1 bad.1)).1
  have low := op_twice w (count_mul w hl hg.1 lg) ni mi diff ((ri_double w two).mp dm)
  exact within_trans w low ⟨e,one,ie⟩

/-- The comparison 5² ≤ 2·4² scales by 2·5² to give
    2·25² ≤ 40². Both bounds therefore hold at the prime. -/
theorem op_forty (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pg : CongruentCount Q e o g p e)
    (gg : am_mul Q e o g g v) (vv : am_mul Q e o v v x)
    (pp : am_mul Q e o p p r) (dd : IntrinsicSum Q x x u) :
    Within Q e o v p ∧ Within Q e o u r := by
  have one := count_one w
  have hd := rc_succ one two
  have hl := rc_succ (rc_succ hd three) four
  have hg := rc_succ hl five
  have hv := count_mul w hg hg gg
  obtain ⟨m,hm,lg⟩ := cd_mul w hl hg
  obtain ⟨n,hn,dm⟩ := cd_mul w hd hm
  have np := op_at_least_forty w two three four five hp pl pg lg dm
  obtain ⟨a,ha,ll⟩ := cd_mul w hl hl
  obtain ⟨b,_,da⟩ := cd_mul w hd ha
  have vb := op_double_growth_square w two three hl ⟨e,one,four⟩ five ll da gg
  have bn := op_within_mul w hd (op_within_mul w hl ⟨e,one,five⟩ ll lg) da dm
  refine ⟨within_trans w vb (within_trans w bn np),?_⟩
  obtain ⟨s,hs,av⟩ := cd_mul w ha hv
  obtain ⟨j,hj,dv⟩ := cd_mul w hd hv
  obtain ⟨z,_,ls⟩ := cd_mul w hl hs
  have dl := op_four w two three four
  have nn := aq_quad w dl (aq_quad w ll gg lg lg av) dm dm ls
  have bj := aq_quad w dl av da dv ls
  have jv := am_compose w dv vv ((ri_double w two).mpr dd)
  have uz := op_within_mul w hj vb jv (aq_comm w bj (cd_axis w hj))
  obtain ⟨y,_,pn⟩ := cd_mul w hp.1 hn
  exact within_trans w uz (op_target_bound w hn np nn pn (op_within_mul w hp.1 np pn pp))

#print axioms op_at_least_forty
#print axioms op_forty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
