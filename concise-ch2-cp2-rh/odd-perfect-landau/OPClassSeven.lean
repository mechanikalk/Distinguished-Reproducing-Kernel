import OPClassSevenContradiction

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


/-- No odd multiplier 21U can have U free of three and of every
    prime in the unit class modulo three. -/
theorem op_class_seven_obstruction {F S I U V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (ts : am_mul Q e o t S I) (iu : am_mul Q e o I U V)
    (hu : rc_count Q e o U) (tu : ¬ CountDvd Q e o t U)
    (avoid : ∀ r, CountPrime Q e o r → CountDvd Q e o r U → ¬ CongruentCount Q e o t r e)
    (missTwo : ¬ CountDvd Q e o d U)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (na : am_mul Q e o V a u) : False := by
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,nA⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  obtain ⟨h,b,first,_,hb,_⟩ := divisor_read_exists w ha nA
  have bu := (op_chain_product w hp pow free am first base read).2
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  have hi := count_mul w ht.1 hs.1 ts
  have hU := count_mul w hi hu iu
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨v,_,az⟩ := cd_mul w ha (count_add w hm hm mm)
  have target := am_move w az am_refl am_refl ((an_group w).single (ag_distrib w mm am am az) perfect)
  obtain ⟨r,_,bn⟩ := cd_mul w hb hU
  have ra := am_compose w bn na bu
  have rz := (am_cancel w nA (aq_comm w ra (cd_axis w ha)) target).mpr am_refl
  have nb := am_move w (aq_comm w bn (cd_axis w hU)) am_refl am_refl rz
  have one := count_one w
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have dt : ¬ CountDvd Q e o d t := by
    intro div
    obtain ⟨a',ha',da⟩ := cd_diff w hd one (cd_self w hd) div three
    exact pd.2.2.1 (factor_one w hd ha' da).1
  have ds : ¬ CountDvd Q e o d S := fun ds => dt (cd_diff w hd ht.1
    ⟨d,hd,op_four w two three four⟩ ds (an_swap w seven))
  have di : ¬ CountDvd Q e o d I := fun hit => (count_euclid w pd ht.1 hs.1 ts hit).elim dt ds
  have du : ¬ CountDvd Q e o d V := fun hit => (count_euclid w pd hi hu iu hit).elim di missTwo
  have ou : ¬ CountDvd Q e o d u := fun hit => (count_euclid w pd hU ha na hit).elim du oa
  have dm := (ri_double w two).mpr mm
  have db := (count_euclid w pd hU hb nb ⟨m,hm,dm⟩).resolve_left du
  have miss : ¬ CountDvd Q e o l b := fun lb =>
    om (op_unscale w nd hd (op_four w two three four) dm
      (cd_trans w lb ⟨V,hU,aq_comm w nb (cd_axis w hb)⟩))
  obtain ⟨L,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨_,J,hJ,nJ,_,jj⟩ := op_span_length w two three four hp op' pow first ke db miss
  exact op_class_seven_contradiction w two three four five seven ts iu hu tu avoid hp op' free
    pow first base om ou na nb mm hJ nJ jj ke

theorem op_class_seven_exclude {F S I : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S) (ts : am_mul Q e o t S I)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (ia : am_mul Q e o I a u) : False := by
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  have hi := count_mul w ht.1 hs.1 ts
  refine op_class_seven_obstruction w two three four five seven ts
    (am_one_right w (cd_axis w hi)) (count_one w) ?_ ?_ ?_ read odd perfect hp pow pa base am free ia
  · rintro ⟨r,hr,tr⟩
    exact ht.2.2.1 (factor_one w ht.1 hr tr).1
  · rintro q hq ⟨r,hr,qr⟩ _
    exact hq.2.2.1 (factor_one w hq.1 hr qr).1
  rintro ⟨r,hr,dr⟩
  exact am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    (factor_one w (rc_succ (count_one w) two) hr dr).1)

#print axioms op_class_seven_obstruction
#print axioms op_class_seven_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
