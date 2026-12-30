import OPTripleClass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The reading at the square of a prime is the successor of the
    product of that prime and its successor. -/
theorem op_square_terms (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (power : DivisorRead Q e o a h b) (kd : SameRow Q k d) :
    ∃ z u, IntrinsicSum Q p e z ∧ am_mul Q e o p z u ∧ IntrinsicSum Q u e b := by
  have ek := (ag_rows w am_refl am_refl (am_rev kd)).mp two
  have pp := (rpow_step w (rpow_one w (cd_axis w hp.1)) ek).mp pow
  obtain ⟨i,z,prev,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨j,hj,pj⟩
    exact hp.2.2.1 (factor_one w hp.1 hj pj).1
  obtain ⟨u,pz,ue⟩ := op_recurrence w hp pow free
    (am_one_right w (cd_axis w (count_read_counts w power.2).1)) pp (readings_unit w).1 prev power
  exact ⟨z,u,(divisor_prime w hp prev).2,pz,ue⟩

/-- A prime supplied by a square reading is three or has unit class
    modulo three. In the latter case its own power reading supplies
    three exactly when three divides its chain length. -/
theorem op_triple_edge (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b) (kd : SameRow Q k d)
    (hr : CountPrime Q e o r) (rb : CountDvd Q e o r b)
    (pr : rpow_at Q e o r j u) (last : DivisorRead Q e o u i v)
    (je : IntrinsicSum Q j e l) :
    SameRow Q r t ∨ (CongruentCount Q e o t r e ∧
      (CountDvd Q e o t v ↔ CountDvd Q e o t l)) := by
  obtain ⟨z,m,pe,pz,me⟩ := op_square_terms w two hp pow power kd
  rcases op_triple_class w two three hr hp.1 pe pz me rb with rt|re
  · exact .inl rt
  obtain ⟨x,_,ru⟩ := cd_mul w hr.1 (count_read_counts w last.2).1
  exact .inr ⟨re,(op_power_hit w hr (count_prime_three w two three) pr last ru je).2 re⟩

/-- If a prime divisor of the first square reading occurs with
    multiplicity two in a perfect count, that count contains three. -/
theorem op_two_squares (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (read : DivisorRead Q e o n c s)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b) (kd : SameRow Q k d)
    (hr : CountPrime Q e o r) (rb : CountDvd Q e o r b) (rn : CountDvd Q e o r n)
    (tj : CountMultiplicity Q e o r n j) (jd : SameRow Q j d) :
    CountDvd Q e o t n := by
  obtain ⟨l,u,_,i,v,_,_,tl,pr,_,_,last,_⟩ := op_split_read w hr read
  have ld := am_trans (tally_unique w (hit_weight w r) tl tj) jd
  have le := (ag_rows w (am_rev ld) am_refl am_refl).mp three
  rcases op_triple_edge w two three hp pow power kd hr rb pr last le with rt|⟨_,hit⟩
  · exact cd_move w rn rt am_refl
  have ht := count_prime_three w two three
  have ts := op_donor_return w read hr tl pr last (hit.mpr (cd_self w ht.1))
  have hd := rc_succ (count_one w) two
  have hn := (count_read_counts w read.2).1
  obtain ⟨x,_,dn⟩ := cd_mul w hd hn
  have xs := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dn) perfect
  exact (count_euclid w ht hd hn (am_move w dn am_refl am_refl xs) ts).resolve_left
    (fixed_small_nonmultiple w ht.1 ht.2.1 hd (roc_live w (count_one w) two)
      ⟨e,count_one w,am_one_live w,three⟩)

#print axioms op_square_terms
#print axioms op_triple_edge
#print axioms op_two_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
