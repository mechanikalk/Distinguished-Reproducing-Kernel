import OPTripleEdge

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

/-- Positive even multiplicity supplies the square. If the exponent
    differs from two, it is a proper multiple and supplies the fourth power. -/
theorem op_even_power (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (tj : CountMultiplicity Q e o p n j) (dj : CountDvd Q e o d j) :
    (∃ a, am_mul Q e o p p a ∧ CountDvd Q e o a n) ∧
      (SameRow Q j d ∨ ∃ a, rpow_at Q e o p l a ∧ CountDvd Q e o a n) := by
  have hd := rc_succ (count_one w) two
  have nj := (multiplicity_support w hp tj).mp pn
  obtain ⟨a,_,pp⟩ := cd_mul w hp.1 hp.1
  have square := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  have an := (multiplicity_power_test w hp tj square).mpr (divisor_within w hd nj dj)
  refine ⟨⟨a,pp,an⟩,?_⟩
  rcases hs_row_cases w j d with jd|ne
  · exact .inl jd
  have lj := op_twice w hd nj dj ne (az_rotate w three two four)
  obtain ⟨b,_,pow,_⟩ := rpow_total w (cd_axis w hp.1) (rc_succ (rc_succ hd three) four)
  exact .inr ⟨b,pow,(multiplicity_power_test w hp tj pow).mpr lj⟩

/-- Three cannot be the prime of odd multiplicity. Its unit class
    modulo four would require four to divide two. -/
theorem op_nine (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (tn : CountDvd Q e o t n) :
    ∃ a, am_mul Q e o t t a ∧ CountDvd Q e o a n := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have nl := roc_live w ht.1 four
  obtain ⟨q,_,_,_,_,_,_,_,_,_,_,_,_,_,qe,_,_,_,_,_,_,_,_,_,_,_,_,_,_,only⟩ :=
    op_special w two three four read odd perfect
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w t) (count_read_counts w read.2).1 read.1
  have dj : CountDvd Q e o d j := by
    apply (cd_decide w hd (tally_output w (hit_weight w t) tj)).resolve_right
    intro oj
    have tq := (only t j ht tj).mp oj
    have te := residue_trans w hl (residue_of_row w hl nl ht.1 tq) qe
    exact fixed_small_nonmultiple w hl nl hd nd ⟨d,hd,nd,az_rotate w three two four⟩
      (residue_gap_dvd w hl hd (an_swap w three) (residue_symm te))
  exact (op_even_power w two three four ht tn tj dj).1

/-- In the unit class modulo four a multiplicity other than one
    has a positive multiple of four before its final step. -/
theorem op_high_power (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (tj : CountMultiplicity Q e o p n j)
    (je : ¬ SameRow Q j e) (ke : CongruentCount Q e o l j e) :
    ∃ a, rpow_at Q e o p l a ∧ CountDvd Q e o a n := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
  obtain ⟨k,x,hk,lk,xe⟩ := (count_class_quotient w hl (roc_live w ht four) (count_one w) el).mp ke
  have nx : ¬ SameRow Q x o := fun xo => je (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
  have lj := within_trans w (divisor_within w hl nx ⟨k,hk,lk⟩)
    (show Within Q e o x j from ⟨e,count_one w,xe⟩)
  obtain ⟨a,_,pow,_⟩ := rpow_total w (cd_axis w hp.1) hl
  exact ⟨a,pow,(multiplicity_power_test w hp tj pow).mpr lj⟩

#print axioms op_even_power
#print axioms op_nine
#print axioms op_high_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
