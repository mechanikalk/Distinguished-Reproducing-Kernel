import OPFiveFamily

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


/-- With no prime of the multiplier in class one modulo five,
    a single five forces its entire sixth power. The exponent
    of five in the complementary count is the same even row. -/
theorem op_five_sixth {F G Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v)
    (va : am_mul Q e o v a u) (fv : CountDvd Q e o F v)
    (six : IntrinsicSum Q t t G) (sixth : rpow_at Q e o F G Z) :
    (∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e) ∨
      (CountDvd Q e o Z v ∧ CountDvd Q e o Z m ∧ CongruentCount Q e o F p e ∧
        ∃ H L, CountMultiplicity Q e o F v H ∧ CountMultiplicity Q e o F m H ∧
          CountDvd Q e o d H ∧ Within Q e o G H ∧ IntrinsicSum Q H e L ∧
          (¬ CountDvd Q e o t L) ∧ ¬ CountDvd Q e o F L) := by
  have hf := op_five_prime w two three four five
  have ht := count_prime_three w two three
  have nv : ¬ SameRow Q v o := fun vo => ov (cd_zero w (rc_succ (count_one w) two) vo)
  obtain ⟨H,tv⟩ := tally_exists w (hit_weight w F) hv nv
  obtain ⟨L,he⟩ := (an_group w).reversible.toProbeSum.total H e
  have test := op_five_family w two three four five read odd perfect hp pow pa base am free
    hv ov va fv tv he
  have hl := rc_succ (tally_output w (hit_weight w F) tv) he
  rcases cd_decide w ht.1 hl with tl|nt
  · exact .inl (test (.inr (.inl tl)))
  rcases cd_decide w hf.1 hl with fl|nf
  · exact .inl (test (.inr (.inr fl)))
  rcases op_five_balance w two three four five read odd perfect hp pow pa base am free
      hv ov va fv tv with hit|⟨_,pe,tm,dh,_⟩
  · exact .inl hit
  have nh := (multiplicity_support w hf tv).mp fv
  have ne : ¬ SameRow Q H d := fun eq => nt (cd_move w (cd_self w ht.1) am_refl
    (am_rev ((an_group w).single ((ag_rows w eq am_refl am_refl).mp he) three)))
  have gh : Within Q e o G H := by
    obtain ⟨x,hx,dx⟩ := dh
    refine (op_length_six w two three four six hx (fun xo =>
      nh ((am_zero w dx).mpr (.inr xo))) dx ne).resolve_left ?_
    intro eq
    exact nf (cd_move w (cd_self w hf.1) am_refl
      (am_rev ((an_group w).single ((ag_rows w eq am_refl am_refl).mp he) five)))
  exact .inr ⟨(multiplicity_power_test w hf tv sixth).mpr gh,
    (multiplicity_power_test w hf tm sixth).mpr gh,pe,H,L,tv,tm,dh,gh,he,nt,nf⟩

#print axioms op_five_sixth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
