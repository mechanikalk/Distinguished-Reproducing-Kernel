import OPFocusPrime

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


/-- A nonunit divisor below the prime length would have a prime
    divisor still below it. The prime-length return puts that prime
    in the unit class, where it would agree with the unit itself. -/
theorem op_focus_unit {L : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (hj : rc_count Q e o j)
    (jb : CountDvd Q e o j b) (ke : IntrinsicSum Q k e L)
    (hl : CountPrime Q e o L) (small : Smaller Q e o j L) : SameRow Q j e := by
  rcases hs_row_cases w j e with je|ne
  · exact je
  have nj : ¬ SameRow Q j o := by
    obtain ⟨_,_,prod⟩ := jb
    exact fun jo => (divisor_prefix_live w (count_read_counts w power.2).1 power.2 power.1).2
      ((am_zero w prod).mpr (.inl jo))
  obtain ⟨q,hq,qj⟩ := count_prime_factor w hj nj ne
  have qL := op_limit_strict w hq.1 hl.1 (divisor_within w hq.1 nj qj) small
  have diff : ¬ SameRow Q q L := fun eq =>
    read_no_back w qL ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩
  have qe := op_period_prime_class w hl hq hr pow power ke (cd_trans w qj jb) diff
  have nk : ¬ SameRow Q k o := fun ko =>
    hl.2.2.1 (am_rev ((rc_add_zero w ko).mp (an_swap w ke)))
  exact (hq.2.2.1 (residue_small_eq w hl.1 hq.1 (count_one w) qL
    ⟨k,rpow_count pow,nk,an_swap w ke⟩ qe)).elim

#print axioms op_focus_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
