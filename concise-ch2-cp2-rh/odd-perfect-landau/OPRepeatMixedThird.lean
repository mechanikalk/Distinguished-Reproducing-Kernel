import OPRepeatMixed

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

/-- The nontrivial cubic return also forces a length-three block.
    If neither the product nor three has this length, the other
    factor q returns at an exponent coprime to three. -/
theorem op_repeat_third (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (hq : CountPrime Q e o q) (qt : rpow_at Q e o q t u) (qe : CongruentCount Q e o r u e)
    (tq : am_mul Q e o t q v) (xv : CongruentCount Q e o r x v) (tx : CountDvd Q e o t x)
    (miss : ¬ CongruentCount Q e o r q e) :
    ∃ z, CountPrime Q e o z ∧ CountDvd Q e o z x ∧ CountMultiplicity Q e o z x d := by
  have ht := count_prime_three w two three
  rcases op_length_rest w two hr rd pow read sa three ht with found|back
  · exact found
  rcases op_repeat_mixed_base w two hr rd pow read sa ht tx three ht with td|period
  · exact ⟨t,ht,tx,td⟩
  obtain ⟨l,b,tl,ql,be⟩ := op_repeat_mixed_factor w hr ht hq.1 ht.1
    (aq_comm w tq (cd_axis w hq.1)) (residue_symm xv) back period
  have cop := op_image_coprime w ht.1 ((count_image_prime w ht.1 ht.2.1).mp ht) tl
  exact (miss (op_period_consecutive w hr hq.1 ql qt be qe cop)).elim

#print axioms op_repeat_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
