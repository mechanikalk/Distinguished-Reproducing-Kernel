import OPScaleSingle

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

/-- Bound the number of distinct prime rows dividing n. The product
    ranges over arbitrary subfamilies, with no prescribed order. -/
def OPFew (Q : X → X → Prop) (e o n k : X) : Prop :=
  rc_count Q e o k ∧ ∀ S i y, OPRowProduct Q e o S i y →
    (∀ p, S p → CountPrime Q e o p ∧ CountDvd Q e o p n) → Within Q e o i k

/-- Deleting all copies of a chosen prime lowers the available
    count by one. It also works for any smaller divisor missing p. -/
theorem op_tail_remove (w : rw_marked Q e o f M D P)
    (few : OPFew Q e o n k) (hp : CountPrime Q e o p)
    (pn : CountDvd Q e o p n) (mn : CountDvd Q e o m n) (free : ¬ CountDvd Q e o p m) :
    ∃ j, IntrinsicSum Q j e k ∧ OPFew Q e o m j := by
  have add : ∀ S i y z, OPRowProduct Q e o S i y →
      (∀ r, S r → CountPrime Q e o r ∧ CountDvd Q e o r m) →
      IntrinsicSum Q i e z → Within Q e o z k := by
    intro S i y z prod keep iz
    obtain ⟨v,_,py⟩ := cd_mul w hp.1 (op_row_counts w prod).2
    obtain ⟨T,next,sub⟩ := op_crowd_insert (A := fun r => CountPrime Q e o r ∧ CountDvd Q e o r n)
      prod hp.1 ⟨hp,pn⟩ (fun r sr => ⟨⟨(keep r sr).1,cd_trans w (keep r sr).2 mn⟩,
        fun rp => free (cd_move w (keep r sr).2 rp am_refl)⟩) iz py
    exact few.2 T z v next sub
  have blank : OPRowProduct Q e o (fun _ => False) o e :=
    fun _ start _ => start _ _ _ (fun _ h => h) am_refl am_refl
  obtain ⟨j,hj,ej⟩ := add _ o e e blank (fun _ h => h.elim)
    (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
  refine ⟨j,an_swap w ej,hj,?_⟩
  intro S i y prod keep
  obtain ⟨z,iz⟩ := (an_group w).reversible.toProbeSum.total i e
  exact (op_shift w (an_swap w iz) ej).mp (add S i y z prod keep iz)

/-- A bound refers only to the comparison row of its count. -/
theorem op_tail_move (w : rw_marked Q e o f M D P)
    (few : OPFew Q e o n k) (kj : SameRow Q k j) : OPFew Q e o n j :=
  ⟨count_move w few.1 kj,fun S i y prod keep => within_trans w (few.2 S i y prod keep)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr kj⟩⟩

#print axioms OPFew
#print axioms op_tail_remove
#print axioms op_tail_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
