import OPWideDisplace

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

/-- Read the length on the very row supplied by column existence.
    Removing the immediate mark accounts for exactly one step.
    The two opposite displacements agree on common divisors
    precisely at length one. -/
theorem op_wide_agreement (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (zx : CountDvd Q e o z x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (hs : rc_count Q e o s) (ht : rc_count Q e o t)
    (left : CountGCD Q e o s n q) (right : CountCoprime Q e o t n) :
    ∃ l m, CountLength Q e o n l ∧ CountLength Q e o q m ∧ IntrinsicSum Q m e l ∧
      (SameRow Q l e ↔ SameRow Q q e) ∧
      (SameRow Q l e ↔ ∀ c, rc_count Q e o c → CountDvd Q e o c n →
        (CountDvd Q e o c s ↔ CountDvd Q e o c t)) ∧
      ∀ A B, pmv_pair Q A B → A e p →
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) →
        (¬ RowMoved Q (rc_count Q e o) A z) ∧ (OPColumnReturn Q e i x p ↔ SameRow Q l e) := by
  obtain ⟨b,c,u,r,l,ret,_,nb,_,_,len,_,_,_,_,_,marks⟩ := op_column_measures w hi hx zx
  have bn := am_rev ((op_column_return w hi hx xx ae b).mp ret)
  have ln := tally_move w len bn am_refl
  have nq : ¬ SameRow Q q o := fun qo => nb (am_trans bn ((am_zero w pq).mpr (.inr qo)))
  obtain ⟨m,ml⟩ := tally_exists w (length_weight w) hq nq
  obtain ⟨j,me⟩ := (an_group w).reversible.toProbeSum.total m e
  have jl := tally_unique w (length_weight w)
    (tally_product w ml ((length_prime w).mpr hp) (aq_comm w pq (cd_axis w hq)) me) ln
  have step := (ag_rows w am_refl am_refl jl).mp me
  have eq : SameRow Q l e ↔ SameRow Q q e := by
    constructor
    · intro le
      have zero := (an_group w).cancel (an_swap w step) (show IntrinsicSum Q e o e from (rc_add_zero w am_refl).mpr am_refl) le
      exact (length_zero w).mp (tally_move w ml am_refl zero)
    intro qe
    have mo := tally_unique w (length_weight w) ml ((length_zero w).mpr qe)
    exact am_rev ((rc_add_zero w mo).mp (an_swap w step))
  refine ⟨l,m,ln,ml,step,eq,Iff.intro ?_ ?_,?_⟩
  · intro le d hd dn
    constructor
    · intro ds
      have de := cd_move w (count_greatest w left hd ds dn) am_refl (eq.mp le)
      exact cd_trans w de ⟨t,ht,am_one_left⟩
    intro dt
    exact cd_move w (show CountDvd Q e o e s from ⟨s,hs,am_one_left⟩)
      (am_rev (right d hd dt dn)) am_refl
  · intro agree
    exact eq.mpr (right q hq ((agree q hq left.2.2.1).mp left.2.1) left.2.2.1)
  intro A B pair ep imm
  exact marks p A B pair ep imm ((count_image_action w pair ep b).mpr
    ⟨q,hq,am_move w pq am_refl am_refl (am_rev bn)⟩)

#print axioms op_wide_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
