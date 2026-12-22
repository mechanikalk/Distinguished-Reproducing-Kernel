import OPTrioRoots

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


/-- At a marked input, the divisors of its norm no larger
    than the input are exactly the divisors of the cofactor. -/
theorem op_trio_below (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x) (xp : Smaller Q e o x p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q n) (hu : rc_count Q e o u) :
    (Within Q e o u x ∧ CountDvd Q e o u n) ↔ CountDvd Q e o u q := by
  have nn := roc_live w (count_mul w hx hx xx) ae
  have nq : ¬ SameRow Q q o := fun qo => nn ((am_zero w pq).mpr (.inr qo))
  have nx : ¬ SameRow Q x o := by
    intro xo
    have ao := (am_zero w xx).mpr (.inl xo)
    have en := (rc_add_zero w ao).mp (an_swap w ae)
    exact hp.2.2.1 (factor_one w hp.1 hq (am_move w pq am_refl am_refl (am_rev en))).1
  constructor
  · rintro ⟨ux,un⟩
    have nu : ¬ SameRow Q u o := by
      intro uo
      obtain ⟨k,_,uk⟩ := un
      exact nn ((am_zero w uk).mpr (.inl uo))
    exact op_peel w hp hq pq hu (fun pu => read_no_back w xp
      (within_trans w (divisor_within w hp.1 nu pu) ux)) un
  intro uq
  exact ⟨within_trans w (divisor_within w hu nq uq) (op_large w hx nx xx ae hp xp hq pq).1,
    cd_trans w uq ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩⟩

/-- For each original mark compare its even input's norm with
    the three fixed auxiliary norms. Restrict the common divisors
    to the original input. The test does not use any cofactor. -/
def OPTrioTest (Q : X → X → Prop) (e o d a j k : X) (S : X → Prop) : Prop :=
  ∀ p, S p → ∀ x i n, rc_count Q e o x → CountDvd Q e o d x → Smaller Q e o x p →
    am_mul Q e o x x i → IntrinsicSum Q i e n → CountDvd Q e o p n →
    ∃ r, CountPrime Q e o r ∧ ∀ u, rc_count Q e o u →
      ((Within Q e o u x ∧ CountDvd Q e o u n ∧ CountDvd Q e o u a ∧
        CountDvd Q e o u j ∧ CountDvd Q e o u k) ↔ CountDvd Q e o u r)

#print axioms op_trio_below
#print axioms OPTrioTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
