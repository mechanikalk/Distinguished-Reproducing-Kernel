import AbcFoldPrefix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h n r : X}

/-- The common divisibility test for the prime divisors of n above h. -/
def AbcFoldRough (Q : X → X → Prop) (e o h n t : X) : Prop :=
  rc_count Q e o t ∧ ∀ j, rc_count Q e o j →
    (CountDvd Q e o t j ↔ ∀ p, CountPrime Q e o p → CountDvd Q e o p n →
      Smaller Q e o h p → CountDvd Q e o p j)

/-- In the test r ∣ Bj, B supplies every prime through h.
    All larger primes of n must therefore divide j. The residual
    of r against B realizes exactly this test. -/
theorem abc_fold_rough (w : rw_marked Q e o f M D P) {B : X}
    (hh : rc_count Q e o h) («prefix» : AbcFoldPrefix Q e o h B)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (rad : AbcRadical Q e o n r) :
    ∃ t, AbcFoldRough Q e o h n t ∧ (¬ SameRow Q t o) ∧ CountDvd Q e o t r ∧
      (∀ u, AbcFoldRough Q e o h n u → SameRow Q t u) ∧
      ∀ v, am_mul Q e o B t v → CountDvd Q e o r v := by
  obtain ⟨hB,_,cut⟩ := «prefix»
  have nr := ((abc_radical_iff w hn nn).mp rad).2.1
  obtain ⟨g,t,_,gcd,_,ht,nt,_,gt,_,_,test,_⟩ := abc_residual_data w rad.1 nr hB
  have rough : AbcFoldRough Q e o h n t := by
    refine ⟨ht,?_⟩
    intro j hj
    obtain ⟨v,hv,Bj⟩ := cd_mul w hB hj
    constructor
    · intro tj p hp pn high
      have rv := (test j v hj Bj).mpr tj
      have pv := (rad.2 v hv).mp rv p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pn
      exact (count_euclid w hp hB hj Bj pv).resolve_left fun pB =>
        read_no_back w high ((cut p hp).mp pB)
    intro all
    refine (test j v hj Bj).mp ((rad.2 v hv).mpr ?_)
    intro p hp np cover pn
    have prime := (count_image_prime w hp np).mpr cover
    rcases abc_order w hp hh with low|high
    · exact cd_trans w ((cut p prime).mpr low) ⟨j,hj,Bj⟩
    exact cd_trans w (all p prime pn high) ⟨B,hB,aq_comm w Bj (cd_axis w hj)⟩
  refine ⟨t,rough,nt,⟨g,gcd.1,aq_comm w gt (cd_axis w ht)⟩,?_,
    fun v Bt => (test t v ht Bt).mpr (cd_self w ht)⟩
  intro u other
  exact cd_antisymm w
    ((rough.2 u other.1).mpr ((other.2 u other.1).mp (cd_self w other.1)))
    ((other.2 t ht).mpr ((rough.2 t ht).mp (cd_self w ht)))

#print axioms AbcFoldRough
#print axioms abc_fold_rough
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
