import CountLength
import CountClass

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

/-- Statements on the two actual measurements, without asking for a
    weight as part of the input. -/
def CountFactorLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ p x y, CountMotion Q e o p x y ↔ CountPrime Q e o p ∧ am_mul Q e o p x y) ∧
  (∀ x, (∃ F, CountFactorization Q e o x F) ↔ rc_count Q e o x ∧ ¬ SameRow Q x o) ∧
  (∀ x F, CountFactorization Q e o x F →
    (∀ q, ∃ n, F q n ∧ rc_count Q e o n ∧ ∀ m, F q m ↔ SameRow Q n m) ∧
    (∀ q n, F q n ↔ CountMultiplicity Q e o q x n) ∧
    (∀ p, CountPrime Q e o p → ∀ n, F p n ↔ GreatestPower Q e o p x n) ∧
    ∀ y G, CountFactorization Q e o y G →
      (SameRow Q x y → ∀ q n, F q n ↔ G q n) ∧
      (SameRow Q x y ↔ ∀ p n, CountPrime Q e o p → (F p n ↔ G p n)) ∧
      (CountDvd Q e o x y ↔
        ∀ p n m, CountPrime Q e o p → F p n → G p m → Within Q e o n m)) ∧
  (∀ x, rc_count Q e o x → (¬ SameRow Q x o) →
    ∃ n, CountLength Q e o x n ∧ rc_count Q e o n ∧
      ∀ m, CountLength Q e o x m ↔ SameRow Q n m) ∧
  (∀ x, (CountLength Q e o x o ↔ SameRow Q x e) ∧
    (CountLength Q e o x e ↔ CountPrime Q e o x)) ∧
  (∀ x y z n m l, am_mul Q e o x y z → IntrinsicSum Q n m l →
    (CountLength Q e o x n → CountLength Q e o y m → CountLength Q e o z l) ∧
    ∀ p, CountMultiplicity Q e o p x n → CountMultiplicity Q e o p y m →
      CountMultiplicity Q e o p z l) ∧
  (∀ p q x n, CountMultiplicity Q e o p x n → SameRow Q p q →
    CountMultiplicity Q e o q x n) ∧
  (∀ p x n, CountPrime Q e o p → CountMultiplicity Q e o p x n →
    (CountDvd Q e o p x ↔ ¬ SameRow Q n o) ∧
    ∀ k a, rpow_at Q e o p k a → (CountDvd Q e o a x ↔ Within Q e o k n)) ∧
  (∀ p x y g n m j k, CountPrime Q e o p → CountGCD Q e o x y g →
    CountMultiplicity Q e o p x n → CountMultiplicity Q e o p y m →
    CountMultiplicity Q e o p g j → rc_count Q e o k →
      (Within Q e o k j ↔ Within Q e o k n ∧ Within Q e o k m)) ∧
  ∃ n m a b x, IntrinsicSum Q e e n ∧ IntrinsicSum Q n e m ∧ (¬ SameRow Q n m) ∧
    CountMotion Q e o n e n ∧ CountMotion Q e o m e m ∧
    CountMotion Q e o n n a ∧ CountMotion Q e o m a x ∧
    CountMotion Q e o n m b ∧ CountMotion Q e o n b x ∧
    CountLength Q e o x m ∧ CountMultiplicity Q e o n x n ∧ CountMultiplicity Q e o m x e

theorem count_factor_laws (w : rw_marked Q e o f M D P) : CountFactorLaws Q e o := by
  refine ⟨fun _ _ _ => count_motion_iff w,?_,?_,?_,fun _ => ⟨length_zero w,length_prime w⟩,
    ?_,fun _ _ _ _ => multiplicity_move w,?_,fun _ _ _ _ _ _ _ _ => multiplicity_gcd w,?_⟩
  · intro x
    constructor
    · rintro ⟨F,t⟩
      exact factorization_input w t
    exact fun h => factorization_exists w h.1 h.2
  · intro x F t
    obtain ⟨hx,nx⟩ := factorization_input w t
    exact ⟨factorization_coordinate w t,factorization_reads w t,
      fun p hp n => (factorization_reads w t p n).trans (multiplicity_iff w hp hx nx),
      fun _ _ s => ⟨factorization_unique w t s,factorization_iff w t s,factorization_order w t s⟩⟩
  · intro x hx nx
    obtain ⟨n,t⟩ := tally_exists w (length_weight w) hx nx
    exact ⟨n,t,tally_output w (length_weight w) t,fun _ =>
      ⟨tally_unique w (length_weight w) t,tally_move w t am_refl⟩⟩
  · exact fun _ _ _ _ _ _ xy nm =>
      ⟨fun tx ty => tally_product w tx ty xy nm,fun _ tx ty => tally_product w tx ty xy nm⟩
  · exact fun _ _ _ hp t => ⟨multiplicity_support w hp t,fun _ _ => multiplicity_power_test w hp t⟩
  obtain ⟨n,_,_,two,_,_,hn,_⟩ := root_examples w
  obtain ⟨m,three⟩ := (an_group w).reversible.toProbeSum.total n e
  have nm : ¬ SameRow Q n m := by
    intro same
    have ne := am_rev (rc_injective w two three same)
    exact hn.2.2.1 ne
  obtain ⟨a,b,x,paths⟩ := motion_example w hn (count_prime_three w two three) nm two three
  exact ⟨n,m,a,b,x,two,three,nm,paths⟩

#print axioms CountFactorLaws
#print axioms count_factor_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
