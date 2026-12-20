import CountNormFactors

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

def CountSquareLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∃ n d m, IntrinsicSum Q e e n ∧ am_mul Q e o n n d ∧ IntrinsicSum Q d e m ∧
    CountPrime Q e o n ∧ CountPrime Q e o m ∧ TurnRoot Q e o n ∧ TurnRoot Q e o m) ∧
  ∀ n m d, IntrinsicSum Q e e n → IntrinsicSum Q n e m → IntrinsicSum Q m e d →
    (∀ x, rc_count Q e o x →
      (SignedSquares Q e o x ↔ ∀ p j, CountPrime Q e o p → CongruentCount Q e o d p m →
        CountMultiplicity Q e o p x j → ∃ k, rc_count Q e o k ∧ IntrinsicSum Q k k j)) ∧
    (∀ x F, CountFactorization Q e o x F →
      (SignedSquares Q e o x ↔ ∀ p j, CountPrime Q e o p → CongruentCount Q e o d p m →
        F p j → ∃ k, rc_count Q e o k ∧ IntrinsicSum Q k k j)) ∧
    ∀ p, CountPrime Q e o p →
      ((SameRow Q p n ∨ CongruentCount Q e o d p e) ∨ CongruentCount Q e o d p m) ∧
      (SignedSquares Q e o p ↔ SameRow Q p n ∨ CongruentCount Q e o d p e) ∧
      (TurnRoot Q e o p ↔ SameRow Q p n ∨ CongruentCount Q e o d p e) ∧
      ∀ i, Turn Q e o i →
        (TurnRoot Q e o p ↔ SignedSquares Q e o p) ∧
        (TurnRoot Q e o p → ¬ PrimeEquation Q e o i p) ∧
        (GaussianSplit Q e o i p ↔ SameRow Q p n ∨ CongruentCount Q e o d p e) ∧
        (PrimeEquation Q e o i p ↔ CongruentCount Q e o d p m) ∧
        (∀ q r, PrimeEquation Q e o i q → am_star Q e o q r → am_mul Q e o q r p →
          (Associate Q e o i q r ↔ IntrinsicSum Q e e p)) ∧
        (SameRow Q p n ↔ ∃ q r, PrimeEquation Q e o i q ∧ PrimeEquation Q e o i r ∧
          am_star Q e o q r ∧ am_mul Q e o q r p ∧ Associate Q e o i q r) ∧
        (CongruentCount Q e o d p e ↔ ∃ q r, PrimeEquation Q e o i q ∧ PrimeEquation Q e o i r ∧
          am_star Q e o q r ∧ am_mul Q e o q r p ∧ ¬ Associate Q e o i q r)

theorem count_square_laws (w : rw_marked Q e o f M D P) : CountSquareLaws Q e o := by
  refine ⟨root_examples w,?_⟩
  intro n m d two three four
  refine ⟨fun _ hx => count_two_squares w hx two three four,
    fun _ _ t => factorization_two_squares w t two three four,?_⟩
  intro p hp
  refine ⟨count_prime_classes w hp two three four,count_prime_squares_iff w hp two three four,
    count_prime_root_iff w hp two three four,?_⟩
  intro i hi
  exact ⟨root_iff_squares w hi hp,root_not_gaussian w hi hp,
    count_prime_split_iff w hi hp two three four,count_prime_gaussian_iff w hi hp two three four,
    fun _ _ => count_prime_associate_iff w hi hp,count_prime_conjugates w hi hp two three four⟩

#print axioms CountSquareLaws
#print axioms count_square_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
