import BFsReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Retain the nonunit indices avoiding every prime of the given support.
    Below the returned square these will be precisely the large primes. -/
def BQrOuter (Q : X → X → Prop) (e o t d : X) : Prop :=
  BSpAvoid Q e o t d ∧ ¬ SameRow Q d e

theorem bqr_test (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t)
    (nt : ¬ SameRow Q t o) : BFsTest Q e o (BQrOuter Q e o t) := by
  constructor
  · intro d hd _
    rcases hs_row_cases w d e with de|miss
    · exact .inr (fun hit => hit.2 de)
    rcases bsp_avoid_cases w ht nt hd with yes|no
    · exact .inl ⟨yes,miss⟩
    exact .inr (fun hit => no hit.1)
  intro d a _ _ da
  exact ⟨fun hit => ⟨(bsp_avoid_move w da).mp hit.1,fun ae => hit.2 (am_trans da ae)⟩,
    fun hit => ⟨(bsp_avoid_move w da).mpr hit.1,fun de => hit.2 (am_trans (am_rev da) de)⟩⟩

theorem bqr_fresh (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t) :
    BQrOuter Q e o t p :=
  ⟨fun _ hq qp qt => pt (cd_move w qt (bhc_prime w hq hp qp) am_refl),hp.2.2.1⟩

/-- Reading the support by primes through r determines the test at
    every prime, independent of the powers in the common multiple. -/
theorem bqr_test_prime (w : rw_marked Q e o f M D P)
    (cover : BACovers Q e o r t)
    (only : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p r)
    (hp : CountPrime Q e o p) :
    BQrOuter Q e o t p ↔ ¬ Within Q e o p r :=
  ⟨fun hit pr => hit.1 p hp (cd_self w hp.1) (cover p hp.1 hp.2.1 pr),
    fun large => bqr_fresh w hp (fun pt => large (only p hp pt))⟩

#print axioms BQrOuter
#print axioms bqr_test
#print axioms bqr_fresh
#print axioms bqr_test_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
