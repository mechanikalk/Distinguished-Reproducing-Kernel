import BLjJoint
import BLjSame
import BLjDirect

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The first comparison uses no rank or growth premise. The last
    two clauses specify separately where a fading hypothesis enters. -/
def BLjCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h E, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h →
    ¬ SameRow Q h o → rc_count Q e o E →
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      (BSpSame Q e o (BUCoeff Q e o A B h) E p ↔ BSpRed Q e o (BUCoeff Q e o A B h) p) ∧
      (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        BSpRed Q e o G p → BLjPair Q e o (BUCoeff Q e o A B h) E p) ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
        (BSpRed Q e o G p ↔ BLjPair Q e o (BUCoeff Q e o A B h) E p)) ∧
    (∀ p, CountPrime Q e o p → BLjPair Q e o (BUCoeff Q e o A B h) E p →
      BSpSame Q e o (BUCoeff Q e o A B h) E p ∧
      ∃ j d, rpow_at Q e o p j d ∧ ¬ SameRow Q j o ∧
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
          (∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o d m →
            (∃ a x c, BClLoss Q e o G m a x c) ∧
            ∀ a x c, BClLoss Q e o G m a x c → ¬ SameRow Q c o) ∧
          ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
            ¬ SameRow Q v o ∧ BClOften Q e o G u v) ∧
    ∀ s, BOFades Q e o (BUCoeff Q e o A B h) s →
      (∀ U : X → Prop, BVOutside Q e o U →
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
            U p ∧ BLjPair Q e o (BUCoeff Q e o A B h) E p) ∧
      ∀ k,
        BUIndependent Q e o A B k ↔ ∃ C, ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
            BLoChain Q e o A B h p k C ∧ BLjPair Q e o (BUCoeff Q e o A B h) E p

theorem blj_result (w : rw_marked Q e o f M D P) (primes : BLjPrimes Q e o) :
    BLjCore Q e o := by
  intro A B h E hA hB mask nh hE
  refine ⟨primes A B h E hA hB mask nh hE,fun _ hp => blj_same w hA hB mask nh hp,?_⟩
  intro s fade
  exact ⟨fun _ outside _ => blj_joint w hA hB mask nh hE fade outside,
    fun _ => blj_chain w hA hB mask nh hE fade⟩

#print axioms BLjCore
#print axioms blj_result
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
