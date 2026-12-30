import BYzSquareBound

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Translation identities on the complete odd grid, the identification
    at retained primes, and the bound for each retained cubic with A=0.
    No independence or growth test is assumed. -/
def BYzCore (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ p u, CountPrime Q e o p → IntrinsicSum Q e e u → ¬ CountDvd Q e o p u →
    (∀ a b, Whole Q e o a → Whole Q e o b →
      ∃ s, BYzSum Q e o p (BYzProd Q e o (BYzRoot Q e o p a) (BYzRoot Q e o p b)) s ∧
        (BVAt Q e o p a b → ∃ z, IntrinsicSum Q s e z ∧ IntrinsicSum Q p p z) ∧
        (¬ BVAt Q e o p a b → IntrinsicSum Q s e p)) ∧
    (∀ A v, Whole Q e o A → am_mul Q e o u p v →
      ∃ b d s, BYzSum Q e o p (fun x s => BYzSum Q e o p (BYzEqual Q e o A p x) s) b ∧
      rc_count Q e o d ∧ IntrinsicSum Q p d b ∧ Within Q e o d v ∧
      BYzSum Q e o p (BYzTrace Q e o A p) o ∧
      BYzSum Q e o p (BYzProd Q e o (BYzTrace Q e o A p) (BYzTrace Q e o A p)) s ∧ am_mul Q e o p d s)) ∧
  (∀ A B h p, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h →
    CountPrime Q e o p → ¬ CountDvd Q e o p h →
    ∃ a, BUCoeff Q e o A B h p a ∧ BYzTrace Q e o A p B a ∧
      ∀ i G v, BORepeat Q e o (BUCoeff Q e o A B h) i G → G p v → IntrinsicSum Q a i v) ∧
  (∀ B h p a b u v k l m, Whole Q e o B → BUMask Q e o o B h →
    CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCoeff Q e o o B h p a →
    am_mul Q e o a a b → IntrinsicSum Q e e u → IntrinsicSum Q u e v →
    IntrinsicSum Q v v k → am_mul Q e o k u l → am_mul Q e o l p m → Within Q e o b m)

theorem byz_core (w : rw_marked Q e o f M D P) : BYzCore Q e o := by
  refine ⟨?_,?_,?_⟩
  · intro p u hp two odd
    exact ⟨fun _ _ ha hb => byz_mix w hp two odd ha hb,
      fun _ _ hA up => byz_bound w hp hA two odd up⟩
  · intro A B h p hA hB mask hp keep
    have data := (bu_reading w hA hB mask).1
    obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
    exact ⟨a,pa,byz_prime w hp hA hB mask keep pa,
      fun _ _ _ path => bo_prime w data (bu_start am_refl am_refl) path hp pa⟩
  intro B h p a b u v k l m hB mask hp keep ab aa two three six ku lp
  exact byz_square w hp hB mask keep ab aa two three six ku lp

#print axioms BYzCore
#print axioms byz_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
