import BWySplit
import BWyDirect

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

/-- Read the same coefficients at any two layers and separate the
    depth-dependent and depth-independent parts of the existing run. -/
def BWyCore (Q : X → X → Prop) (e o : X) : Prop :=
  BWyBound Q e o ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ k, BWsRun Q e o A B h k ↔ BUIndependent Q e o A B k ∧
        (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G)))) ∧
      ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
        ((∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G))) ↔
        (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t H))))) ∧
    (∀ k, BWsRun Q e o A B h k ↔ BUIndependent Q e o A B k ∧ BWsRun Q e o A B h o) ∧
    (∀ i, BOFades Q e o (BUCoeff Q e o A B h) i → BWsRun Q e o A B h o) ∧
    (BUClaim Q e o A B h ↔ BWsRun Q e o A B h o ∧
      ∀ k, rc_count Q e o k →
        (BWsRun Q e o A B h k ↔ BOFades Q e o (BUCoeff Q e o A B h) k))

theorem bwy_result (w : rw_marked Q e o f M D P) (bound : BWyBound Q e o) :
    BWyCore Q e o := by
  refine ⟨bound,?_⟩
  intro A B h hA hB mask nh
  refine ⟨?_,fun _ => bwy_split w hA hB mask nh,fun _ => bwy_start w hA hB mask nh,
    bwy_claim w hA hB mask nh⟩
  intro i G path
  refine ⟨fun _ => bwy_run w hA hB mask nh path,?_⟩
  intro j H target
  exact ⟨fun all _ => bwy_transfer_mass w hA hB mask nh path all target,
    fun all _ => bwy_transfer_mass w hA hB mask nh target all path⟩

#print axioms BWyCore
#print axioms bwy_result
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
