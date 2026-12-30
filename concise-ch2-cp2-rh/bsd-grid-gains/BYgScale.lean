import BYgStep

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

/-- For the specified middle position, two unit increases arbitrarily
    far out force all magnitudes on all layers. The implication uses
    the step at y, with no freedom hypothesis supplied separately. -/
theorem byg_scale (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (step : BYgStep Q e o f K L A B h i G C y) :
    BYgOften Q e o f K L A B h i G (BYgPair Q e o C y z e e) ↔
      ∀ k l, rc_count Q e o k → IntrinsicSum Q k e l →
        BYgLate Q e o f K L A B h (BYgPair Q e o C y z k l) := by
  refine ⟨?_,byg_units w path⟩
  intro often k l hk kl
  have obs : ∀ T a, BZkBox Q e o A B T a ↔ BZkBox Q e o A B T a :=
    fun _ _ => ⟨fun h => h,fun h => h⟩
  obtain ⟨live,free⟩ := (bzk_step w hA hB obs (bzk_closed w) (obs C)).mp
    ((byg_step w kc lc hA hB mask nh path).mp step)
  obtain ⟨yz,nz,back⟩ := byg_recover w kc lc mask path often
  exact byg_increase w kc lc hA hB mask nh live free yz nz back hk kl

#print axioms byg_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
