import BYjInside
import BYjDirect
import BYjSmall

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

/-- Fix the successor and its linear constant before any growth test.
    All three comparisons refer to the same successor of the given G. -/
def BYjLayer (Q : X → X → Prop) (e o A B h j : X) (G : X → X → Prop) : Prop :=
  ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k (BODiv Q e o G) ∧
    BYjRange Q e o k (BODiv Q e o G) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOThin Q e o (BODiv Q e o G)) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYjInside Q e o k G) ∧
    ∀ F, BOData Q e o F → BYjWeight Q e o F →
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYjSmall Q e o G F)

theorem byj_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j) :
    BYjLayer Q e o A B h j G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have same : BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOThin Q e o (BODiv Q e o G) :=
    bo_replace w src src (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl) (bo_more path ij) am_refl
  have core := (byj_core w).2 A B h hA hB mask nh
  obtain ⟨k,hk,nk,lin,range⟩ := (core j _ (bo_more path ij)).1
  exact ⟨k,hk,nk,lin,range,same,same.trans (byj_inside w data hk lin),
    fun _ coeff weight => same.trans (byj_small w data (core i G path).2 coeff weight)⟩

#print axioms BYjLayer
#print axioms byj_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
