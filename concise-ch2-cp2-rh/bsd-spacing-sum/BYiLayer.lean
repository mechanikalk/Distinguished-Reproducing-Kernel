import BYiDirect
import BYiDown
import BYiFixed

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

/-- Transport a single successful successor to the actual next
    divisor pass. The cutoff statement holds for the specified G. -/
theorem byi_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) j) :
    (BYiBound Q e o G → BOFades Q e o (BUCoeff Q e o A B h) i) ∧
    ∀ r l, rc_count Q e o l → BYiFinite Q e o G r l →
      BYiLate Q e o G r l ∧
      ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BACovers Q e o l t ∧ BYiFixed Q e o G r t := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have thin := (bo_replace w src src (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl)
    (bo_more path ij) am_refl).mp fade
  refine ⟨fun bound => ⟨G,path,byi_down w data thin bound⟩,?_⟩
  intro r l hl finite
  have late := byi_late w data thin finite
  obtain ⟨t,ht,nt,cover⟩ := count_common_multiple w hl
  exact ⟨late,t,ht,nt,cover,byi_fixed w late ht nt cover⟩

#print axioms byi_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
