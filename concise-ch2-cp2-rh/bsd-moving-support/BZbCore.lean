import BZbFailure
import BZbSplit
import BZbOuter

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Factor the total of the p-multiples in the support before p².
    The stride reads the very same restricted row. -/
def BZbStride (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ p u n d a z, CountPrime Q e o p → rc_count Q e o u → CountDvd Q e o p u →
      rc_count Q e o n → am_mul Q e o p p d → Smaller Q e o n d → G p a →
      BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)
        (BFsKeep Q o (BFsInside Q e o u) G)) n z →
      ∃ y, BKAt Q e o (BFsKeep Q o (BFsInside Q e o u) G) n p y ∧ am_mul Q e o a y z

/-- The base support r precedes both the length bound and the precision. -/
def BZbLate (Q : X → X → Prop) (e o r : X) (G : X → X → Prop) : Prop :=
  ∀ g m, rc_count Q e o g → rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        BOTotal Q e o G n x → ¬ BEBox Q e o m e n x → BZbFailure Q e o m n r g G

def BZbCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∀ t n, rc_count Q e o t → rc_count Q e o n → BZbSplit Q e o t n G) ∧
    BZbStride Q e o G ∧
    ∀ r, rc_count Q e o r → ¬ SameRow Q r o →
      (∀ g, rc_count Q e o g → BZbUniform Q e o G r g) ∧ BZbLate Q e o r G

theorem bzb_core (w : rw_marked Q e o f M D P) : BZbCore Q e o := by
  intro A B h hA hB mask nh i G path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  refine ⟨fun _ _ ht hn => bzb_split w data ht hn,?_,?_⟩
  · intro p u n d a z hp hu pu hn pp high pa lost
    have one := bk_unit w (bu_start am_refl am_refl) path
    have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
    have src := bfs_keep w data (bfs_inside w hu)
    obtain ⟨y,stride⟩ := (bk_at_data w src hn).1 p hp.1 hp.2.1
    exact ⟨y,stride,bzb_outer w data one fac hp hu pu hn pp high pa lost stride⟩
  intro r hr nr
  have all := fun g (hg : rc_count Q e o g) => bzb_uniform w hA hB mask path nh hr nr hg
  exact ⟨all,fun g _ hg hm nm => bzb_failure w data hr hg (all g hg) hm nm⟩

#print axioms BZbStride
#print axioms BZbLate
#print axioms BZbCore
#print axioms bzb_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
