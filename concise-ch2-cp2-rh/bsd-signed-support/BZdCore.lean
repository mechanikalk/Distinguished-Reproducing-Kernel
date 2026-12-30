import BZdTest
import BZdSquare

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

/-- The signed comparison applies to G itself at every n ≥ 2.
    The size and length bounds use a single omission, fixed before m. -/
def BZdCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∀ n m c x, rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e → rc_count Q e o m →
      BLWeight Q e o G n c → BOTotal Q e o G n x →
      (¬ BEBox Q e o m e n x ↔ ∃ j d t u y l, BZdCross Q e o n m c x j d t u y l G)) ∧
    (∀ n p v u a z, rc_count Q e o n → CountPrime Q e o p → rc_count Q e o v →
      ¬ CountDvd Q e o p v → am_mul Q e o p v u → G p a →
      BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p) (BFsKeep Q o (BFsInside Q e o u) G)) n z →
      BZdSquare Q e o n p v u a z G) ∧
    ∀ k g, rc_count Q e o k → rc_count Q e o g → ¬ SameRow Q g o →
      ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
        (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r → ¬ CountDvd Q e o p g) ∧
        BZdLarge Q e o k r G ∧
        (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZdQuiet Q e o k r G)

theorem bzd_core (w : rw_marked Q e o f M D P) : BZdCore Q e o := by
  intro A B h hA hB mask nh i G path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  refine ⟨fun _ _ _ _ hn nn ne hm => bzd_cross w data one hm hn nn ne,
    fun _ _ _ _ _ _ => bzd_square w data one fac,?_⟩
  intro k g hk hg ng
  obtain ⟨s,ks⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨r,hr,nr,skip,bound⟩ := bzc_uniform w hA hB mask path nh hg ng (rc_succ hk ks)
  have large := bzd_large w hk ks bound
  exact ⟨r,hr,nr,skip,large,bzd_test w hA hB mask path nh hk hr nr large⟩

#print axioms BZdCore
#print axioms bzd_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
