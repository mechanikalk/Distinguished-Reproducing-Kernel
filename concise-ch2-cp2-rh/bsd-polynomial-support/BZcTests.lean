import BZcTest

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

/-- The two tests have precisely the original fading predicate as
    their common meaning, including for a positive-depth row. -/
theorem bzc_tests (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (uniform : BZcUniform Q e o k r G) :
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZcTest Q e o k r G G) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZcTest Q e o k r G (BSpRough Q e o r G)) := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have first := (bzb_nonunit w hA hB mask path nh).2.2
  have out := bsp_rough_data w data hr nr
  have other := bcr_down w out (bkr_small w hA hB mask nh path hr nr)
  have transfer := (bfs_thin w src path).trans
    ((bfs_thin w data (bo_begin am_refl)).symm.trans
      ((bsl_layer w hA hB mask path hr nr).symm.trans (bfs_thin w out (bo_begin am_refl))))
  constructor
  · refine (bfs_thin w src path).trans (bzc_test w hA hB mask path nh hr nr hk nk data first ?_ ?_)
    · intro n t c ht hn nn ne clean inside obs
      exact (bzc_compare w data one ht hr nr hn nn ne clean inside obs).1
    intro m hm
    obtain ⟨b,hb,all⟩ := uniform m hm
    exact ⟨b,hb,fun n t v x hn nn bn ht nt nv tv => (all n t v x hn nn bn ht nt nv tv).2⟩
  refine transfer.trans (bzc_test w hA hB mask path nh hr nr hk nk out other ?_ ?_)
  · intro n t c ht hn nn ne clean inside obs
    exact (bzc_compare w data one ht hr nr hn nn ne clean inside obs).2
  intro m hm
  obtain ⟨b,hb,all⟩ := uniform m hm
  exact ⟨b,hb,fun n t v x hn nn bn ht nt nv tv _ => (all n t v x hn nn bn ht nt nv tv).1⟩

#print axioms bzc_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
