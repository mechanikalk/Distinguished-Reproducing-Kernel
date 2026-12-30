import HCNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

variable {β : Type} {I' : β → Prop} {F' : (β → X → Prop) → X → Prop}
variable {R' : (β → X) → (β → X) → Prop}
variable {N' U' V' W' : (X × (β → X)) × (X × (β → X))}
variable {γ : Type} {I'' : γ → Prop} {F'' : (γ → X → Prop) → X → Prop}
variable {R'' : (γ → X) → (γ → X) → Prop}
variable {N'' U'' : (X × (γ → X)) × (X × (γ → X))}

/-- When do the lines exhaust the family of the midpoint? -/
def HCWhole (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) : Prop :=
  ∀ U, HMCore Q e o F R N U → HCSpan Q e o F R N S U

theorem hc_whole (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (mass : HZMass Q e o I F R N S G k b)
    (spans : HYSpans Q e o F R N S ↔ SameRow Q k b) :
    (HCSpan Q e o F R N S N ↔ SameRow Q k b) ∧
    (HCWhole Q e o F R N S ↔ SameRow Q k b) := by
  have idx := one.1
  have seed := one.2.2.1
  have necessary : HCSpan Q e o F R N S N → SameRow Q k b := by
    intro span
    obtain ⟨proj,_,_,_,_,_,_,_,_,_,_,_,test,⟨T,cut⟩,all⟩ := mass
    obtain ⟨_,tn,_⟩ := all T cut
    have core := (proj.2.1 _ _ cut).2.1 (hm_seed_core seed)
    obtain ⟨_,nt⟩ := ht_pair_total w idx (ho_valid seed) (ho_valid core.1)
    exact test.mp ((aq_star_zero w (ht_pair_star w idx nt tn)).mpr
      (span.2 T core cut.2.2.1 _ nt))
  have enough : SameRow Q k b → HCWhole Q e o F R N S := by
    intro kb U cu
    refine ⟨cu,?_⟩
    intro Y cy off t uy
    have quiet : HYTests Q e o F R N S o Y Y := by
      intro h sh B C ev a b _ yb
      exact am_move w am_zero_left am_refl am_refl (am_rev (off h sh B C ev _ yb))
    obtain ⟨_,yu⟩ := ht_pair_total w idx (ho_valid cy.1) (ho_valid cu.1)
    have vanish := (spans.mpr kb) o Y Y cy.1 cy.1 (am_null w) quiet _ cu _ _ yu yu
    exact (aq_star_zero w (ht_pair_star w idx yu uy)).mpr
      ((am_zero w vanish).mpr (.inl am_refl))
  exact ⟨⟨necessary,fun kb => enough kb N (hm_seed_core seed)⟩,
    ⟨fun all => necessary (all N (hm_seed_core seed)),enough⟩⟩

/-- Requiring a matching column with the original norm for every input
    tests the count without any source support condition. -/
theorem hc_exhaust (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G)
    (mass : HZMass Q e o I F R N S G k b)
    (spans : HYSpans Q e o F R N S ↔ SameRow Q k b) :
    (∀ U, HMCore Q e o F R N U → ∃ U' x, HCSpan Q e o F' R' N' S U' ∧
      HCTrial Q e o F R N F' R' N' S U U' ∧ HTPair Q e o F U U x ∧ HTPair Q e o F' U' U' x) ↔ SameRow Q k b := by
  have test := (hc_whole w one mass spans).2
  constructor
  · intro all
    apply test.mp
    intro U cu
    obtain ⟨_,_,target,trial,uu,vv⟩ := all U cu
    exact (hc_norm w one two cu target trial uu vv).1.mp am_refl
  intro kb U cu
  obtain ⟨U',link⟩ := hc_forward w one two (test.mpr kb U cu)
  obtain ⟨x,uu⟩ := ht_pair_total w one.1 (ho_valid cu.1) (ho_valid cu.1)
  have rv := ho_valid link.2.1.1.1
  obtain ⟨_,vv⟩ := ht_pair_total w two.1 rv rv
  exact ⟨U',x,link.2.1,link.2.2,uu,hw_rows w vv (am_rev (hc_pair w one two link link uu vv))⟩

#print axioms HCWhole
#print axioms hc_whole
#print axioms hc_exhaust
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
