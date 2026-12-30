import HCWhole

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

/-- Consequences of the measured tests on a single frame. -/
def HCFamily (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) (G : (X → X → Prop) → X → Prop) : Prop :=
  (∀ D₀, (∀ h, S h → ∃ x, D₀ h x ∧ Aligned Q e x) →
    (∀ h, S h → ∀ x y, D₀ h x → D₀ h y → SameRow Q x y) →
    ∃ U, HCSpan Q e o F R N S U ∧ HCSum Q e o F R N G D₀ U ∧
      ∀ h, S h → ∀ x, D₀ h x → Aligned Q e x → HCAt Q e o F R N U h x) ∧
  (∀ U, HMCore Q e o F R N U →
    (HCSpan Q e o F R N S U ↔ HCSum Q e o F R N G (HCAt Q e o F R N U) U) ∧
    ∃ W Y, HCSpan Q e o F R N S W ∧ HMCore Q e o F R N Y ∧
      HYPlus Q e o F W Y U ∧ HZCut Q e o F R N S U Y ∧
      (∀ h, S h → ∀ x, HCAt Q e o F R N U h x → HCAt Q e o F R N W h x) ∧
      ∀ V, HCSpan Q e o F R N S V →
        (∀ h, S h → ∀ x, HCAt Q e o F R N U h x → HCAt Q e o F R N V h x) →
        HKSame Q e o I W V) ∧
  (∀ U V, HCSpan Q e o F R N S U → HMCore Q e o F R N V →
    ∃ t, G (HCGram Q e o F R N U V) t ∧ HTPair Q e o F U V t) ∧
  (∀ U, HCSpan Q e o F R N S U →
    ∃ V, HMAction Q e o F R (HCSpan Q e o F R N S) U V ∧
      ∀ Y, HMAction Q e o F R (HCSpan Q e o F R N S) U Y → HKSame Q e o I V Y) ∧
  (∀ U V, HMAction Q e o F R (HCSpan Q e o F R N S) U V ↔
    HMTest Q e o F R (HCSpan Q e o F R N S) U V) ∧
  (∀ h U V, HMEigen Q e o F R (HCSpan Q e o F R N S) h U V ↔
    HMEigen Q e o F R (HMCore Q e o F R N) h U V ∧ ∃ g, S g ∧ SameRow Q g h) ∧
  ∀ h, (∃ U V, HMEigen Q e o F R (HCSpan Q e o F R N S) h U V) ↔
    ∃ g, S g ∧ SameRow Q g h

theorem hc_family (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) : HCFamily Q e o I F R N S G := by
  have inv := hc_invariant w one
  refine ⟨fun _ => hc_build w one,fun _ cu => ⟨hc_expand w one cu,hc_project w one cu⟩,
    fun _ _ => hc_gram w one,?_,fun _ _ => hm_self w one.1 inv,
    fun _ _ _ => hc_eigen w one,?_⟩
  · intro U span
    obtain ⟨_,V,uv,pv⟩ := inv U span
    exact ⟨V,⟨span,pv,uv⟩,fun _ uy => hk_unique w one.1 one.2.2.2.1 uv uy.2.2⟩
  intro h
  constructor
  · rintro ⟨_,_,ev⟩
    exact ((hc_eigen w one).mp ev).2
  rintro ⟨g,sg,gh⟩
  obtain ⟨U,V,ev⟩ := one.2.2.2.2.2.2 g sg
  exact ⟨U,V,(hc_eigen w one).mpr
    ⟨⟨ev.1,ev.2.1,fun _ cy _ _ uy vy =>
      am_move w (ev.2.2 _ cy _ _ uy vy) gh am_refl am_refl⟩,g,sg,gh⟩⟩

/-- Existence of a trial with the original norm on every source
    column. The trial only measures the selected readings. -/
def HCFull (Q : X → X → Prop) (e o : X)
    {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X)))
    {β : Type} (F' : (β → X → Prop) → X → Prop)
    (R' : (β → X) → (β → X) → Prop) (N' : (X × (β → X)) × (X × (β → X)))
    (S : X → Prop) : Prop :=
  ∀ U, HMCore Q e o F R N U → ∃ U' x, HCSpan Q e o F' R' N' S U' ∧
    HCTrial Q e o F R N F' R' N' S U U' ∧ HTPair Q e o F U U x ∧ HTPair Q e o F' U' U' x

theorem hc_full (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G)
    (mass : HZMass Q e o I F R N S G k b)
    (spans : HYSpans Q e o F R N S ↔ SameRow Q k b) :
    HCFull Q e o F R N F' R' N' S ↔ SameRow Q k b :=
  hc_exhaust w one two mass spans

#print axioms HCFamily
#print axioms hc_family
#print axioms HCFull
#print axioms hc_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
