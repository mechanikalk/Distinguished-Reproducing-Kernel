import HCLink
import HCAction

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

/-- The same two transfers must preserve every mixed pairing. -/
theorem hc_pair (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G)
    (first : HCLink Q e o F R N F' R' N' S U U') (second : HCLink Q e o F R N F' R' N' S V V')
    (uv : HTPair Q e o F U V x) (uv' : HTPair Q e o F' U' V' y) : SameRow Q x y := by
  obtain ⟨_,low,p⟩ := hc_gram w one first.1 second.1.1
  obtain ⟨_,high,q⟩ := hc_gram w two first.2.1 second.2.1.1
  have terms : ∀ h, S h → ∀ u v, HCGram Q e o F R N U V h u →
      HCGram Q e o F' R' N' U' V' h v → am_mul Q e o e u v := by
    rintro h sh _ _ ⟨_,_,a,b,left⟩ ⟨_,_,a',b',right⟩
    obtain ⟨c,pos,_⟩ := hc_gain w one two sh
    have eq := pos.2.2 _ _ _ _ _ _ (first.2.2 h sh _ _ _ a a' pos)
      (second.2.2 h sh _ _ _ b b' pos) left right
    exact am_move w am_one_left am_refl am_refl eq
  have eq := hy_sum_scale w one.2.2.2.2.1 am_unit terms low high
  exact am_trans (hm_pair_single w one.1 uv p)
    (am_trans (am_congr w am_one_left eq am_refl am_refl) (hm_pair_single w two.1 q uv'))

theorem hc_next (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G)
    (first : HCLink Q e o F R N F' R' N' S U U') (uv : HOAction Q e o F R U V)
    (uv' : HOAction Q e o F' R' U' V') : HCLink Q e o F R N F' R' N' S V V' := by
  refine ⟨hc_stable w one first.1 uv,hc_stable w two first.2.1 uv',?_⟩
  intro h sh y v c atY atV pos
  obtain ⟨_,atX,_⟩ := hc_get w one first.1.1 sh
  obtain ⟨_,atU,_⟩ := hc_get w two first.2.1.1 sh
  exact packet_commute w (hc_step w one uv atX atY)
    (first.2.2 h sh _ _ c atX atU pos) (hc_step w two uv' atU atV)

/-- The relation on the two graphs must be tested on the same
    observers before and after every step. -/
def HCBridge (Q : X → X → Prop) (e o : X)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X)))
    {β : Type} (I' : β → Prop) (F' : (β → X → Prop) → X → Prop)
    (R' : (β → X) → (β → X) → Prop) (N' : (X × (β → X)) × (X × (β → X))) (S : X → Prop) : Prop :=
  (∀ U, HCSpan Q e o F R N S U → ∃ U', HCLink Q e o F R N F' R' N' S U U') ∧
  (∀ U', HCSpan Q e o F' R' N' S U' → ∃ U, HCLink Q e o F R N F' R' N' S U U') ∧
  ∀ U U', HCLink Q e o F R N F' R' N' S U U' →
    HCLink Q e o F' R' N' F R N S U' U ∧
    (∀ V', HCLink Q e o F R N F' R' N' S U V' → HKSame Q e o I' U' V') ∧
    (∀ V, HCLink Q e o F R N F' R' N' S V U' → HKSame Q e o I U V) ∧
    (∀ V V', HCLink Q e o F R N F' R' N' S V V' → ∀ x y, HTPair Q e o F U V x →
      HTPair Q e o F' U' V' y → SameRow Q x y) ∧
    ∀ V V', HOAction Q e o F R U V → HOAction Q e o F' R' U' V' → HCLink Q e o F R N F' R' N' S V V'

theorem hc_bridge (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G) :
    HCBridge Q e o I F R N I' F' R' N' S := by
  refine ⟨fun _ => hc_forward w one two,?_,?_⟩
  · intro U' span
    obtain ⟨U,back⟩ := hc_forward w two one span
    exact ⟨U,hc_back w two one back⟩
  intro U U' first
  have back := hc_back w one two first
  exact ⟨back,fun _ => hc_determined w one two first,
    fun _ other => hc_determined w two one back (hc_back w one two other),
    fun _ _ second _ _ => hc_pair w one two first second,fun _ _ => hc_next w one two first⟩

#print axioms hc_pair
#print axioms hc_next
#print axioms HCBridge
#print axioms hc_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
