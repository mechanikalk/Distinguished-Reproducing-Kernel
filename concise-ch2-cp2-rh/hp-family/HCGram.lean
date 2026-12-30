import HCSplit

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

/-- An arbitrary column in the double perpendicular reproduces its own
    finite sum against every valid test. -/
theorem hc_expand (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (core : HMCore Q e o F R N U) :
    HCSpan Q e o F R N S U ↔ HCSum Q e o F R N G (HCAt Q e o F R N U) U := by
  refine ⟨?_,hc_span w one⟩
  intro span
  obtain ⟨W,_,pw,whole,same,_⟩ := hc_split w one core
  have eq : HKSame Q e o I W U := by
    apply hc_unique w one pw span
    intro h sh
    obtain ⟨x,read,_⟩ := hc_get w one core sh
    exact ⟨x,x,same h sh _ read,read,am_refl⟩
  refine ⟨core,?_⟩
  intro Y ry
  obtain ⟨t,terms,wy⟩ := whole.2 Y ry
  obtain ⟨_,uy⟩ := ht_pair_total w one.1 (ho_valid core.1) ry
  exact ⟨t,terms,hw_rows w uy (am_rev (hk_pair_change w one.1 eq wy uy))⟩

/-- Record the two readings at h and measure their pairing on the old
    line. The pairing of the full columns is a separate measurement. -/
def HCGram (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N U V : (X × (α → X)) × (X × (α → X))) (h t : X) : Prop :=
  ∃ x y, HCAt Q e o F R N U h x ∧ HCAt Q e o F R N V h y ∧
    HBGram Q e o F R N h x y t

/-- Only the first column must be in the span. The perpendicular
    remainder in the second column is invisible to the first. -/
theorem hc_gram (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (left : HCSpan Q e o F R N S U) (right : HMCore Q e o F R N V) :
    ∃ t, G (HCGram Q e o F R N U V) t ∧ HTPair Q e o F U V t := by
  have idx := one.1
  have whole := (hc_expand w one left.1).mp left
  obtain ⟨t,terms,uv⟩ := whole.2 V (ho_valid right.1)
  refine ⟨t,index_map one.2.2.2.2.1 terms ?_,uv⟩
  rintro h m sh ⟨x,B,read,line,bv⟩
  obtain ⟨y,atV,_⟩ := hc_get w one right sh
  refine ⟨x,y,read,atV,?_⟩
  obtain ⟨C,other,same⟩ := atV
  have rb := ho_valid line.1.1
  have rc := ho_valid other.1.1
  obtain ⟨_,cb⟩ := ht_pair_total w idx rc rb
  obtain ⟨_,bc⟩ := ht_pair_total w idx rb rc
  obtain ⟨_,vb⟩ := ht_pair_total w idx (ho_valid right.1) rb
  exact ⟨B,C,line,other,hw_rows w bc
    (am_star_congr w (ht_pair_star w idx cb bc) (ht_pair_star w idx vb bv)
      (same B x line _ _ cb vb))⟩

/-- Keep the line readings unchanged while discarding any perpendicular
    part. The result is unique by slots. -/
theorem hc_project (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (core : HMCore Q e o F R N U) :
    ∃ W Y, HCSpan Q e o F R N S W ∧ HMCore Q e o F R N Y ∧
      HYPlus Q e o F W Y U ∧ HZCut Q e o F R N S U Y ∧
      (∀ h, S h → ∀ x, HCAt Q e o F R N U h x → HCAt Q e o F R N W h x) ∧
      ∀ V, HCSpan Q e o F R N S V →
        (∀ h, S h → ∀ x, HCAt Q e o F R N U h x → HCAt Q e o F R N V h x) →
        HKSame Q e o I W V := by
  obtain ⟨W,Y,pw,_,same,cy,plus,cut⟩ := hc_split w one core
  refine ⟨W,Y,pw,cy,plus,cut,same,?_⟩
  intro V pv other
  apply hc_unique w one pw pv
  intro h sh
  obtain ⟨x,read,_⟩ := hc_get w one core sh
  exact ⟨x,x,same h sh _ read,other h sh _ read,am_refl⟩

#print axioms hc_expand
#print axioms HCGram
#print axioms hc_gram
#print axioms hc_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
