import HKCell
import HKIndex

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {S₀ : ((X → X → X) × α × β) → Prop}
variable {H : (((X → X → X) × α × β) → X → Prop) → X → Prop}
variable {Φ Ρ : ((X → X → X) × α × β) → X}

/-- Both pieces use the same value at the shared vertex. -/
def HKJoin {X α β : Type} (ι : α) (κ : β)
    (A : X → X → (α → X) → (α → X) → Prop)
    (B : X → X → (β → X) → (β → X) → Prop)
    (x y : X) (Φ Ρ : ((X → X → X) × α × β) → X) : Prop :=
  ∃ μ, A x μ (fun j => Φ (HKLeft κ j)) (fun j => Ρ (HKLeft κ j)) ∧
       B μ y (fun j => Φ (HKRight ι j)) (fun j => Ρ (HKRight ι j))

/-- Restriction of a combined table to either side is the original table. -/
def HKPut {X α β : Type} (φ : α → X) (ψ : β → X) (j : (X → X → X) × α × β) : X :=
  j.1 (φ j.2.1) (ψ j.2.2)

def HKCover {X α β : Type} (I : α → Prop) (J : β → Prop) (ι : α) (κ : β)
    (S : ((X → X → X) × α × β) → Prop) : Prop :=
  ∀ j, S j ↔ (∃ i, I i ∧ j = HKLeft κ i) ∨ (∃ i, J i ∧ j = HKRight ι i)

def HKSplit (Q : X → X → Prop) {α β : Type} (ι : α) (κ : β)
    (F : (α → X → Prop) → X → Prop) (G : (β → X → Prop) → X → Prop)
    (H : (((X → X → X) × α × β) → X → Prop) → X → Prop) : Prop :=
  ∀ u t, H u t ↔ ∃ a b, F (fun i => u (HKLeft κ i)) a ∧
    G (fun i => u (HKRight ι i)) b ∧ IntrinsicSum Q a b t

theorem hk_head (one : HKHead Q ι A) (two : HKHead Q κ B) :
    HKHead Q (HKLeft κ ι) (HKJoin ι κ A B) := by
  rintro x y Φ Ρ ⟨μ,left,right⟩
  exact ⟨(one _ _ _ _ left).1,fun z yz => ⟨μ,left,(two _ _ _ _ right).2 z yz⟩⟩

theorem hk_axis (cover : HKCover I J ι κ S₀) :
    HKAxis Q e S₀ Φ ↔
      HKAxis Q e I (fun j => Φ (HKLeft κ j)) ∧ HKAxis Q e J (fun j => Φ (HKRight ι j)) := by
  constructor
  · intro h
    exact ⟨fun j hj => h _ ((cover _).mpr (.inl ⟨j,hj,rfl⟩)),
      fun j hj => h _ ((cover _).mpr (.inr ⟨j,hj,rfl⟩))⟩
  rintro ⟨a,b⟩ j hj
  rcases (cover j).mp hj with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact a i hi
  exact b i hi

/-- The shared test ranges over the entire plane. The two existential
    tables combine without any selection of representatives. -/
theorem hk_glue (split : HKSplit Q ι κ F G H)
    (one : HKRep Q e o K L d F A (fun j => Φ (HKLeft κ j)) (fun j => Ρ (HKLeft κ j)) C)
    (two : HKRep Q e o K L d G B (fun j => Φ (HKRight ι j)) (fun j => Ρ (HKRight ι j)) E) :
    HKRep Q e o K L d H (HKJoin ι κ A B) Φ Ρ (JoinForm Q C E) := by
  intro ξ η t
  constructor
  · rintro ⟨μ,a,b,ca,eb,ab⟩
    obtain ⟨ψ,σ,left,l⟩ := (one ξ μ a).mp ca
    obtain ⟨φ,ρ,right,r⟩ := (two μ η b).mp eb
    exact ⟨HKPut ψ φ,HKPut σ ρ,⟨μ,left,right⟩,(split _ t).mpr ⟨a,b,l,r,ab⟩⟩
  rintro ⟨Ψ,Ω,⟨μ,left,right⟩,sum⟩
  unfold HKSum at sum
  obtain ⟨a,b,l,r,ab⟩ := (split _ t).mp sum
  exact ⟨μ,a,b,(one ξ μ a).mpr ⟨_,_,left,l⟩,(two μ η b).mpr ⟨_,_,right,r⟩,ab⟩

#print axioms HKJoin
#print axioms HKPut
#print axioms HKCover
#print axioms HKSplit
#print axioms hk_head
#print axioms hk_axis
#print axioms hk_glue
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
