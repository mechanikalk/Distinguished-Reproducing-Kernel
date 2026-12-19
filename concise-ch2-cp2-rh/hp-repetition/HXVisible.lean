import HXCompare
import HXComponents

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
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z S T : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {a₁ b₁ a₂ b₂ : X}

/-- Keep the actual order, the graph built from it, both signs and
    the two measured weights. The signs use the very same first slot. -/
def HXVisible (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i x z a h v t s r y : X) : Prop :=
  ∃ (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))),
    HVSequence Q e o i x C ∧ HVCopy Q e o K L i x C W I F ι A B ∧
    HQTwin Q e o I F ι A J H N ∧
    (∃ u j b a₁ b₁ a₂ b₂, C z z u j v b a₁ b₁ a₂ b₂ ∧
      IntrinsicSum Q u b o ∧ IntrinsicSum Q a₁ b₂ t) ∧
    ∃ l Φ Ρ m, SameRow Q l v ∧ HVReturnPair Q e o I F ι A z x o t l Φ Ρ ∧
      HRSlope Q e o I F ι A H z l Φ m t ∧ HWFirst Q e o J H N ((e,Φ),(o,Ρ)) s ∧
      am_mul Q e o t s v ∧ HXComponents Q e o J H (HKJoin ι ι A A o o) N Φ Ρ a h s r y

theorem hx_visible (w : rw_marked Q e o f M D P)
    (root : HWRoot Q e o K L i x z v t s) (mass : HXMass Q e o a v t s)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z) :
    ∃ r y, HXVisible Q e o K L i x z a h v t s r y ∧
      IntrinsicSum Q r r s ∧ IntrinsicSum Q s y e ∧ ro_real_square Q e o y ∧
      (SameRow Q y o ↔ SameRow Q a e) := by
  obtain ⟨C,W,α,I,F,ι,A,B,J,H,N,seq,copy,twin,path,l,Φ,Ρ,m,lv,pair,slope,first,ts,_,signs⟩ := root
  obtain ⟨_,_,_,_,ae,_⟩ := mass
  obtain ⟨r,y,comp⟩ := hx_components w ae first signs rh ih dd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rr,_,_,_,_,_,_,_,_,_,sy,py,_,_,test,eq⟩ := id comp
  exact ⟨r,y,⟨C,W,α,I,F,ι,A,B,J,H,N,seq,copy,twin,path,l,Φ,Ρ,m,lv,pair,slope,first,ts,comp⟩,
    rr,sy,py,test.trans eq⟩

#print axioms HXVisible
#print axioms hx_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
