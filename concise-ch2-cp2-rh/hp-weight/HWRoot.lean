import HWZero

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

/-- The endpoint alone need not determine an order. Retain the
    actual sequence and graph that produce both v and t. -/
def HWRoot (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q z v t s : X) : Prop :=
  ∃ (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))),
    HVSequence Q e o i q C ∧ HVCopy Q e o K L i q C W I F ι A B ∧
    HQTwin Q e o I F ι A J H N ∧
    (∃ u a b a₁ b₁ a₂ b₂, C z z u a v b a₁ b₁ a₂ b₂ ∧
      IntrinsicSum Q u b o ∧ IntrinsicSum Q a₁ b₂ t) ∧
    HWZero Q e o i I F ι A J H N z q v t s

variable {a₁ b₁ a₂ b₂ : X}

theorem hw_root (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (rz : Aligned Q e z)
    (walk : HVWalk Q e o i z q u a v b a₁ b₁ a₂ b₂)
    (zero : IntrinsicSum Q u b o) (coeff : IntrinsicSum Q a₁ b₂ t) :
    ∃ s, am_mul Q e o t s v ∧ HWRoot Q e o K L i q z v t s := by
  obtain ⟨C,seq,path⟩ := hv_sequence walk
  rcases hv_copy w hi k' l' seq with ⟨_,rfl⟩|⟨W,α,I,F,ι,A,B,copy⟩
  · obtain ⟨rfl,_,_,rfl,_⟩ := path
    exact (ri_two_live w zero am_refl).elim
  obtain ⟨J,H,N,twin⟩ := hq_twin w copy.1
  obtain ⟨s,hit⟩ := hw_zero w k' l' hi seq copy twin rz path zero coeff
  obtain ⟨_,_,_,_,_,_,_,_,ts,_⟩ := id hit
  exact ⟨s,ts,C,W,α,I,F,ι,A,B,J,H,N,seq,copy,twin,⟨u,a,b,a₁,b₁,a₂,b₂,path,zero,coeff⟩,hit⟩

theorem hw_found (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (rz : Aligned Q e z) :
    HVCoefficient Q e o i z q o t ↔ ∃ v s, HWRoot Q e o K L i q z v t s := by
  constructor
  · rintro ⟨_,_,v,_,_,_,_,_,walk,zero,coeff⟩
    obtain ⟨s,_,hit⟩ := hw_root w k' l' hi rz walk zero coeff
    exact ⟨v,s,hit⟩
  rintro ⟨v,s,C,_,_,_,_,_,_,_,_,_,_,seq,_,_,⟨u,a,b,a₁,b₁,a₂,b₂,path,zero,coeff⟩,_⟩
  exact ⟨u,a,v,b,a₁,b₁,a₂,b₂,hv_diagonal seq path,zero,coeff⟩

#print axioms HWRoot
#print axioms hw_root
#print axioms hw_found
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
