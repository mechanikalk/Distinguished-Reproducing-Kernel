import HKTrace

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

variable {U V Y Z : (X × (α → X)) × (X × (α → X))}

variable {ν : α}

/-- On one fixed graph the visible condition at a scalar is also
    sufficient at any other scalar of the same square. The lifted
    responses are obtained by testing the original trial again. -/
theorem hk_reflect (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ready : HKReady Q e o I F ι A) (mid : I ν) (hi : Turn Q e o i)
    (vis : HKVisible Q e o I ν U) (ev : HKEigen Q e o F (A o o) h U V)
    (hh : am_mul Q e o h h q) (gg : am_mul Q e o g g q) :
    ∃ Y Z, HKVisible Q e o I ν Y ∧ HKEigen Q e o F (A o o) g Y Z ∧
      (¬ SameRow Q h g → ∃ m, HTPair Q e o F U Y m ∧ SameRow Q m o) := by
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨z,qz,_⟩ := (an_group w).inverse q
  obtain ⟨_,em,ii⟩ := hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em qz)
  obtain ⟨φ,ρ,mem,axis,live,old⟩ := hk_normal w ready mid vis ev
  have mode := ht_recover w k' l' ready.1 dd hh qz mem ⟨ν,mid,live⟩ old
  obtain ⟨k,next⟩ := ht_lift w k' l' ready.1 dd gg qz mode
  obtain ⟨vy,act⟩ := hk_observe w ready.1 mem axis live next
  refine ⟨_,_,vy,act,?_⟩
  intro diff
  obtain ⟨m,pair⟩ := ht_pair_total w ready.1 (ho_valid ev.1.1) (ho_valid act.1.1)
  exact ⟨m,pair,ht_orthogonal w ready.1 (hk_full w ready.1 ev).1 next diff pair⟩

/-- Two distinct visible states for a single realization of one word. -/
def HKBoth (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q h g : X) : Prop :=
  ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
    (A : X → X → (α → X) → (α → X) → Prop) (U V Y Z : (X × (α → X)) × (X × (α → X))) (m : X),
    HKWord Q e o K L i q W ∧ HKFamily Q e o K L W I F ι ν A ∧ HKLaw Q e o I F (A o o) ∧
    HKVisible Q e o I ν U ∧ HKEigen Q e o F (A o o) h U V ∧
    HKVisible Q e o I ν Y ∧ HKEigen Q e o F (A o o) g Y Z ∧
    ¬ SameRow Q h g ∧ HTPair Q e o F U Y m ∧ SameRow Q m o

theorem hk_both (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (val : HKEndpoint Q e o K L i x h)
    (hh : am_mul Q e o h h q) (gg : am_mul Q e o g g q) (diff : ¬ SameRow Q h g) :
    HKBoth Q e o K L i x h g := by
  obtain ⟨W,α,I,F,j,k,A,word,fam,U,V,vis,ev⟩ := val
  obtain ⟨Y,Z,vy,act,orth⟩ := hk_reflect w k' l' fam.1 fam.2.1 hi vis ev hh gg
  obtain ⟨m,pair,blank⟩ := orth diff
  exact ⟨W,α,I,F,j,k,A,U,V,Y,Z,m,word,fam,hk_law w fam.1,vis,ev,vy,act,diff,pair,blank⟩

#print axioms hk_reflect
#print axioms HKBoth
#print axioms hk_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
