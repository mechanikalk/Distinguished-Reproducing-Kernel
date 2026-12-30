import HMReturn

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


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {U₀ V₀ Y₀ Z₀ P₀ R₀ T₀ S₀ U₁ V₁ Y₁ Z₁ P₁ R₁ T₁ S₁ U₂ V₂ Y₂ Z₂ : γ → X → Prop}
variable {L₀ L₁ : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop}
variable {𝒞 : (γ → X → Prop) → Prop}

/-- A reading at each member of a family of comparisons. -/
def HNHas {X γ : Type} (Λ : γ → Prop) (U : γ → X → Prop) : Prop :=
  ∀ j, Λ j → ∃ a, U j a

def HNZero (Q : X → X → Prop) (o : X) {γ : Type} (Λ : γ → Prop) (U : γ → X → Prop) : Prop :=
  ∀ j, Λ j → ∀ a, U j a → SameRow Q a o

def HNEq (Q : X → X → Prop) {γ : Type} (Λ : γ → Prop) (U V : γ → X → Prop) : Prop :=
  ∀ j, Λ j → ∀ a b, U j a → V j b → SameRow Q a b

def HNPlus (Q : X → X → Prop) {γ : Type} (U V : γ → X → Prop) (j : γ) (c : X) : Prop :=
  ∃ a b, U j a ∧ V j b ∧ IntrinsicSum Q a b c

def HNTimes (Q : X → X → Prop) (e o a : X) {γ : Type} (U : γ → X → Prop) (j : γ) (b : X) : Prop :=
  ∃ x, U j x ∧ am_mul Q e o a x b

def HNNext {X γ : Type} (δ : γ → γ) (U : γ → X → Prop) (j : γ) (b : X) : Prop :=
  U (δ j) b

theorem hn_plus (w : rw_marked Q e o f M D P) (u : HNHas Λ U₀) (v : HNHas Λ V₀) :
    HNHas Λ (HNPlus Q U₀ V₀) := by
  intro j hj
  obtain ⟨a,ua⟩ := u j hj
  obtain ⟨b,vb⟩ := v j hj
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨c,a,b,ua,vb,ab⟩

theorem hn_times (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (u : HNHas Λ U₀) :
    HNHas Λ (HNTimes Q e o a U₀) := by
  intro j hj
  obtain ⟨x,ux⟩ := u j hj
  obtain ⟨b,ax,_⟩ := am_total w ra x
  exact ⟨b,x,ux,ax⟩

theorem hn_next (step : ∀ j, Λ j → Λ (δ j)) (u : HNHas Λ U₀) : HNHas Λ (HNNext δ U₀) :=
  fun j hj => u _ (step j hj)

/-- Both updates at a single edge. The outgoing discrepancy J
    enters the forward sum and the reverse comparison simultaneously. -/
def HNMove (Q : X → X → Prop) (e o : X) {γ : Type} (Λ : γ → Prop) (δ : γ → γ) (p : X)
    (U H Y J : γ → X → Prop) : Prop :=
  HNHas Λ U ∧ HNHas Λ H ∧ HNHas Λ Y ∧ HNHas Λ J ∧
  ∀ l, Λ l → ∀ u h y j x, U l u → H l h → Y l y → J l j → U (δ l) x →
    ∃ r t v, am_star Q e o p r ∧ am_mul Q e o p j t ∧ IntrinsicSum Q t x h ∧
      am_mul Q e o r u v ∧ IntrinsicSum Q v j y

/-- Concatenation retains both readings at the join. -/
def HNThen {X γ : Type}
    (R S : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop)
    (U H Y J : γ → X → Prop) : Prop :=
  ∃ V G, R U H V G ∧ S V G Y J

/-- The observations that can start at a blank position and return to
    a blank position after one copy. -/
def HNEnd (Q : X → X → Prop) (o : X) {γ : Type} (Λ : γ → Prop)
    (R : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop)
    (B : γ → X → Prop) : Prop :=
  ∃ U H Y J, R U H Y J ∧ HNZero Q o Λ U ∧ HNZero Q o Λ Y ∧ HNEq Q Λ H B

/-- Closure under blank readings, sums, weighting and advancing. -/
def HNClosed (Q : X → X → Prop) (e o : X) {γ : Type} (Λ : γ → Prop) (δ : γ → γ)
    (𝒞 : (γ → X → Prop) → Prop) : Prop :=
  (∀ U, HNZero Q o Λ U → 𝒞 U) ∧
  (∀ U V Y, 𝒞 U → 𝒞 V → HNHas Λ U → HNHas Λ V →
    (∀ l, Λ l → ∀ a b c, U l a → V l b → Y l c → IntrinsicSum Q a b c) → 𝒞 Y) ∧
  (∀ a U V, Aligned Q e a → 𝒞 U → HNHas Λ U →
    (∀ l, Λ l → ∀ x y, U l x → V l y → am_mul Q e o a x y) → 𝒞 V) ∧
  ∀ U, 𝒞 U → 𝒞 (HNNext δ U)

/-- The four operations must preserve runs on the same order. -/
def HNLaw (Q : X → X → Prop) (e o : X) {γ : Type} (δ : γ → γ)
    (R : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop) : Prop :=
  R (fun _ x => x = o) (fun _ x => x = o) (fun _ x => x = o) (fun _ x => x = o) ∧
  (∀ U H Y J V G Z L, R U H Y J → R V G Z L →
    R (HNPlus Q U V) (HNPlus Q H G) (HNPlus Q Y Z) (HNPlus Q J L)) ∧
  (∀ a U H Y J, Aligned Q e a → R U H Y J →
    R (HNTimes Q e o a U) (HNTimes Q e o a H) (HNTimes Q e o a Y) (HNTimes Q e o a J)) ∧
  ∀ U H Y J, R U H Y J → R (HNNext δ U) (HNNext δ H) (HNNext δ Y) (HNNext δ J)

#print axioms HNHas
#print axioms HNZero
#print axioms HNEq
#print axioms HNPlus
#print axioms HNTimes
#print axioms HNNext
#print axioms hn_plus
#print axioms hn_times
#print axioms hn_next
#print axioms HNMove
#print axioms HNThen
#print axioms HNEnd
#print axioms HNClosed
#print axioms HNLaw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
