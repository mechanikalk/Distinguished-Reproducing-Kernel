import HKRead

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

/-- Keep the same sequence of covers as the displacement varies. -/
def HKWord (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q : X)
    (W : X → X → X → (X → X → X → Prop) → Prop) : Prop :=
  ∀ U : X → (X → X → X → (X → X → X → Prop) → Prop) → Prop,
    (∀ p b, CoverStep Q e (Gaussian Q e o i) e b → am_mul Q e o p e b →
      U b (fun d x y C => C = WeakEdge Q e o K L d p x y)) →
    (∀ a T p b, U a T → CoverStep Q e (Gaussian Q e o i) a b →
      am_mul Q e o p a b → U b (fun d => AppendEdge Q e o K L d p (T d))) →
    U q W

theorem hk_at (word : HKWord Q e o K L i q W) (d : X) : WeakString Q e o K L i d q (W d) := by
  intro U start step
  exact word (fun b T => U b (T d)) start (fun a T p b => step a (T d) p b)

/-- Each old string occurs in such a family. No choice of one word per endpoint. -/
theorem hk_word (path : WeakString Q e o K L i d q T) :
    ∃ W, HKWord Q e o K L i q W ∧ W d = T := by
  refine path (fun q T => ∃ W, HKWord Q e o K L i q W ∧ W d = T) ?_ ?_
  · intro p b cover pe
    exact ⟨fun d x y C => C = WeakEdge Q e o K L d p x y,
      fun _ start _ => start p b cover pe,rfl⟩
  rintro a T p b ⟨W,old,rfl⟩ cover pa
  exact ⟨fun d => AppendEdge Q e o K L d p (W d),
    fun U start step => step a W p b (old U start step) cover pa,rfl⟩

/-- A graph with two free endpoints, a position supplying its left
    input, and freedom to rename the right endpoint. -/
def HKHead (Q : X → X → Prop) {α : Type} (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  ∀ x y φ ρ, A x y φ ρ → SameRow Q (φ ι) x ∧ ∀ z, SameRow Q y z → A x z φ ρ

def HKAxis (Q : X → X → Prop) (e : X) {α : Type} (I : α → Prop) (φ : α → X) : Prop :=
  ∀ i, I i → Aligned Q e (φ i)

/-- Read the two old faces over every position of one graph. -/
def HKSum (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (d : X)
    {α : Type} (F : (α → X → Prop) → X → Prop) (φ ρ ψ σ : α → X) (t : X) : Prop :=
  F (fun j => GraphPair Q e o K L d (ρ j) (φ j) (σ j) (ψ j)) t

/-- Exact range of all test readings, including the two boundary arguments. -/
def HKRep (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (d : X)
    {α : Type} (F : (α → X → Prop) → X → Prop)
    (A : X → X → (α → X) → (α → X) → Prop) (φ ρ : α → X) (C : X → X → X → Prop) : Prop :=
  ∀ ξ η t, C ξ η t ↔ ∃ ψ σ, A ξ η ψ σ ∧ HKSum Q e o K L d F φ ρ ψ σ t

/-- Only the scalar trials have to stay on the axis. Their tests
    range over the whole recovered plane, including all interior values. -/
def HKFit (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (d : X)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (A : X → X → (α → X) → (α → X) → Prop)
    (T : X → X → (X → X → X → Prop) → Prop) : Prop :=
  (∀ x y φ ρ, A x y φ ρ → HKAxis Q e I φ →
    ∃ C, T x y C ∧ HKRep Q e o K L d F A φ ρ C) ∧
  (∀ x y C, Aligned Q e x → T x y C →
    ∃ φ ρ, A x y φ ρ ∧ HKAxis Q e I φ ∧ HKRep Q e o K L d F A φ ρ C)

#print axioms HKWord
#print axioms hk_at
#print axioms hk_word
#print axioms HKHead
#print axioms HKAxis
#print axioms HKSum
#print axioms HKRep
#print axioms HKFit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
