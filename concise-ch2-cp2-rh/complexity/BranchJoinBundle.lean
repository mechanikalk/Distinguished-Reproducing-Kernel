import BranchReuseBundle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Each binary join can introduce at most one further required
    input. The same intermediate can be used by any number of later
    joins. A reading of both inputs can also be retained verbatim. -/
theorem branch_join_bundle (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let joins := fun d R k L W =>
      ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
        (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
        P k L W
    let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
          rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
          P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
    ∀ d R k L W, joins d R k L W → rc_count Q e o k ∧
      ∀ h, IntrinsicSum Q k e h → ∃ H, bundle L h H ∧
        ∀ F G, binary d R F → binary d R G → H F G → equal (W F) (W G) := by
  intro equal move stage level stable binary derives put combines joins bundle d R k L W build
  refine build (fun i S V => rc_count Q e o i ∧
    ∀ h, IntrinsicSum Q i e h → ∃ H, bundle S h H ∧
      ∀ F G, binary d R F → binary d R G → H F G → equal (V F) (V G)) ?_ ?_
  · intro i S V zero v
    refine ⟨rc_null zero,?_⟩
    intro h step
    exact ⟨fun F G => Q e e ∧ equal (V F) (V G),
      fun _ empty add => add i h _ V (rc_null zero) step v (empty i zero),
      fun _ _ _ _ both => both.2⟩
  intro i j S Y Z V U hi step y z law ih
  have hj := rc_succ hi step
  refine ⟨hj,?_⟩
  intro h next
  obtain ⟨H,pack,read⟩ := ih.2 j step
  obtain ⟨J,old,back⟩ := branch_reuse_bundle Q e o d R j S Y Z V y law H pack
  refine ⟨fun F G => J F G ∧ equal (Z F) (Z G),
    fun P empty add => add j h J Z hj next z (old P empty add),?_⟩
  exact fun F G f g p => read F G f g (back F G f g p.1 p.2)

#print axioms branch_join_bundle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
