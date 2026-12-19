import BranchWalkLayers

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

/-- Replace every reading obtained from the new output by a reading
    of its first input. Agreement on the second input then suffices
    for all of these replacements together. -/
theorem branch_reuse_bundle (Q : X → X → Prop) (e o : X) :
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
    let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
          rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
          P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
    ∀ d R k (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop)
        (Y Z V : ((X → X → Prop) → Prop) → X → X → Prop),
      L Y → combines d R Y Z V →
        ∀ H, bundle (put d R L V) k H → ∃ J, bundle L k J ∧
          ∀ F G, binary d R F → binary d R G → J F G → equal (Z F) (Z G) → H F G := by
  intro equal move stage level stable binary derives put combines bundle
  intro d R k L Y Z V y law H pack
  refine pack (fun i D => ∃ J, bundle L i J ∧
    ∀ F G, binary d R F → binary d R G → J F G → equal (Z F) (Z G) → D F G) ?_ ?_
  · intro i io
    exact ⟨fun _ _ => Q e e,fun _ empty _ => empty i io,fun _ _ _ _ h _ => h⟩
  intro i j D U hi step u prev
  obtain ⟨J,old,read⟩ := prev
  have swap : ∃ A, L A ∧ ∀ F G, binary d R F → binary d R G →
      equal (A F) (A G) → equal (Z F) (Z G) → equal (U F) (U G) := by
    rcases u with here|via
    · exact ⟨U,here,fun _ _ _ _ same _ => same⟩
    exact ⟨Y,y,fun F G f g a b => via F G f g (law F G f g a b)⟩
  obtain ⟨A,a,use⟩ := swap
  exact ⟨fun F G => J F G ∧ equal (A F) (A G),
    fun P empty add => add i j J A hi step a (old P empty add),
    fun F G f g h z => ⟨read F G f g h.1 z,use F G f g h.2 z⟩⟩

#print axioms branch_reuse_bundle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
