import BranchJoinBundle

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

/-- Append a continuation to a sequence of joins. All earlier
    tables remain available when the continuation begins. -/
theorem branch_join_append (w : rw_marked Q e o f M D P) :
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
    ∀ d R k L W, joins d R k L W →
      ∀ (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) i V, (∀ Y, L Y → S Y) → rc_count Q e o i →
        (∀ T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ Y, S Y → T Y) → T W → joins d R i T V) →
        ∃ h, IntrinsicSum Q i k h ∧ joins d R h S V := by
  intro equal move stage level stable binary derives put combines joins d R k L W path
  refine path (fun k L W => ∀ (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) i V,
    (∀ Y, L Y → S Y) → rc_count Q e o i →
    (∀ T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ Y, S Y → T Y) → T W → joins d R i T V) →
    ∃ h, IntrinsicSum Q i k h ∧ joins d R h S V) ?_ ?_
  · intro j L W zero v S i V inc _ cont
    exact ⟨i,(rc_add_zero w zero).mpr am_refl,cont S (fun _ s => s) (inc W v)⟩
  intro a b L Y Z B U ha step y z pair ih S i V inc hi cont
  have grow (D : (((X → X → Prop) → Prop) → X → X → Prop)) (x : put d R L B D) : put d R S B D := by
    rcases x with l|t
    · exact .inl (inc D l)
    exact .inr t
  have after (T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (large : ∀ D, put d R S B D → T D) (u : T U) :
      joins d R i T V :=
    cont T (fun D s => large D (.inl s)) u
  obtain ⟨h,sum,run⟩ := ih (put d R S B) i V grow hi after
  obtain ⟨j,next⟩ := (an_group w).reversible.toProbeSum.total h e
  refine ⟨j,(rc_add_step w step sum).mpr next,?_⟩
  intro P base join
  exact join h j S Y Z B V (branch_add w hi ha sum) next (inc _ y) (inc _ z) pair (run P base join)

#print axioms branch_join_append
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
