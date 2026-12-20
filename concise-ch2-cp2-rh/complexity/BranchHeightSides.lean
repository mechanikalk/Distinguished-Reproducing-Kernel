import BranchHeightStep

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

/-- Both answers at an eligible parent give definite
    contexts on the original inputs. Replacing that parent by an
    agreeing table leaves the two continuation tests unchanged. -/
theorem branch_height_sides (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let accepted := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → C F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let canGive := fun d R m S V C k => ∃ W, direct d R k W ∧ accepted d R m S V C W
    let yesSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
        (F : (X → X → Prop) → Prop) => C F ∧ F A
    let noSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
        (F : (X → X → Prop) → Prop) => C F ∧ ¬ F A
    let splitsAt := fun d R m S V C i A =>
      canGive d R m S V (yesSide C A) i ∧ canGive d R m S V (noSide C A) i
    ∀ d R C, clear d R C →
      (∀ A, level d R A → clear d R (yesSide C A) ∧ clear d R (noSide C A)) ∧
      ∀ m S V i, stable (splitsAt d R m S V C i) := by
  intro equal move stage level stable binary sameOn finds clear direct
  intro accepted canGive yesSide noSide splitsAt
  intro d R C test
  constructor
  · intro A a
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro F f
      rcases test.1 F f with c|nc
      · rcases f.2 A a with yes|no
        · exact .inl ⟨c,yes⟩
        exact .inr (fun h => no h.2)
      exact .inr (fun h => nc h.1)
    · intro F G f g eq
      have same := test.2 F G f g eq
      exact ⟨fun p => ⟨same.mp p.1,(eq A a).mp p.2⟩,fun p => ⟨same.mpr p.1,(eq A a).mpr p.2⟩⟩
    · intro F f
      rcases test.1 F f with c|nc
      · rcases f.2 A a with yes|no
        · exact .inr (fun h => h.2 yes)
        exact .inl ⟨c,no⟩
      exact .inr (fun h => nc h.1)
    intro F G f g eq
    have same := test.2 F G f g eq
    exact ⟨fun p => ⟨same.mp p.1,fun y => p.2 ((eq A a).mpr y)⟩,
      fun p => ⟨same.mpr p.1,fun y => p.2 ((eq A a).mp y)⟩⟩
  intro m S V i
  have moveSide (A B : X → X → Prop) (eq : equal A B) :
      splitsAt d R m S V C i A → splitsAt d R m S V C i B := by
    rintro ⟨⟨Y,path,left⟩,Z,run,right⟩
    exact ⟨⟨Y,path,fun F f p => left F f ⟨p.1,(f.1 A B eq).mpr p.2⟩⟩,
      Z,run,fun F f p => right F f ⟨p.1,fun h => p.2 ((f.1 A B eq).mp h)⟩⟩
  exact fun A B eq => ⟨moveSide A B eq,moveSide B A (fun x y => (eq x y).symm)⟩

#print axioms branch_height_sides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
