import BranchFollowDepth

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

/-- Keeping just the factors in the products queried on one
    path preserves that path and its result. With every input
    rejecting, those factors cover precisely the complement of
    the returned parent. -/
theorem branch_visited (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
        (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
    let driven := fun n d R Y H =>
      ∀ P : X → X → (X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ j k A, SameRow Q j o → SameRow Q k e → SameViews Q A →
          P j k A (fun _ => A) (fun _ _ => ¬ Q e e)) →
        (∀ i j k l A S T B V W J L,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
          SameViews Q A → root A S → root A T → ¬ equal S T →
          emptyOn k S B → P i k S V J → P i k T W L →
          P j l A (fun F => choose (B F) (W F) (V F))
            (fun F U => level k S U ∨ (B F ∧ L F U) ∨ (¬ B F ∧ J F U))) →
        P n d R Y H
    let off := fun _ : X → X → Prop => ¬ Q e e
    let covers := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop)
        (H : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      (∀ F U, H F U → level d R U) ∧
      (∀ F G, binary d R F → binary d R G →
        (∀ U, H F U → (F U ↔ G U)) → equal (Y F) (Y G) ∧ ∀ U, H F U ↔ H G U) ∧
      ∀ U, H off U ↔ level d R U ∧ ¬ equal (Y off) U
    ∀ n d R Y H, driven n d R Y H → covers d R Y H := by
  intro equal move stage level stable binary root choose finds emptyOn driven off covers
  intro n d R Y H path
  have all : driven n d R Y H ∧ covers d R Y H := by
    refine path (fun i k A V J => driven i k A V J ∧ covers k A V J) ?_ ?_
    · intro i k A io ke a
      have leaf := branch_leaf_row w ee k ke A a
      exact ⟨fun _ base _ => base _ _ _ io ke a,fun _ _ h => (h ee).elim,
        fun _ _ _ _ _ => ⟨fun _ _ => Iff.rfl,fun _ => Iff.rfl⟩,
        fun U => ⟨fun h => (h ee).elim,fun p => (p.2 ((leaf U).mp p.1)).elim⟩⟩
    intro i j k l A S T B V W J L hi ij hk kk a s z diff test left right
    have cut := branch_two_halves w ee k l hk kk A S T a s z diff
    have sl (U : X → X → Prop) (u : level k S U) := (cut U).1.mpr (.inl u)
    have sr (U : X → X → Prop) (u : level k T U) := (cut U).1.mpr (.inr u)
    have lf (F : (X → X → Prop) → Prop) (f : binary l A F) : binary k S F :=
      ⟨f.1,fun U u => f.2 U (sl U u)⟩
    have rf (F : (X → X → Prop) → Prop) (f : binary l A F) : binary k T F :=
      ⟨f.1,fun U u => f.2 U (sr U u)⟩
    have gate (F : (X → X → Prop) → Prop) := branch_gate X (B F) (B F) (W F) (V F) Q Q
    refine ⟨fun P base fork => fork i j k l A S T B V W J L hi ij hk kk a s z diff test
      (left.1 P base fork) (right.1 P base fork),?_,?_,?_⟩
    · rintro F U (u|⟨_,u⟩|⟨_,u⟩)
      · exact sl U u
      · exact sr U (right.2.1 F U u)
      exact sl U (left.2.1 F U u)
    · intro F G f g seen
      have cmp := branch_empty_agreement Q e o k S B test F G (lf F f) (lf G g)
        (fun U u => seen U (.inl u))
      rcases (test F (lf F f)).1 with go|stay
      · have next := cmp.mp go
        obtain ⟨eq,vis⟩ := right.2.2.1 F G (rf F f) (rf G g)
          (fun U u => seen U (.inr (.inl ⟨go,u⟩)))
        refine ⟨fun x y => ((gate F).1 go x y).trans
          ((eq x y).trans ((gate G).1 next x y).symm),?_⟩
        intro U
        constructor
        · rintro (u|⟨_,u⟩|⟨h,_⟩)
          · exact .inl u
          · exact .inr (.inl ⟨next,(vis U).mp u⟩)
          exact (h go).elim
        rintro (u|⟨_,u⟩|⟨h,_⟩)
        · exact .inl u
        · exact .inr (.inl ⟨go,(vis U).mpr u⟩)
        exact (h next).elim
      have stop := fun p => stay (cmp.mpr p)
      obtain ⟨eq,vis⟩ := left.2.2.1 F G (lf F f) (lf G g)
        (fun U u => seen U (.inr (.inr ⟨stay,u⟩)))
      refine ⟨fun x y => ((gate F).2.1 stay x y).trans
        ((eq x y).trans ((gate G).2.1 stop x y).symm),?_⟩
      intro U
      constructor
      · rintro (u|⟨h,_⟩|⟨_,u⟩)
        · exact .inl u
        · exact (stay h).elim
        exact .inr (.inr ⟨stop,(vis U).mp u⟩)
      rintro (u|⟨h,_⟩|⟨_,u⟩)
      · exact .inl u
      · exact (stop h).elim
      exact .inr (.inr ⟨stay,(vis U).mpr u⟩)
    have zero (C : X → X → Prop) : binary k C off :=
      ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
    have go := (test off (zero S)).2.1.mpr (fun h => h.elim (fun _ p => p.2 ee))
    have eq := (gate off).1 go
    have woff := ((branch_follow w ee _ _ _ _ _ right.1).1 off (zero T)).1
    intro U
    constructor
    · rintro (u|⟨_,u⟩|⟨h,_⟩)
      · exact ⟨sl U u,fun p => (cut U).2 u (branch_change Q e o k T _ _ woff
          (fun x y => (eq x y).symm.trans (p x y)))⟩
      · obtain ⟨v,ne⟩ := (right.2.2.2 U).mp u
        exact ⟨sr U v,fun p => ne (fun x y => (eq x y).symm.trans (p x y))⟩
      exact (h go).elim
    rintro ⟨u,no⟩
    rcases (cut U).1.mp u with x|x
    · exact .inl x
    exact .inr (.inl ⟨go,(right.2.2.2 U).mpr
      ⟨x,fun h => no (fun i j => (eq i j).trans (h i j))⟩⟩)
  exact all.2

#print axioms branch_visited
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
