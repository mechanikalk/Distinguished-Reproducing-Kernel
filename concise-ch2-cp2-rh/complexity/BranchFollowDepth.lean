import BranchFollow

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

/-- A question available on a subtree is available on every
    input definite on the containing tree. -/
theorem branch_questions_restrict (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    ∀ d m R S, (∀ U, level d S U → level m R U) →
      ∀ n Y, asks d S n Y → asks m R n Y := by
  intro equal move stage level stable binary asks d m R S sub n Y path
  have take (F : (X → X → Prop) → Prop) (f : binary m R F) : binary d S F :=
    ⟨f.1,fun U u => f.2 U (sub U u)⟩
  intro P fixed ask
  exact path P fixed (fun i j B V W Z hi ij bit left right eq =>
    ask i j B V W Z hi ij (fun F f => bit F (take F f)) left right (fun F f => eq F (take F f)))

/-- Each visited split contributes one answer. A final test of
    the selected parent supplies the extra answer for the report. -/
theorem branch_follow_depth (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    ∀ name, tags name → ∀ n d R Y H, driven n d R Y H →
      asks d R n Y ∧ ∀ j, IntrinsicSum Q n e j → asks d R j (report name Y) := by
  intro equal move stage level stable binary root choose finds emptyOn driven tags report asks
  intro name tag n d R Y H path
  let rule := fun n d R Y H => driven n d R Y H ∧ asks d R n Y ∧
    ∀ j, IntrinsicSum Q n e j → asks d R j (report name Y)
  have all : rule n d R Y H := by
    refine path rule ?_ ?_
    · intro i k A io ke a
      have here := (branch_leaf_row w ee k ke A a A).mpr (fun _ _ => Iff.rfl)
      have counted := branch_count_row w (rc_null am_refl) (am_rev io)
      refine ⟨fun _ leaf _ => leaf i k A io ke a,fun _ fixed _ => fixed i A io,?_⟩
      intro j step P fixed ask
      refine ask i j (fun F => F A) (fun _ => name A (Q e e)) (fun _ => name A (¬ Q e e))
        _ counted step (fun F f => f.2 A here) (fixed _ _ io) (fixed _ _ io) ?_
      intro F f
      have cmp := tag.2 A A a a (F A)
      exact ⟨fun hit => (cmp (Q e e) (.inl hit) (.inl ee)).mpr
        ⟨fun _ _ => Iff.rfl,fun _ => ee,fun _ => hit⟩,
        fun no => (cmp (¬ Q e e) (.inr no) (.inr (fun h => h ee))).mpr
          ⟨fun _ _ => Iff.rfl,fun p => (no p).elim,fun h => (h ee).elim⟩⟩
    intro i j k l A S T B V W J L hi ij hk kk a s z diff test left right
    have cut := branch_two_halves w ee k l hk kk A S T a s z diff
    have sl (U : X → X → Prop) (u : level k S U) := (cut U).1.mpr (.inl u)
    have sr (U : X → X → Prop) (u : level k T U) := (cut U).1.mpr (.inr u)
    have lf (F : (X → X → Prop) → Prop) (f : binary l A F) : binary k S F :=
      ⟨f.1,fun U u => f.2 U (sl U u)⟩
    have rf (F : (X → X → Prop) → Prop) (f : binary l A F) : binary k T F :=
      ⟨f.1,fun U u => f.2 U (sr U u)⟩
    have bit (F : (X → X → Prop) → Prop) (f : binary l A F) := (test F (lf F f)).1
    let D := fun F => choose (B F) (W F) (V F)
    have gate (F : (X → X → Prop) → Prop) := branch_gate X (B F) (B F) (W F) (V F) Q Q
    have fromS := branch_questions_restrict Q e o k l A S sl
    have fromT := branch_questions_restrict Q e o k l A T sr
    refine ⟨fun P leaf fork => fork i j k l A S T B V W J L hi ij hk kk a s z diff test
      (left.1 P leaf fork) (right.1 P leaf fork),?_,?_⟩
    · intro P fixed ask
      exact ask i j B W V D hi ij bit ((fromT _ _ right.2.1) P fixed ask)
        ((fromS _ _ left.2.1) P fixed ask) (fun F _ => ⟨(gate F).1,(gate F).2.1⟩)
    intro h jh P fixed ask
    refine ask j h B (report name W) (report name V) (report name D)
      (rc_succ hi ij) jh bit ((fromT _ _ (right.2.2 j ij)) P fixed ask)
      ((fromS _ _ (left.2.2 j ij)) P fixed ask) ?_
    intro F f
    have align (U : X → X → Prop) (u : level l A U) (eq : equal (D F) U) :
        equal (name (D F) (F (D F))) (name U (F U)) := by
      have v := branch_change Q e o l A _ _ u (fun x y => (eq x y).symm)
      exact (tag.2 _ _ (branch_last Q e o _ _ _ v) (branch_last Q e o _ _ _ u) _ _
        (f.2 _ v) (f.2 _ u)).mpr ⟨eq,f.1 _ _ eq⟩
    exact ⟨fun hit => align _ (sr _ (((branch_follow w ee _ _ _ _ _ right.1).1 F (rf F f)).1))
      ((gate F).1 hit),fun no => align _ (sl _ (((branch_follow w ee _ _ _ _ _ left.1).1 F (lf F f)).1))
      ((gate F).2.1 no)⟩
  exact all.2

#print axioms branch_questions_restrict
#print axioms branch_follow_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
