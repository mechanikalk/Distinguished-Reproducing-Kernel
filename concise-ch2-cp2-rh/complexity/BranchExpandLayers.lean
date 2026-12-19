import BranchJoinTwo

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

/-- Expanding both sides of each simultaneous layer gives
    a sequence. The successor of its length is the recovered
    doubling power, independently of repeated uses of a table. -/
theorem branch_expand_layers (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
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
    let layers := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Y, SameRow Q i o → initial d R Y → P i Y) →
        (∀ i j Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          combines d R Y Z V → P i Y → P i Z → P j V) → P h W
    ∀ t, IntrinsicSum Q e e t → ∀ d R h W, layers d R h W →
      rc_count Q e o h ∧ ∀ b, rpow_at Q e o t h b →
        ∃ j, rc_count Q e o j ∧ IntrinsicSum Q j e b ∧ joins d R j (initial d R) W := by
  intro equal move stage level stable binary fixedAt initial derives put combines joins layers
  intro t two d R h W tree
  have ht := an_sum_axis w am_unit am_unit two
  refine tree (fun i V => rc_count Q e o i ∧ ∀ b, rpow_at Q e o t i b →
    ∃ j, rc_count Q e o j ∧ IntrinsicSum Q j e b ∧ joins d R j (initial d R) V) ?_ ?_
  · intro i Y io y
    refine ⟨rc_null io,?_⟩
    intro b pow
    have eb := rpow_congr w (rpow_zero ht) pow am_refl (am_rev io)
    exact ⟨o,rc_null am_refl,an_swap w ((rc_add_zero w am_refl).mpr eb),
      fun _ base _ => base o _ Y am_refl y⟩
  intro i j Y Z V hi step comb left right
  refine ⟨rc_succ hi step,?_⟩
  intro b pow
  obtain ⟨a,_,prior,_⟩ := rpow_total w ht hi
  obtain ⟨x,tx,_⟩ := am_total w ht a
  have xb := rpow_congr w (rpow_succ prior step tx) pow am_refl am_refl
  have aa := ad_right w (an_group w) two am_one_left am_one_left (am_move w tx am_refl am_refl xb)
  obtain ⟨p,hp,pa,l⟩ := left.2 a prior
  obtain ⟨q,hq,qa,r⟩ := right.2 a prior
  exact branch_join_two w d R _ p q a a b hp hq pa qa aa Y Z V l r comb

#print axioms branch_expand_layers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
