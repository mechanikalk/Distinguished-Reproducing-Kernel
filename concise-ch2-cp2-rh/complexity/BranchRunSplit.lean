import BranchRunLeaf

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

/-- Form the requested table, ask its question and follow one
    continuation. The other continuation contributes no steps
    along this path. Earlier tables remain available. -/
theorem branch_run_split (w : rw_marked Q e o f M D P) :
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
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let runs := fun d R k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
        (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → reads d R M B → P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j b S V) → P k h L W
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let joins := fun d R k L W =>
      ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
        (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
        P k L W
    let possible := fun d R k h W =>
      ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ U, initial d R U → S U) → runs d R k h S W
    let forkAt := fun d R (B : ((X → X → Prop) → Prop) → Prop)
        (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    ∀ d R k M, joins d R k (initial d R) M →
      ∀ B, reads d R M B → ∀ i j a b s,
        rc_count Q e o i → IntrinsicSum Q i e j →
        rc_count Q e o a → IntrinsicSum Q a e b → IntrinsicSum Q j k s →
        ∀ Y Z V, possible d R i a Y → possible d R i a Z → forkAt d R B Y Z V →
          possible d R s b V := by
  intro equal move stage level stable binary derives put combines reads runs fixedAt initial joins
  intro possible forkAt
  intro d R k M build B read i j a b s hi step ha next sum Y Z V left right law S inc
  have finish (T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (more : ∀ W, S W → T W) (m : T M) :
      runs d R j b T V := by
    have ready : ∀ W, initial d R W → T W := fun W v => more W (inc W v)
    intro P leaf join ask
    exact ask i j a b T M B Y Z V hi step ha next m read
      (left T ready P leaf join ask) (right T ready P leaf join ask) law
  obtain ⟨l,add,out⟩ := branch_run_append w d R k _ M build S j b V inc (rc_succ hi step) finish
  exact branch_run_row w d R l b S V out s b ((an_group w).single add sum) am_refl

#print axioms branch_run_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
