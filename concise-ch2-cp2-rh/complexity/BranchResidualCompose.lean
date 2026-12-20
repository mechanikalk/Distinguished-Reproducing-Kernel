import BranchResidualTest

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

/-- Pack two additional readings into one. Agreement on the first
    component and the original reading forces the pinned value, so
    the second component still gives a common answer. -/
theorem branch_residual_compose (Q : X → X → Prop) (e o : X) :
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
    let rectangle := fun b c a
        (pack : (X → X → Prop) → (X → X → Prop) → X → X → Prop)
        (left right : (X → X → Prop) → X → X → Prop) =>
      (∀ U V, level b Q U → level c Q V → level a Q (pack U V)) ∧
      (∀ W, level a Q W → level b Q (left W) ∧ level c Q (right W)) ∧
      ∀ U V W, level b Q U → level c Q V → level a Q W →
        (equal (pack U V) W ↔ equal U (left W) ∧ equal V (right W))
    ∀ b c a pack left right, rectangle b c a pack left right →
      ∀ d R m S V l Y Z, fits d R l Z → after d R l Q (pinned Z) Y b →
        after d R m S V Z c → after d R m S V Y a := by
  intro equal move stage level stable binary sameOn finds fits visible together after pinned rectangle
  intro b c a pack left right law d R m S V l Y Z z
  rintro ⟨A,x,seeA,first⟩ ⟨B,y,seeB,second⟩
  have write := (branch_span_compare Q e o b c a pack left right law).1
  have hit (F : (X → X → Prop) → Prop) (f : binary d R F) : finds l Q (pinned Z F) :=
    ⟨Z F,z F f,fun _ _ => Iff.rfl⟩
  refine ⟨fun F => pack (A F) (B F),fun F f => law.1 _ _ (x F f) (y F f),?_,?_⟩
  · intro F G f g same
    exact (write _ _ _ _ (x F f) (y F f) (x G g) (y G g)).mpr
      ⟨seeA F G f g same,seeB F G f g same⟩
  intro F f
  obtain ⟨T,_,pin⟩ := first F f
  obtain ⟨U,u,ok⟩ := second F f
  have ft := pin F f (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (hit F f)
  refine ⟨U,u,?_⟩
  intro G g same eq
  have pair := (write _ _ _ _ (x F f) (y F f) (x G g) (y G g)).mp eq
  have gt := pin G g same pair.1 (hit G g)
  exact ok G g (fun i j => (ft i j).trans (gt i j).symm) pair.2

#print axioms branch_residual_compose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
