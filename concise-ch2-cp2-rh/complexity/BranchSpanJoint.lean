import BranchSpanConditional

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

/-- Combining readings preserves exactly the groups of inputs for
    which one witness must work. Splitting a joint value requires
    no extra information about the input. -/
theorem branch_span_joint (Q : X → X → Prop) (e o : X) :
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
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let via := fun d R m S V b =>
      ∃ Y, fits d R b Y ∧ visible d R Y ∧ shared d R m S V Y
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let joint := fun d R m S V b c =>
      ∃ Y, fits d R b Y ∧ visible d R Y ∧ after d R m S V Y c
    let rectangle := fun b c a
        (pack : (X → X → Prop) → (X → X → Prop) → X → X → Prop)
        (left right : (X → X → Prop) → X → X → Prop) =>
      (∀ U V, level b Q U → level c Q V → level a Q (pack U V)) ∧
      (∀ W, level a Q W → level b Q (left W) ∧ level c Q (right W)) ∧
      ∀ U V W, level b Q U → level c Q V → level a Q W →
        (equal (pack U V) W ↔ equal U (left W) ∧ equal V (right W))
    ∀ b c a pack left right, rectangle b c a pack left right →
      ∀ d R m S V, joint d R m S V b c ↔ via d R m S V a := by
  intro equal move stage level stable binary sameOn finds fits visible common shared via together
  intro after joint rectangle
  intro b c a pack left right law d R m S V
  obtain ⟨write,read⟩ := branch_span_compare Q e o b c a pack left right law
  constructor
  · rintro ⟨Y,y,seeY,Z,z,seeZ,both⟩
    refine ⟨fun F => pack (Y F) (Z F),fun F f => law.1 _ _ (y F f) (z F f),?_,?_⟩
    · intro F G f g same
      exact (write _ _ _ _ (y F f) (z F f) (y G g) (z G g)).mpr
        ⟨seeY F G f g same,seeZ F G f g same⟩
    intro F f
    obtain ⟨U,u,ok⟩ := both F f
    refine ⟨U,u,?_⟩
    intro G g eq
    have pair := (write _ _ _ _ (y F f) (z F f) (y G g) (z G g)).mp eq
    exact ok G g pair.1 pair.2
  rintro ⟨W,x,seen,share⟩
  refine ⟨fun F => left (W F),fun F f => (law.2.1 _ (x F f)).1,?_,
    fun F => right (W F),fun F f => (law.2.1 _ (x F f)).2,?_,?_⟩
  · intro F G f g eq
    exact ((read _ _ (x F f) (x G g)).mp (seen F G f g eq)).1
  · intro F G f g eq
    exact ((read _ _ (x F f) (x G g)).mp (seen F G f g eq)).2
  intro F f
  obtain ⟨U,u,ok⟩ := share F f
  exact ⟨U,u,fun G g l r => ok G g ((read _ _ (x F f) (x G g)).mpr ⟨l,r⟩)⟩

#print axioms branch_span_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
