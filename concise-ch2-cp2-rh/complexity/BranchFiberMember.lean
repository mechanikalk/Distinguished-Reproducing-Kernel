import BranchFiberBoolean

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

/-- Decide membership in the common set by testing for a conflicting
    representative in the recovered input archive. No enumeration of
    the ambient type or dichotomy on arbitrary predicates is needed. -/
theorem branch_fiber_member (Q : X → X → Prop) (e o : X) :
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
    let regular := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → binary m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let tested := fun d R (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) ∨ ¬ equal (Y F) (Y G)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    ∀ d R, resolves d R → ∀ m S V, regular d R m S V →
      clear d R (fun F => finds m S (V F)) →
      ∀ Y, visible d R Y → tested d R Y →
      ∀ F, binary d R F → binary m S (common d R m S V Y F) := by
  intro equal move stage level stable binary sameOn finds regular visible tested clear resolves
  intro common
  intro d R resolve m S V reg hit Y seen test F f
  constructor
  · intro A B eq
    exact ⟨fun use G g same yes => ((reg.1 G g).1 A B eq).mp (use G g same yes),
      fun use G g same yes => ((reg.1 G g).1 A B eq).mpr (use G g same yes)⟩
  intro A a
  let bad := fun G => equal (Y F) (Y G) ∧ finds m S (V G) ∧ ¬ V G A
  have clearBad : clear d R bad := by
    constructor
    · intro G g
      rcases test F G f g with eq|diff
      · rcases hit.1 G g with yes|no
        · rcases (reg.1 G g).2 A a with y|n
          · exact .inr (fun z => z.2.2 y)
          exact .inl ⟨eq,yes,n⟩
        exact .inr (fun z => no z.2.1)
      exact .inr (fun z => diff z.1)
    intro G H g h same
    have eq := seen G H g h same
    have yes := hit.2 G H g h same
    have law := reg.2 G H g h same A a
    exact ⟨fun z => ⟨fun i j => (z.1 i j).trans (eq i j),yes.mp z.2.1,
      fun ok => z.2.2 (law.mpr ok)⟩,
      fun z => ⟨fun i j => (z.1 i j).trans (eq i j).symm,yes.mpr z.2.1,
      fun ok => z.2.2 (law.mp ok)⟩⟩
  rcases resolve bad clearBad with ⟨G,g,eq,yes,no⟩|none
  · exact .inr (fun ok => no (ok G g eq yes))
  refine .inl ?_
  intro G g eq yes
  rcases (reg.1 G g).2 A a with y|n
  · exact y
  exact (none ⟨G,g,eq,yes,n⟩).elim

#print axioms branch_fiber_member
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
