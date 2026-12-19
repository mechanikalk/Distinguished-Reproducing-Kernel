import BranchUnitBit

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

/-- Each entry may consult a different parent, even on different
    inputs. Returning a table of the supplied form forces a common
    parent for every entry on all inputs, including blank returns. -/
theorem branch_supplied_cells (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    ∀ d R W, supplied d R W → (cells d R W ↔ ∃ A, level d R A ∧ fixedAt d R W A) := by
  intro equal move stage level stable binary blank named fixedAt cells supplied d R W form
  let localAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) F A =>
      ∀ G, binary d R G → (F A ↔ G A) → equal (W F) (W G)
  constructor
  · intro test
    have coord (i j : X) : ∃ A, level d R A ∧
        ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j) := by
      let V := fun (F : (X → X → Prop) → Prop) (_ _ : X) => W F i j
      have loc : ∀ F, binary d R F → ∃ A, level d R A ∧ localAt d R V F A := by
        intro F f
        obtain ⟨A,a,h⟩ := test F f i j
        exact ⟨A,a,fun G g s _ _ => h G g s⟩
      obtain ⟨A,a,h⟩ := (branch_fixed_coordinate w ee d R V).mp loc
      exact ⟨A,a,fun F G f g s => h F G f g s e e⟩
    have live (E : (X → X → Prop) → Prop) (z : binary d R E) (u : SameViews Q (W E)) :
        ∃ A, level d R A ∧ fixedAt d R W A := by
      obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee u
      obtain ⟨A,a,keeps⟩ := test E z e j
      have whole : localAt d R W E A := by
        intro F f h
        have entry := (keeps F f h).mp hit
        rcases form F f with ok|empty
        · exact (pin e j hit _ ok).mp entry
        exact (empty e j entry).elim
      refine ⟨A,a,?_⟩
      intro F G f g agree i k
      obtain ⟨B,b,dep⟩ := coord i k
      rcases (branch_table_test w ee d R A a).2 B b with ab|apart
      · exact dep F G f g ((f.1 A B ab).symm.trans (agree.trans (g.1 A B ab)))
      have bridge (H : (X → X → Prop) → Prop) (h : binary d R H) :
          W E i k ↔ W H i k := by
        obtain ⟨Y,Z,y,l,yes,no,other⟩ := branch_set_answer w ee d R A a H h
        rcases z.2 A a with p|p
        · exact (whole Y y ⟨fun _ => yes,fun _ => p⟩ i k).trans
            (dep Y H y h (other B b apart).1)
        exact (whole Z l ⟨fun t => (p t).elim,fun t => (no t).elim⟩ i k).trans
          (dep Z H l h (other B b apart).2)
      exact (bridge F f).symm.trans (bridge G g)
    let on := fun _ : X → X → Prop => Q e e
    let off := fun _ : X → X → Prop => ¬ Q e e
    have pos : binary d R on := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
    have neg : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
    rcases form on pos with u|p
    · exact live on pos u
    rcases form off neg with u|q
    · exact live off neg u
    have none (F : (X → X → Prop) → Prop) (f : binary d R F) : blank (W F) := by
      intro i j hit
      obtain ⟨B,b,dep⟩ := test F f i j
      rcases f.2 B b with t|t
      · exact p i j ((dep on pos ⟨fun _ => ee,fun _ => t⟩).mp hit)
      exact q i j ((dep off neg ⟨fun h => (t h).elim,fun h => (h ee).elim⟩).mp hit)
    obtain ⟨A,a,_⟩ := test off neg e e
    exact ⟨A,a,fun F G f g _ i j =>
      ⟨fun h => (none F f i j h).elim,fun h => (none G g i j h).elim⟩⟩
  rintro ⟨A,a,dep⟩ F f i j
  exact ⟨A,a,fun G g h => dep F G f g h i j⟩

#print axioms branch_supplied_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
