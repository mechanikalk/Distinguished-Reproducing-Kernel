import BranchExecuteRestricted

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

/-- Decode a common answer from the packed pair of readings. The
    decoder preserves agreement even away from the attained inputs. -/
theorem branch_execute_decode (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let rectangle := fun b c a
        (pack : (X → X → Prop) → (X → X → Prop) → X → X → Prop)
        (left right : (X → X → Prop) → X → X → Prop) =>
      (∀ U V, level b Q U → level c Q V → level a Q (pack U V)) ∧
      (∀ W, level a Q W → level b Q (left W) ∧ level c Q (right W)) ∧
      ∀ U V W, level b Q U → level c Q V → level a Q W →
        (equal (pack U V) W ↔ equal U (left W) ∧ equal V (right W))
    ∀ b c a pack left right, rectangle b c a pack left right →
      ∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
      ∀ V, legal d R m S V → ∀ Y Z, fits d R b Y → visible d R Y →
        fits d R c Z → visible d R Z → together d R m S V Y Z →
        ∃ get, coherent get ∧ serves d R m S V (fun F => get (pack (Y F) (Z F))) := by
  intro equal move stage level stable binary sameOn visible admissibleAnswers legal finds rule
  intro serves coherent clear resolves fits together rectangle
  intro b c a pack left right law d R resolve m S s pick select V valid Y Z y seeY z seeZ both
  let W := fun F => pack (Y F) (Z F)
  have fit : fits d R a W := fun F f => law.1 _ _ (y F f) (z F f)
  have write := (branch_span_compare Q e o b c a pack left right law).1
  have seen : visible d R W := by
    intro F G f g same
    exact (write _ _ _ _ (y F f) (z F f) (y G g) (z G g)).mpr
      ⟨seeY F G f g same,seeZ F G f g same⟩
  have criterion := (branch_fiber_indexed w ee d R resolve m S s pick select V valid W seen).1
  refine (criterion (fun F G f g =>
    (branch_table_test w ee a Q (W F) (fit F f)).2 (W G) (fit G g))).mpr ?_
  intro F f
  obtain ⟨U,u,ok⟩ := both F f
  refine ⟨U,u,?_⟩
  intro G g eq
  have pair := (write _ _ _ _ (y F f) (z F f) (y G g) (z G g)).mp eq
  exact ok G g pair.1 pair.2

#print axioms branch_execute_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
