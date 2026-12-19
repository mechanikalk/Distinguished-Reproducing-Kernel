import BranchKnownCheck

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

/-- At the first possible depth every table over the unit occurs, and
    two inputs agreeing on the parents cannot have different tables.
    Otherwise one of the two could be omitted without losing a pattern. -/
theorem branch_answer_capacity (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let retains := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    ∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
      ∀ R, SameViews Q R → ∀ W, retains d R W →
        (∀ h c, rpow_at Q e o t h c → fits d R c W → ¬ ro_less Q e o h d) ∧
        (fits d R b W → reflects d R W ∧ ∀ T, outputs d R W T ↔ level b Q T) := by
  intro equal move stage level stable binary sameOn retains fits reflects outputs
  intro t n d b two power count R r W keep
  have hb := (branch_power_cancel w two count).1
  have image := branch_answer_image w ee t n d b two power count R r W keep
  let any := fun _ : X → X → Prop => Q e e
  have all (F : (X → X → Prop) → Prop) (f : binary d R F) :
      ∃ G, binary d R G ∧ sameOn d R F G ∧ any (W G) :=
    ⟨F,f,fun _ _ => Iff.rfl,ee⟩
  constructor
  · intro h c hc bound lt
    obtain ⟨H,size,used⟩ := image any all
    have room := branch_index_level w ee t h c two hc Q (views_self Q)
    refine branch_size_mono w b c hb (branch_power_cancel w two hc).1 H _ size room ?_
      ((branch_depth_order w t h c d b two hc count).mp lt)
    intro T z
    obtain ⟨F,f,_,eq⟩ := used T z
    exact branch_change Q e o c Q _ _ (bound F f) eq
  intro bound
  have room := branch_index_level w ee t d b two count Q (views_self Q)
  have cover (S : (X → X → Prop) → Prop)
      (enough : ∀ F, binary d R F → ∃ G, binary d R G ∧ sameOn d R F G ∧ S (W G))
      (T : X → X → Prop) (t : level b Q T) :
      ∃ F, binary d R F ∧ S (W F) ∧ equal (W F) T := by
    obtain ⟨H,size,used⟩ := image S enough
    have sub (U : X → X → Prop) (u : H U) : level b Q U := by
      obtain ⟨F,f,_,eq⟩ := used U u
      exact branch_change Q e o b Q _ _ (bound F f) eq
    obtain ⟨U,u,ut⟩ := branch_full_subset w b hb H _ size room sub
      (fun A B a l => (branch_table_test w ee b Q A a).2 B l) T t
    obtain ⟨F,f,s,eq⟩ := used U u
    exact ⟨F,f,s,fun i j => (eq i j).trans (ut i j)⟩
  constructor
  · intro F G f g
    refine ⟨keep F G f g,?_⟩
    intro same
    have test := (branch_table_test w ee b Q _ (bound F f)).2
    refine (test _ (bound G g)).resolve_right ?_
    intro diff
    let away := fun T => ¬ equal (W F) T
    have enough (J : (X → X → Prop) → Prop) (j : binary d R J) :
        ∃ V, binary d R V ∧ sameOn d R J V ∧ away (W V) := by
      rcases test _ (bound J j) with hit|miss
      · have agree := keep F J f j hit
        exact ⟨G,g,fun A a => (agree A a).symm.trans (same A a),diff⟩
      exact ⟨J,j,fun _ _ => Iff.rfl,miss⟩
    obtain ⟨V,_,no,eq⟩ := cover away enough _ (bound F f)
    exact no (fun i j => (eq i j).symm)
  intro T
  constructor
  · rintro ⟨F,f,eq⟩
    exact branch_change Q e o b Q _ _ (bound F f) eq
  intro t
  obtain ⟨F,f,_,eq⟩ := cover any all T t
  exact ⟨F,f,eq⟩

#print axioms branch_answer_capacity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
