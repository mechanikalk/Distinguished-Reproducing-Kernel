import BranchSpanCapacity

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

/-- Fixing the first table of a pair leaves the second table with a
    common answer on each restricted fiber. For an empty fiber any
    table at the answer level suffices. -/
theorem branch_span_slice (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let restricted := fun (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y : (((X → X → Prop) → Prop) → X → X → Prop)) A F U => equal A (Y F) ∧ V F U
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    ∀ d R, resolves d R → ∀ m S, (∃ U, level m S U) →
      ∀ b c Y Z, fits d R b Y → visible d R Y → fits d R c Z → visible d R Z →
      ∀ V, together d R m S V Y Z → ∀ A, level b Q A →
        shared d R m S (restricted V Y A) Z := by
  intro equal move stage level stable binary sameOn visible fits finds common shared
  intro clear resolves restricted together
  intro d R resolve m S inhabited b c Y Z fitY seenY fitZ seenZ V pair A a F f
  let C := fun G => equal A (Y G) ∧ equal (Z F) (Z G)
  have testY := branch_table_test w ee b Q A a
  have testZ := branch_table_test w ee c Q (Z F) (fitZ F f)
  have check : clear d R C := by
    constructor
    · intro G g
      rcases testY.2 (Y G) (fitY G g) with y|ny
      · rcases testZ.2 (Z G) (fitZ G g) with z|nz
        · exact .inl ⟨y,z⟩
        exact .inr (fun p => nz p.2)
      exact .inr (fun p => ny p.1)
    intro G H g h same
    have y := testY.1 (Y G) (Y H) (seenY G H g h same)
    have z := testZ.1 (Z G) (Z H) (seenZ G H g h same)
    exact ⟨fun p => ⟨y.mp p.1,z.mp p.2⟩,fun p => ⟨y.mpr p.1,z.mpr p.2⟩⟩
  rcases resolve C check with ⟨H,h,y,z⟩|none
  · obtain ⟨U,u,use⟩ := pair H h
    refine ⟨U,u,?_⟩
    rintro G g zg ⟨T,t,yg,hit⟩
    exact ⟨yg,use G g (fun i j => (y i j).symm.trans (yg i j))
      (fun i j => (z i j).symm.trans (zg i j)) ⟨T,t,hit⟩⟩
  obtain ⟨U,u⟩ := inhabited
  refine ⟨U,u,?_⟩
  rintro G g zg ⟨_,_,yg,_⟩
  exact (none ⟨G,g,yg,zg⟩).elim

#print axioms branch_span_slice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
