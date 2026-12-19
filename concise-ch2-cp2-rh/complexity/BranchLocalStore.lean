import BranchLocalResolve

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

/-- Retain just the answers on a given part of the level. Entries
    outside that part are all sent to the same negative answer. -/
theorem branch_local_store (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let stored := fun d R b H V => binary d R H ∧ fits d R b V ∧ tracks d R H V
    let records := fun d R b => ∀ H, binary d R H → ∃ V, stored d R b H V
    ∀ d R b Y, archive d R b Y → records d R b := by
  intro equal move stage level stable binary sameOn fits reflects outputs archive tracks stored
  intro records
  intro d R b Y book H h
  let keep := fun (F : (X → X → Prop) → Prop) A => H A ∧ F A
  have ok (F : (X → X → Prop) → Prop) (f : binary d R F) : binary d R (keep F) := by
    constructor
    · intro A B eq
      have same := h.1 A B eq
      have read := f.1 A B eq
      exact ⟨fun p => ⟨same.mp p.1,read.mp p.2⟩,fun p => ⟨same.mpr p.1,read.mpr p.2⟩⟩
    intro A a
    rcases h.2 A a with yes|no
    · rcases f.2 A a with y|n
      · exact .inl ⟨yes,y⟩
      exact .inr (fun p => n p.2)
    exact .inr (fun p => no p.1)
  refine ⟨fun F => Y (keep F),h,fun F f => book.1 _ (ok F f),?_⟩
  intro F G f g
  refine (book.2.1 _ _ (ok F f) (ok G g)).trans ?_
  constructor
  · intro same A a yes
    exact ⟨fun z => ((same A a).mp ⟨yes,z⟩).2,fun z => ((same A a).mpr ⟨yes,z⟩).2⟩
  intro agree A a
  exact ⟨fun p => ⟨p.1,(agree A a p.1).mp p.2⟩,fun p => ⟨p.1,(agree A a p.1).mpr p.2⟩⟩

#print axioms branch_local_store
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
