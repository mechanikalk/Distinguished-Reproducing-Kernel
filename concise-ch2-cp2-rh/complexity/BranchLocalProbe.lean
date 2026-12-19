import BranchLocalJoin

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

/-- A local question on a covered table extends to a reading of
    its stored representative. A stored value gives a positive answer
    exactly when some input in the region gives that value and answers
    positively. -/
theorem branch_local_probe (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let stored := fun d R b H V => binary d R H ∧ fits d R b V ∧ tracks d R H V
    let recorded := fun d R b V => ∃ H, stored d R b H V
    let covers := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) (S T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∀ M, S M → ∃ H V, stored d R b H V ∧ T V ∧
        ∀ F G, C F → C G → equal (V F) (V G) → equal (M F) (M G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    ∀ d R b, resolves d R → ∀ (C : ((X → X → Prop) → Prop) → Prop) S T,
      (∀ F, C F → binary d R F) → clear d R C → covers d R b C S T →
      ∀ M B, S M → probe C M B → ∃ V E, T V ∧ recorded d R b V ∧
        reads d R V E ∧ ∀ F, C F → (B F ↔ E F) := by
  intro equal move stage level stable binary sameOn fits clear resolves tracks stored recorded covers probe reads
  intro d R b decide C S T inside region cover M B m localRead
  obtain ⟨H,V,⟨h,fit,track⟩,v,keep⟩ := cover M m
  let hit := fun F G => C G ∧ equal (V F) (V G) ∧ B G
  let E := fun F => ∃ G, binary d R G ∧ hit F G
  have test (F : (X → X → Prop) → Prop) (f : binary d R F) : clear d R (hit F) := by
    have pin := branch_table_test w ee b Q (V F) (fit F f)
    constructor
    · intro G g
      rcases region.1 G g with c|nc
      · rcases pin.2 (V G) (fit G g) with eq|ne
        · rcases localRead.1 G c with yes|no
          · exact .inl ⟨c,eq,yes⟩
          exact .inr (fun h => no h.2.2)
        exact .inr (fun h => ne h.2.1)
      exact .inr (fun h => nc h.1)
    intro G J g j same
    have both := region.2 G J g j same
    have eq := (track G J g j).mpr (fun U u _ => same U u)
    have matchV := pin.1 (V G) (V J) eq
    constructor
    · rintro ⟨c,t,y⟩
      have other := both.mp c
      exact ⟨other,matchV.mp t,(localRead.2 G J c other (keep G J c other eq)).mp y⟩
    rintro ⟨c,t,y⟩
    have other := both.mpr c
    exact ⟨other,matchV.mpr t,(localRead.2 G J other c (keep G J other c eq)).mpr y⟩
  refine ⟨V,E,v,⟨H,h,fit,track⟩,⟨fun F f => decide (hit F) (test F f),?_⟩,?_⟩
  · intro F G _ _ eq
    constructor
    · rintro ⟨J,j,c,t,y⟩
      exact ⟨J,j,c,fun x z => (eq x z).symm.trans (t x z),y⟩
    rintro ⟨J,j,c,t,y⟩
    exact ⟨J,j,c,fun x z => (eq x z).trans (t x z),y⟩
  intro F c
  refine ⟨fun y => ⟨F,inside F c,c,fun _ _ => Iff.rfl,y⟩,?_⟩
  rintro ⟨G,_,u,t,y⟩
  exact (localRead.2 F G c u (keep F G c u t)).mpr y

#print axioms branch_local_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
