import BranchWireExecute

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

/-- Mask the input outside the support before forming a visible
    representation. The result still determines the requested reading,
    uses the same support, and stays at the given level. -/
theorem branch_wire_mask (Q : X → X → Prop) (e o : X) :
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
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let expresses := fun d R b W => ∃ Y, fits d R b Y ∧ visible d R Y ∧ derives d R Y W
    let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
    let covered := fun d R h W =>
      ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧ supports d R H W ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
    ∀ d R a b W, covered d R a W → expresses d R b W →
      ∃ Y, covered d R a Y ∧ fits d R b Y ∧ derives d R Y W := by
  intro equal move stage level stable binary sameOn fits derives indexed visible expresses supports covered
  rintro d R a b W ⟨H,h,inside,read,bound⟩ ⟨Y,atLevel,see,back⟩
  let mask := fun (F : (X → X → Prop) → Prop) A => H A ∧ F A
  have valid (F : (X → X → Prop) → Prop) (f : binary d R F) : binary d R (mask F) := by
    constructor
    · intro A U eq
      exact ⟨fun p => ⟨(h.1 A U eq).mp p.1,(f.1 A U eq).mp p.2⟩,
        fun p => ⟨(h.1 A U eq).mpr p.1,(f.1 A U eq).mpr p.2⟩⟩
    intro A z
    rcases h.2 A z with yes|no
    · rcases f.2 A z with on|off
      · exact .inl ⟨yes,on⟩
      exact .inr (fun p => off p.2)
    exact .inr (fun p => no p.1)
  have unchanged (F : (X → X → Prop) → Prop) (f : binary d R F) :
      equal (W F) (W (mask F)) :=
    read F (mask F) f (valid F f) (fun _ _ u => ⟨fun p => ⟨u,p⟩,fun p => p.2⟩)
  refine ⟨fun F => Y (mask F),⟨H,h,inside,?_,bound⟩,
    fun F f => atLevel (mask F) (valid F f),?_⟩
  · intro F G f g agree
    refine see (mask F) (mask G) (valid F f) (valid G g) ?_
    intro U u
    exact ⟨fun p => ⟨p.1,(agree U u p.1).mp p.2⟩,
      fun p => ⟨p.1,(agree U u p.1).mpr p.2⟩⟩
  intro F G f g eq
  have same := back (mask F) (mask G) (valid F f) (valid G g) eq
  exact fun i j => (unchanged F f i j).trans ((same i j).trans (unchanged G g i j).symm)

#print axioms branch_wire_mask
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
