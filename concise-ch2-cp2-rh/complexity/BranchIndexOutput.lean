import BranchSetAnswer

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

/-- If two readings distinguish exactly the same inputs, an interval
    of marks for the first indexes all outputs of the second, including
    every table agreeing with one of those outputs. -/
theorem branch_index_output (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ t d b, IntrinsicSum Q e e t → ∀ R (Y W : ((X → X → Prop) → Prop) → X → X → Prop),
      (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (Y F)) →
      (∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (Y F)) →
      (∀ F G, binary d R F → binary d R G → (equal (Y F) (Y G) ↔ equal (W F) (W G))) →
      indexed b (fun T => ∃ F, binary d R F ∧ equal (W F) T) := by
  intro equal move stage level stable binary marks indexed t d b two R Y W bound full cmp
  let I := fun i U => rc_count Q e o i ∧ ro_less Q e o i b ∧
    ∃ F, binary d R F ∧ marks t i (Y F) ∧ equal (W F) U
  refine ⟨I,?_,?_,?_⟩
  · intro i hi lt
    obtain ⟨F,f,y⟩ := full i hi lt
    exact ⟨W F,hi,lt,F,f,y,fun _ _ => Iff.rfl⟩
  · intro U
    constructor
    · rintro ⟨F,f,u⟩
      obtain ⟨i,hi,lt,y⟩ := bound F f
      exact ⟨i,hi,lt,F,f,y,u⟩
    rintro ⟨_,_,_,F,f,_,u⟩
    exact ⟨F,f,u⟩
  rintro i U ⟨hi,lt,F,f,y,u⟩
  refine ⟨hi,lt,?_⟩
  rintro j V ⟨_,_,G,g,z,v⟩
  have test := ((branch_marks w ee t two).2.2.2 i j (Y F) (Y G) y z).1.symm.trans (cmp F G f g)
  exact ⟨fun ij x a => (u x a).symm.trans ((test.mp ij x a).trans (v x a)),
    fun uv => test.mpr (fun x a => (u x a).trans ((uv x a).trans (v x a).symm))⟩

#print axioms branch_index_output
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
