import BranchLocalInterval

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

/-- Hold the fallback answer fixed at rejection. The resulting
    outputs distinguish every setting of all the other answers. -/
theorem branch_fixed_bit (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
      ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ t d b, IntrinsicSum Q e e t → ∀ R A, level d R A →
      ∀ Y, fills t d R b Y → tracks d R (fun U => ¬ equal A U) Y →
      ∀ W : ((X → X → Prop) → Prop) → X → X → Prop,
        (∀ F G, binary d R F → binary d R G →
          (sameOn d R F G ↔ equal (W F) (W G) ∧ (F A ↔ G A))) →
        ∃ H, indexed b H ∧ ∀ T, H T → outputs d R W T := by
  intro equal move stage level stable binary sameOn marks fills tracks outputs indexed
  intro t d b two R A a Y range read W cmp
  let cut := fun (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
  have pin := branch_table_test w ee d R A a
  have ok (F : (X → X → Prop) → Prop) (f : binary d R F) : binary d R (cut F) :=
    branch_test_difference Q e o d R F (equal A) f pin
  let Z := fun F => W (cut F)
  have same (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G) :
      equal (Y F) (Y G) ↔ equal (Z F) (Z G) := by
    have h := cmp _ _ (ok F f) (ok G g)
    have self : equal A A := fun _ _ => Iff.rfl
    refine (read F G f g).trans ⟨?_,?_⟩
    · exact fun agr => (h.mp (fun U u =>
        ⟨fun p => ⟨(agr U u p.2).mp p.1,p.2⟩,fun p => ⟨(agr U u p.2).mpr p.1,p.2⟩⟩)).1
    intro z U u ne
    have pair := h.mpr ⟨z,fun h => (h.2 self).elim,fun h => (h.2 self).elim⟩ U u
    exact ⟨fun p => (pair.mp ⟨p,ne⟩).1,fun p => (pair.mpr ⟨p,ne⟩).1⟩
  refine ⟨outputs d R Z,branch_index_output w ee t d b two R Y Z range.1 range.2 same,?_⟩
  rintro T ⟨F,f,eq⟩
  exact ⟨cut F,ok F f,eq⟩

#print axioms branch_fixed_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
