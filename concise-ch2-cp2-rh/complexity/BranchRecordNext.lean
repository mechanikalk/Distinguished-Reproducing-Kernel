import BranchFullLayers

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

/-- Appending a gated live table retains the next required
    reading and all the earlier readings in a single product. -/
theorem branch_record_next (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let small := fun t d R b (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let factors := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ => Q)) →
        (∀ i j A U Y, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → SameViews Q U → P i Y →
          P j (fun F => ReadThrough Q (Y F) (choose (F A) U Q))) → P h W
    let records := fun t d R i b (H : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) W =>
      factors d R i W ∧ small t d R b W ∧
      ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → H F G
    ∀ t, IntrinsicSum Q e e t → ∀ d R i j, rc_count Q e o i → IntrinsicSum Q i e j →
      ∀ b m, rpow_at Q e o t i b → IntrinsicSum Q b b m →
      ∀ H W, records t d R i b H W → ∀ Y, initial d R Y →
        ∃ V, records t d R j m (fun F G => H F G ∧ equal (Y F) (Y G)) V := by
  intro equal move stage level stable binary fixedAt initial marks small choose factors records
  intro t two d R i j hi step b m power bb H W old Y
  rintro ⟨A,a,keep⟩
  have hb := (branch_power_cancel w two power).1
  have nz := (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2
  obtain ⟨D,v,range,read⟩ := branch_append_mark w ee t d b m two hb nz bb R A a W old.2.1
  refine ⟨fun F => ReadThrough Q (W F) (choose (F A) D Q),?_,range,?_⟩
  · exact fun P base add => add i j A D W hi step a v (old.1 P base add)
  intro F G f g eq
  obtain ⟨bit,same⟩ := (read F G f g).mp eq
  exact ⟨old.2.2 F G f g same,keep F G f g bit⟩

#print axioms branch_record_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
