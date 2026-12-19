import BranchRecordNext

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

/-- All required initial readings can be retained by an actual
    product with the original views. Agreement of this product
    recovers the entire requested family at once. -/
theorem branch_record_bundle (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
          rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
          P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
    ∀ t, IntrinsicSum Q e e t → ∀ d R h D, bundle (initial d R) h D →
      ∀ b, rpow_at Q e o t h b → ∃ W, records t d R h b D W := by
  intro equal move stage level stable binary fixedAt initial
  intro marks small choose factors records bundle t two d R h D pack
  have ht := an_sum_axis w am_unit am_unit two
  refine pack (fun i H => ∀ b, rpow_at Q e o t i b → ∃ W, records t d R i b H W) ?_ ?_
  · intro i io b pow
    have eb := rpow_congr w (rpow_zero ht) pow am_refl (am_rev io)
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    refine ⟨fun _ => Q,fun _ base _ => base i io,?_,fun _ _ _ _ _ => ee⟩
    · exact fun _ _ => ⟨o,rc_null am_refl,ro_lt_rows w (roc_next w oe) am_refl eb,
        (branch_marks w ee t two).1⟩
  intro i j H Y hi step y ih m pow
  obtain ⟨b,_,prior,_⟩ := rpow_total w ht hi
  obtain ⟨x,tx,_⟩ := am_total w ht b
  have xm := rpow_congr w (rpow_succ prior step tx) pow am_refl am_refl
  have bb := ad_right w (an_group w) two am_one_left am_one_left (am_move w tx am_refl am_refl xm)
  obtain ⟨W,old⟩ := ih b prior
  exact branch_record_next w ee t two d R i j hi step b m prior bb H W old Y y

#print axioms branch_record_bundle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
