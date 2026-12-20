import BranchRepeatStep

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

/-- All fixed probes and intervening left products reduce to one
    live factor. Only two-sided returns change the recovered exponent. -/
theorem branch_repeat_normal (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    ∀ t, IntrinsicSum Q e e t → ∀ h J, cycles h J →
      rc_count Q e o h ∧ ∀ m, rpow_at Q e o t h m → ∃ K, normalized m K J := by
  intro equal move stage level blank tie cycles normalized
  intro t two h J path
  have ht := an_sum_axis w am_unit am_unit two
  refine path (fun i A => rc_count Q e o i ∧ ∀ m, rpow_at Q e o t i m →
    ∃ K, normalized m K A) ?_ ?_ ?_
  · intro i io
    refine ⟨rc_null io,?_⟩
    intro m size
    have me := rpow_congr w size (rpow_zero ht) am_refl io
    refine ⟨Q,views_self Q,fun _ no => no,?_⟩
    intro U u
    exact ⟨U,(branch_leaf_row w ee m me U u U).mpr (fun _ _ => Iff.rfl),
      fun _ _ => (views_through u (fun _ => Iff.rfl)).symm⟩
  · intro i A S s ih
    refine ⟨ih.1,?_⟩
    intro m size
    obtain ⟨K,k,empty,law⟩ := ih.2 m size
    refine ⟨ReadThrough Q S K,views_product w.1 s k,?_,?_⟩
    · rintro U no x y ⟨j,_,p⟩
      exact empty U no j y p
    intro U u
    obtain ⟨B,b,eq⟩ := law U u
    have merge := branch_product_congr (Q:=Q) (show equal S S from fun _ _ => Iff.rfl) eq
    exact ⟨B,b,fun x y => (merge x y).trans (views_associate s k b.1 w.1 x y).symm⟩
  intro i j A S hi step s ih
  refine ⟨rc_succ hi step,?_⟩
  intro b pow
  obtain ⟨m,_,prior,_⟩ := rpow_total w ht hi
  obtain ⟨x,tx,_⟩ := am_total w ht m
  have xb := rpow_congr w (rpow_succ prior step tx) pow am_refl am_refl
  have mm := ad_right w (an_group w) two am_one_left am_one_left (am_move w tx am_refl am_refl xb)
  obtain ⟨K,norm⟩ := ih.2 m prior
  exact ⟨_,branch_repeat_step w ee m b (branch_power_cancel w two prior).1 mm S s K A norm⟩

#print axioms branch_repeat_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
