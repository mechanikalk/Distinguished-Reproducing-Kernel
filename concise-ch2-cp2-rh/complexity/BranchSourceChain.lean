import BranchSourceNormal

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

/-- The zeroth table is the actual source. Each next
    table is the two-sided return with probe Q on the preceding
    table. Every intermediate table is live or blank. -/
theorem branch_source_chain (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    ∀ t, IntrinsicSum Q e e t →
      (∀ U, named U → equal (atStage t o U) U) ∧
      ∀ h, rc_count Q e o h → (∀ U, named U → named (atStage t h U)) ∧
        ∀ j, IntrinsicSum Q h e j → ∀ U, named U →
          equal (atStage t j U) (tie Q (atStage t h U)) := by
  intro equal move stage level blank named tie atStage
  let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
  intro t two
  have q := views_self Q
  have ht := an_sum_axis w am_unit am_unit two
  constructor
  · intro U input
    have norm : normalized e Q (fun V => V) :=
      ⟨q,fun _ no => no,fun V v =>
        ⟨V,(branch_leaf_row w ee e am_refl V v V).mpr (fun _ _ => Iff.rfl),
          fun _ _ => (views_through v (fun _ => Iff.rfl)).symm⟩⟩
    exact fun i j => (branch_source_read w ee t o e two (rpow_zero ht) _ norm U input i j).symm
  intro h hh
  obtain ⟨b,_,power,_⟩ := rpow_total w ht hh
  have current := (branch_source_normal w ee t h b two power).1
  refine ⟨(branch_repeat_read w ee b Q _ current).1,?_⟩
  intro j step U input
  obtain ⟨d,prod,_⟩ := am_total w ht b
  have dbl := ad_right w (an_group w) two am_one_left am_one_left prod
  obtain ⟨_,empty,law⟩ := branch_repeat_step w ee b d (branch_power_cancel w two power).1
    dbl Q q Q (atStage t h) current
  have norm : normalized d Q (fun V => tie Q (atStage t h V)) := by
    refine ⟨q,empty,?_⟩
    intro V v
    obtain ⟨S,s,eq⟩ := law V v
    have unit : equal (ReadThrough Q Q (ReadThrough Q Q Q)) Q := fun a c =>
      (views_through (views_product w.1 q q) (i:=a) (fun _ => Iff.rfl)).trans (views_right_unit q a c)
    have change := branch_product_congr (Q:=Q) unit (show equal S S from fun _ _ => Iff.rfl)
    exact ⟨S,s,fun a c => (eq a c).trans (change a c)⟩
  exact fun a c => (branch_source_read w ee t j d two (rpow_succ power step prod) _ norm U input a c).symm

#print axioms branch_source_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
