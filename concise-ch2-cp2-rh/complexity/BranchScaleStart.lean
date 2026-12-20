import BranchScalePromote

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

/-- At a tested depth both the unit and a name for one
    parent fit without any displacement, under every choice of rows. -/
theorem branch_scale_start (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let injects := fun (T : (X → X → Prop) → Prop) b =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        (∀ A, T A → level b Q (get A)) ∧
        ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let parentSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (level d R)) r
    let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
    let baseBudget := fun (size : X → X → Prop) n k h => size n k ∧ SameRow Q k h
    let bounded := fun t (B : X → X → X → Prop) r => rc_count Q e o r ∧
      ∀ i n j y, tower t i n → IntrinsicSum Q i r j → tower t j y →
        ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h → within y k ∧ within y h
    ∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
      bounded t oneBudget o ∧ bounded t (baseBudget (parentSize t R)) o := by
  intro equal move stage level oneBudget injects within width parentSize tower
  intro baseBudget bounded
  intro t two R r
  have compare (i n j y : X) (start : tower t i n) (zero : IntrinsicSum Q i o j)
      (stop : tower t j y) : ¬ ro_less Q e o y n := fun lt =>
    ro_strict w (((branch_scale_tower w t two).2 j y i n stop start).mpr lt)
      (am_rev ((rc_add_zero w am_refl).mp zero))
  constructor
  · refine ⟨rc_null am_refl,?_⟩
    rintro i n j y start zero stop k h hk hh ⟨ke,he⟩
    have yn := compare i n j y start zero stop
    obtain ⟨_,_,power⟩ := start
    have hn := (branch_power_cancel w two power).1
    have live := (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2
    have ne : ¬ ro_less Q e o n e := fun lt => live (branch_first w hn lt)
    exact ⟨branch_scale_widen w k n y ⟨hk,fun lt => ne (ro_lt_rows w lt am_refl ke)⟩ hn yn,
      branch_scale_widen w h n y ⟨hh,fun lt => ne (ro_lt_rows w lt am_refl he)⟩ hn yn⟩
  refine ⟨rc_null am_refl,?_⟩
  rintro i n j y start zero stop k h hk hh ⟨⟨d,power,cut⟩,kh⟩
  have yn := compare i n j y start zero stop
  have kn := (branch_scale_measure w ee t n d two power R r k).1.mp ⟨d,power,cut⟩
  exact ⟨⟨hk,fun lt => yn (ro_lt_rows w lt am_refl kn)⟩,
    ⟨hh,fun lt => yn (ro_lt_rows w lt am_refl (am_trans (am_rev kh) kn))⟩⟩

#print axioms branch_scale_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
