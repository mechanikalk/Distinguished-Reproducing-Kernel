import BranchScaleDecisions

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

/-- Full total allowance with one final question suffices
    for decision at every depth. No fixed sum of these allowances
    suffices for a late request for an arbitrary mark. -/
theorem branch_scale_contrast (w : rw_marked Q e o f M D P) :
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let enough := fun t (B : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → room (B n) d d
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let generated := fun (L : (X → X → X → Prop) → Prop) B =>
      ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
        (∀ A C, P A → P C → P (combinedBudget A C)) → P B
    let completeScale := fun t L => ∃ B, generated L B ∧ enough t B
    let verdictScale := fun t L =>
      ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d → room (B n) d e
    let singleQuestion := fun t (B : X → X → X → Prop) =>
      ∀ n k h, B n k h ↔ rpow_at Q e o t n k ∧ SameRow Q h e
    ∀ t, IntrinsicSum Q e e t →
      verdictScale t (singleQuestion t) ∧ ¬ completeScale t (singleQuestion t) := by
  intro room oneBudget enough combinedBudget generated completeScale verdictScale singleQuestion
  intro t two
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  constructor
  · let A := fun (n k h : X) => rpow_at Q e o t n k ∧ SameRow Q h e
    refine ⟨A,fun _ _ use _ => use A (fun _ _ _ => Iff.rfl),?_⟩
    intro n d power
    exact ⟨d,e,(branch_power_cancel w two power).1,he,⟨power,am_refl⟩,
      fun lt => ro_strict w lt am_refl,fun lt => ro_strict w lt am_refl⟩
  rintro ⟨B,build,full⟩
  let fixed := fun (A : X → X → X → Prop) =>
    ∃ c, rc_count Q e o c ∧ ∀ n k h, A n k h → SameRow Q h c
  have bound : fixed B := by
    refine build fixed ⟨e,he,fun _ _ _ h => h.2⟩ ?_ ?_
    · intro A a
      exact ⟨e,he,fun n k h hit => ((a n k h).mp hit).2⟩
    rintro A C ⟨i,hi,left⟩ ⟨j,hj,right⟩
    obtain ⟨c,sum⟩ := (an_group w).reversible.toProbeSum.total i j
    refine ⟨c,branch_add w hi hj sum,?_⟩
    rintro n k h ⟨x,y,z,u,_,_,_,_,a,b,_,add⟩
    exact (an_group w).single
      ((ag_rows w (left n x y a) (right n z u b) am_refl).mp add) sum
  obtain ⟨c,hc,cap⟩ := bound
  obtain ⟨d,_,power,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hc
  obtain ⟨k,h,_,_,ok,_,le⟩ := full c d power
  exact le (ro_lt_rows w (branch_scale_rise w t c d two power) (am_rev (cap c k h ok)) am_refl)

#print axioms branch_scale_contrast
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
