import BranchHeightThree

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

/-- Room for all parent positions is equivalent to room
    for the measured independent input. It is also equivalent to
    the earlier decision threshold, since the unit is available. -/
theorem branch_height_cover (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let generated := fun (L : (X → X → X → Prop) → Prop) B =>
      ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
        (∀ A C, P A → P C → P (combinedBudget A C)) → P B
    let lossless := fun d R b => ∃ Y, fits d R b Y ∧ reflects d R Y
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let inputSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (lossless d R) r
    let verdictScale := fun t L =>
      ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d → room (B n) d e
    let coversDepth := fun t (B : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d →
        ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ ¬ ro_less Q e o k d
    let primitiveScale := fun t L => ∃ B, generated L B ∧ coversDepth t B
    let coversWidth := fun t R L =>
      ∃ B, generated L B ∧ ∀ n, rc_count Q e o n → ∃ d, inputSize t R n d ∧
        ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ ¬ ro_less Q e o k d
    ∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ L,
      (primitiveScale t L ↔ coversWidth t R L) ∧
      (primitiveScale t L ↔ verdictScale t L) := by
  intro equal move stage level stable binary sameOn fits reflects room
  intro oneBudget combinedBudget generated lossless width inputSize verdictScale coversDepth primitiveScale coversWidth
  intro t two R r L
  constructor
  · constructor
    · rintro ⟨B,b,full⟩
      refine ⟨B,b,?_⟩
      intro n hn
      obtain ⟨d,_,power,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hn
      exact ⟨d,(branch_scale_measure w ee t n d two power R r d).2.mpr am_refl,full n d power⟩
    rintro ⟨B,b,full⟩
    refine ⟨B,b,?_⟩
    intro n d power
    obtain ⟨a,width,k,h,hk,hh,y,le⟩ := full n (rpow_count power)
    have eq := (branch_scale_measure w ee t n d two power R r a).2.mp width
    exact ⟨k,h,hk,hh,y,fun lt => le (ro_lt_rows w lt am_refl (am_rev eq))⟩
  constructor
  · rintro ⟨B,b,cap⟩
    have he : rc_count Q e o e :=
      rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
    refine ⟨combinedBudget B oneBudget,fun P unit starts add =>
      add B oneBudget (b P unit starts add) unit,?_⟩
    intro n d power
    obtain ⟨k,h,hk,hh,ok,le⟩ := cap n d power
    obtain ⟨i,ki⟩ := (an_group w).reversible.toProbeSum.total k e
    obtain ⟨j,hj⟩ := (an_group w).reversible.toProbeSum.total h e
    exact ⟨i,j,rc_succ hk ki,rc_succ hh hj,⟨k,h,e,e,hk,hh,he,he,ok,⟨am_refl,am_refl⟩,ki,hj⟩,
      fun lt => le (ro_trans w (roc_next w ki) lt),branch_lower w he hh (an_swap w hj)⟩
  rintro ⟨B,b,cap⟩
  refine ⟨B,b,?_⟩
  intro n d power
  obtain ⟨k,h,hk,hh,ok,le,_⟩ := cap n d power
  exact ⟨k,h,hk,hh,ok,le⟩

#print axioms branch_height_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
