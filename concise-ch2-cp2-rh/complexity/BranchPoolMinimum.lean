import BranchPoolFollow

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

/-- A common positive cell on all singletons
    already needs the full number of repeated member returns.
    This count holds for every operation preserving the pools. -/
theorem branch_pool_minimum (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let point := fun A => fun V => equal A V
    let square := fun A => ReadThrough Q A A
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let mergedTables := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let respectsPools := fun H : (X → X → Prop) → X → X → Prop =>
      (∀ U, SameViews Q U → equal (H U) (square U)) ∧
      ∀ F, (∀ U, F U → SameViews Q U) → ∀ T, equal T (mergedTables F) →
        ∀ i j, H T i j ↔ ∃ U, F U ∧ H U i j
    let memberSteps := fun (H : (X → X → Prop) → X → X → Prop) n J =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun T => T)) →
        (∀ i j K, rc_count Q e o i → IntrinsicSum Q i e j → P i K → P j (fun T => K (H T))) →
        P n J
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ H, respectsPools H → ∀ h J, memberSteps H h J →
        ∀ i j, (∀ A, level d R A → J (raw d R (point A)) i j) → ¬ ro_less Q e o h n := by
  intro equal move stage level point square raw mergedTables respectsPools memberSteps
  intro t n d two power R r H rule h J path i j hit
  obtain ⟨b,size,law⟩ := branch_pool_follow w ee t two H rule h J path
  let W := fun A => raw d R (point A)
  have same (A : X → X → Prop) (a : level d R A) : equal (W A) A := by
    intro x y
    refine ⟨?_,fun p => ⟨A,a,fun _ _ => Iff.rfl,p⟩⟩
    rintro ⟨U,_,eq,p⟩
    exact (eq x y).mpr p
  have entry (A : X → X → Prop) (a : level d R A) : level b (J (W A)) (W A) :=
    law _ (views_congr (branch_last Q e o d R A a) (fun x y => (same A a x y).symm))
  obtain ⟨hd,nz,_⟩ := branch_count w two power
  obtain ⟨I,full,onto,_⟩ := branch_index_level w ee t n d two power R r
  have od := (roc_gap w (rc_null am_refl) hd).mpr
    ⟨d,hd,nz,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
  obtain ⟨A,v⟩ := full o (rc_null am_refl) od
  have a := (onto A).mpr ⟨o,v⟩
  have s := (entry A a).1
  refine branch_repeat_bound w ee t n d h b two power size R r (raw d R) ?_ _ s ?_
  · intro B C u z eq x y
    exact (same B u x y).symm.trans ((eq x y).trans (same C z x y))
  intro B u
  have eq := ((branch_identify w ee s).2 i j (hit A a) _ (entry B u).1).mp (hit B u)
  exact (branch_reparent Q e o b _ _ eq _).mpr (entry B u)

#print axioms branch_pool_minimum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
