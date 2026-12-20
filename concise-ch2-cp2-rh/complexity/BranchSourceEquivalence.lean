import BranchSourceHeight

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

/-- Fixed probes and intervening live factors
    add no questions. At the same count, the unit probe alone
    and one axis entry give exactly the same observations. -/
theorem branch_source_equivalence (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F T, appears d R F T → (J T i j ↔ B F)
    let reading := fun t d R i B =>
      ∃ j, Contact.A Q e j ∧ observes d R (atStage t i) e j B
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ u R B, (∃ J i j, cycles n J ∧ observes u R J i j B) ↔ reading t u R n B := by
  intro move stage level blank named contact appears tie cycles atStage
  intro observes reading
  intro t n d two power u R B
  constructor
  · rintro ⟨J,i,j,route,law⟩
    rcases branch_source_probe w ee t n d two power J route i j with no|⟨S,s,part⟩
    · refine ⟨o,frame_direction.mpr (am_null w),?_⟩
      intro F T input
      refine ⟨?_,fun yes => (no T input.1 ((law F T input).mpr yes)).elim⟩
      rintro ⟨_,A,_,a,x⟩
      obtain ⟨z,row,_⟩ := branch_row a.1 e
      exact (ra_origin w z (w.1 _ _ ((row o).mp x))).elim
    obtain ⟨k,axis,_,read⟩ := branch_source_axis w ee S s
    exact ⟨k,axis,fun F T input =>
      (read t n d power T).trans ((part T input.1).symm.trans (law F T input))⟩
  rintro ⟨j,_,law⟩
  obtain ⟨_,J,route,eq⟩ := branch_source_normal w ee t n d two power
  exact ⟨J,e,j,route,fun F T input => (eq T input.1 e j).trans (law F T input)⟩

#print axioms branch_source_equivalence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
