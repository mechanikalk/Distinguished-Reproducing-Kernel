import BranchPoolTwo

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

/-- At each depth one composition of the common
    operation works for every base and every original union.
    Induction counts only the number of returns. -/
theorem branch_pool_iterate (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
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
      ∀ H, respectsPools H → ∃ J, memberSteps H n J ∧
        ∀ R, SameViews Q R → ∀ F T, equal T (raw d R F) →
          ∀ i j, J T i j ↔ finds d R F ∧ R i j := by
  intro equal move stage level finds square raw mergedTables respectsPools memberSteps
  intro t n d two power H rule
  refine rpow_induct power (fun h b => ∃ J, memberSteps H h J ∧
    ∀ R, SameViews Q R → ∀ F T, equal T (raw b R F) →
      ∀ i j, J T i j ↔ finds b R F ∧ R i j) ?_ ?_
  · intro h b zero unit
    refine ⟨fun T => T,fun _ start _ => start h zero,?_⟩
    intro R r F T eq i j
    have leaf := branch_leaf_row w ee b unit R r
    refine (eq i j).trans ?_
    constructor
    · rintro ⟨U,u,p,hit⟩
      exact ⟨⟨U,u,p⟩,((leaf U).mp u i j).mpr hit⟩
    rintro ⟨⟨U,u,p⟩,hit⟩
    exact ⟨U,u,p,((leaf U).mp u i j).mp hit⟩
  intro h k b c size ih step prod
  obtain ⟨J,path,law⟩ := ih
  refine ⟨fun T => J (H T),
    fun P start next => next h k J (rpow_count size) step (path P start next),?_⟩
  intro R r F T eq i j
  have hb := (branch_power_cancel w two size).1
  have twice := ad_right w (an_group w) two am_one_left am_one_left prod
  have first := branch_pool_lower w H rule b c hb twice R F T eq
  refine (law R r _ _ first i j).trans ?_
  constructor
  · rintro ⟨⟨A,a,⟨U,u,p⟩⟩,hit⟩
    exact ⟨⟨U,(branch_root_level w b c hb twice R U A u).mpr a,p⟩,hit⟩
  rintro ⟨⟨U,u,p⟩,hit⟩
  have up := (branch_project w b c hb twice R U).mp u
  exact ⟨⟨_,up.2,U,⟨up.1,fun _ _ => Iff.rfl⟩,p⟩,hit⟩

#print axioms branch_pool_iterate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
