import BranchOverlayLocal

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

/-- A single fixed parent settles emptiness precisely at depth zero.
    Otherwise a singleton away from that parent agrees there with
    the empty input and gives the opposite answer. -/
theorem branch_empty_fixed (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ((∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G →
          (F A ↔ G A) → (¬ finds d R F ↔ ¬ finds d R G)) ↔ SameRow Q n o) := by
  intro equal move stage level stable binary finds t n d two power R r
  have unit : rpow_at Q e o t o e := rpow_zero (an_sum_axis w am_unit am_unit two)
  constructor
  · rintro ⟨A,a,fixed⟩
    let off := fun _ : X → X → Prop => ¬ Q e e
    have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
    have empty : ¬ finds d R off := by
      rintro ⟨_,_,h⟩
      exact h ee
    have live := branch_last Q e o d R A a
    have sub (U : X → X → Prop) (u : level d R U) : level e A U := by
      have one := branch_table_test w ee d R U u
      have ua : equal U A := by
        refine (one.2 A a).resolve_right ?_
        intro no
        have same : off A ↔ equal U A :=
          ⟨fun h => (h ee).elim,fun h => (no h).elim⟩
        exact (fixed off (equal U) zero one same).mp empty ⟨U,u,fun _ _ => Iff.rfl⟩
      exact ((branch_leaf w ee).1 A live U).mpr (fun i j => (ua i j).symm)
    have size := branch_size_mono w d e (branch_power_cancel w two power).1
      (branch_power_cancel w two unit).1 _ _ (branch_index_level w ee t n d two power R r)
      (branch_index_level w ee t o e two unit A live) sub
    rcases ro_total w (rc_self w (rpow_count power)) (rc_self w (rpow_count unit)) with eq|lo|hi
    · exact eq
    · exact (branch_lower w (rpow_count unit) (rpow_count power)
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1 lo).elim
    exact (size ((branch_depth_order w t o e n d two unit power).mp hi)).elim
  intro zero
  have leaf := branch_leaf_row w ee d (rpow_congr w power unit am_refl zero) R r
  have a := (leaf R).mpr (fun _ _ => Iff.rfl)
  refine ⟨R,a,?_⟩
  intro F G f g same
  constructor
  · rintro no ⟨U,u,hit⟩
    exact no ⟨R,a,same.mpr ((g.1 R U ((leaf U).mp u)).mpr hit)⟩
  rintro no ⟨U,u,hit⟩
  exact no ⟨R,a,same.mp ((f.1 R U ((leaf U).mp u)).mpr hit)⟩

#print axioms branch_empty_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
