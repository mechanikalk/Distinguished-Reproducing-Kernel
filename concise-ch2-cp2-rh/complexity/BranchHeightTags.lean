import BranchHeightCommon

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

/-- The blank and unit indices at the first split above the
    reference table give two distinguishable answers. -/
theorem branch_height_tags (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ t, IntrinsicSum Q e e t → ∃ U V, level t Q U ∧ level t Q V ∧ ¬ equal U V := by
  intro equal move stage level t two
  have power := rpow_one w (an_sum_axis w am_unit am_unit two)
  obtain ⟨I,full,onto,faith⟩ := branch_index_level w ee t e t two power Q (views_self Q)
  have oe := (ro_pos_iff w).mp (ro_unit w)
  have et := roc_next w two
  obtain ⟨U,u⟩ := full o (rc_null am_refl) (ro_trans w oe et)
  obtain ⟨V,v⟩ := full e (rpow_count power) et
  exact ⟨U,V,(onto U).mpr ⟨o,u⟩,(onto V).mpr ⟨e,v⟩,
    fun eq => ro_strict w oe (((faith o U u).2.2 e V v).mpr eq)⟩

#print axioms branch_height_tags
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
