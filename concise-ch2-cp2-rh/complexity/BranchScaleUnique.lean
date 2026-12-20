import BranchScaleMarks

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

/-- A cut on all recovered binary levels determines the
    count up to agreement of rows. Every representative of that row
    gives the same cut. -/
theorem branch_scale_unique (w : rw_marked Q e o f M D P) :
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    ∀ t, IntrinsicSum Q e e t → ∀ test i, width t test i →
      ∀ j, width t test j ↔ SameRow Q j i := by
  intro width
  intro t two test i first j
  have ht := an_sum_axis w am_unit am_unit two
  constructor
  · intro second
    obtain ⟨a,_,ia,_⟩ := rpow_total w ht first.1
    obtain ⟨b,_,jb,_⟩ := rpow_total w ht second.1
    have left := (first.2 j b jb).mp ((second.2 j b jb).mpr (fun lt => ro_strict w lt am_refl))
    have right := (second.2 i a ia).mp ((first.2 i a ia).mpr (fun lt => ro_strict w lt am_refl))
    rcases ro_total w (rc_self w second.1) (rc_self w first.1) with eq|low|high
    · exact eq
    · exact (left low).elim
    exact (right high).elim
  intro eq
  refine ⟨branch_count_row w first.1 (am_rev eq),?_⟩
  intro h b size
  exact (first.2 h b size).trans
    ⟨fun a lt => a (ro_lt_rows w lt am_refl eq),
      fun a lt => a (ro_lt_rows w lt am_refl (am_rev eq))⟩

#print axioms branch_scale_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
