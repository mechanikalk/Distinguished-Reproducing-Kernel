import BranchMatchLaw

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

/-- Doubling after taking the successor controls the
    predecessor of either half. All comparisons use recovered counts. -/
theorem branch_match_double (w : rw_marked Q e o f M D P) :

    ∀ k a m p b d, rc_count Q e o k → IntrinsicSum Q k e a → IntrinsicSum Q a a m →
      rc_count Q e o p → IntrinsicSum Q p e b → IntrinsicSum Q b b d →
      ro_less Q e o m d → ro_less Q e o k p := by

  intro k a m p b d hk ka aa hp pb bb low
  have ha := rc_succ hk ka
  have hb := rc_succ hp pb
  have lt : ro_less Q e o a b := by
    rcases ro_total w (rc_self w ha) (rc_self w hb) with eq|lt|gt
    · exact (ro_strict w low ((an_group w).single ((ag_rows w eq eq am_refl).mp aa) bb)).elim
    · exact lt
    obtain ⟨z,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    have dz := (branch_prefix_order w b a b z d hb ha hb (an_swap w ab) bb).mp gt
    exact (ro_reverse w low (ro_trans w dz ((branch_shift w ha aa hb ab).mp gt))).elim
  rcases branch_cut_successor w hp pb ha lt with l|eq
  · exact ro_trans w (roc_next w ka) l
  exact ro_lt_rows w (roc_next w ka) am_refl eq

#print axioms branch_match_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
