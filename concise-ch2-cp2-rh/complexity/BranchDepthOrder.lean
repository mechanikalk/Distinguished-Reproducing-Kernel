import BranchTwoHalves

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

/-- Comparing two recovered depths is equivalent to comparing
    their numbers of alternatives. Each additional split adds the
    preceding positive count to itself. -/
theorem branch_depth_order (w : rw_marked Q e o f M D P) :
    ∀ t n d j m, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t j m →
      (ro_less Q e o n j ↔ ro_less Q e o d m) := by
  intro t n d j m two nd jm
  have rise (l b : X) (p : rpow_at Q e o t l b) :
      ∀ i a, rpow_at Q e o t i a → ro_less Q e o i l → ro_less Q e o a b := by
    refine rpow_induct p (fun k x => ∀ i a, rpow_at Q e o t i a →
      ro_less Q e o i k → ro_less Q e o a x) ?_ ?_
    · intro _ _ ko _ i _ ia lt
      exact (branch_lower w (rc_null am_refl) (rpow_count ia)
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1
        (ro_lt_rows w lt am_refl ko)).elim
    intro _ _ x _ prior ih step prod i a ia lt
    have xx := ad_right w (an_group w) two am_one_left am_one_left prod
    have hx := (branch_power_cancel w two prior).1
    have live := (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) prior).2
    have larger := (roc_gap w hx (branch_add w hx hx xx)).mpr ⟨x,hx,live,xx⟩
    rcases branch_cut_successor w (rpow_count prior) step (rpow_count ia) lt with low|same
    · exact ro_trans w (ih i a ia low) larger
    exact ro_lt_rows w larger (rpow_congr w prior ia am_refl (am_rev same)) am_refl
  refine ⟨rise j m jm n d nd,?_⟩
  intro dm
  rcases ro_total w (rc_self w (rpow_count nd)) (rc_self w (rpow_count jm)) with eq|lt|gt
  · exact (ro_strict w dm (rpow_congr w nd jm am_refl eq)).elim
  · exact lt
  exact (ro_reverse w dm (rise n d nd j m jm gt)).elim

#print axioms branch_depth_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
