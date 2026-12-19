import HRSide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d j m q s t x y : X}

/-- On the scalar axis a pairing multiplies the first entry by
    the adjoint of the second. -/
theorem hr_factor (w : rw_marked Q e o f M D P)
    (ry : Aligned Q e y) (js : am_star Q e o j s) (val : ap_value Q e o y j t) :
    am_mul Q e o s y t := by
  obtain ⟨_,sy,_⟩ := am_total w (am_star_axis w (am_star_rev w js)) y
  have read := aq_second w (ap_scalar w ry) js (am_one_right w (am_star_axis w js)) sy
  exact am_move w sy am_refl am_refl (ap_unique w read val)

theorem hr_right_blank (w : rw_marked Q e o f M D P)
    (ry : Aligned Q e y) (rj : Aligned Q e j) (nj : ¬ SameRow Q j o)
    (val : ap_value Q e o y j t) : SameRow Q t o ↔ SameRow Q y o := by
  obtain ⟨_,_,js,_⟩ := am_star_total w rj
  have zero := am_zero w (hr_factor w ry js val)
  exact ⟨fun h => (zero.mp h).resolve_left (fun so => nj ((aq_star_zero w js).mp so)),
    fun yo => zero.mpr (.inr yo)⟩

/-- A live second entry permits any aligned scalar as the reading. -/
theorem hr_solve (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (nx : ¬ SameRow Q x o) (rm : Aligned Q e m) :
    ∃ c, Aligned Q e c ∧ ap_value Q e o c x m := by
  obtain ⟨s,rs,xs,_⟩ := am_star_total w rx
  obtain ⟨c,cs⟩ := ap_divide w rs rm
    (fun so => nx ((aq_star_zero w xs).mp so))
  have rc := ad_axis w cs
  exact ⟨c,rc,aq_second w (ap_scalar w rc) xs (am_one_right w rx) (aq_comm w cs rs)⟩

theorem hr_only (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (nx : ¬ SameRow Q x o)
    (rc : Aligned Q e c) (rd : Aligned Q e d)
    (v1 : ap_value Q e o c x m) (v2 : ap_value Q e o d x m) : SameRow Q c d := by
  obtain ⟨_,_,xs,_⟩ := am_star_total w rx
  have live := fun so => nx ((aq_star_zero w xs).mp so)
  exact (am_cancel w live (hr_factor w rc xs v1) (hr_factor w rd xs v2)).mpr am_refl

theorem hr_end_live (w : rw_marked Q e o f M D P)
    (nq : ¬ SameRow Q q o) (_rj : Aligned Q e j) (ending : HQEnd Q e o q y j) :
    ¬ SameRow Q j o := by
  obtain ⟨_,_,qs,sj⟩ := ending
  exact fun jo => nq ((aq_star_zero w qs).mp ((rc_add_zero w jo).mp sj))

#print axioms hr_factor
#print axioms hr_right_blank
#print axioms hr_solve
#print axioms hr_only
#print axioms hr_end_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
