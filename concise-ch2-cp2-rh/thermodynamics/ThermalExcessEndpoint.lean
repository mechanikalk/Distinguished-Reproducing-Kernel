import ThermalScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r s c g : X}

/-- At zero excess the polynomial forces one of the complementary rows
    to vanish. Both endpoint pairs solve the equation. This classifies
    the algebraic solutions without asserting an observation there. -/
theorem thermal_excess_endpoint (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g) :
    ∀ t u, IntrinsicSum Q t u e →
      ((∃ P' C' h j, am_mul Q e o t u P' ∧ am_mul Q e o c P' C' ∧
        IntrinsicSum Q s C' h ∧ am_mul Q e o g P' j ∧ am_mul Q e o h o j) ↔
        (SameRow Q t o ∧ SameRow Q u e) ∨ (SameRow Q t e ∧ SameRow Q u o)) := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pg := ro_times w ps pr six
  intro t u tu
  constructor
  · rintro ⟨P',C',h,j,prod,_,_,gp,ho⟩
    have jo := (am_zero w ho).mpr (.inr am_refl)
    have po := ((am_zero w gp).mp jo).resolve_left pg.2
    rcases (am_zero w prod).mp po with tz|uz
    · exact .inl ⟨tz,(rc_add_zero w tz).mp (an_swap w tu)⟩
    exact .inr ⟨(rc_add_zero w uz).mp tu,uz⟩
  intro endpoints
  have prod : am_mul Q e o t u o := by
    rcases endpoints with ⟨tz,_⟩|⟨te,uz⟩
    · exact am_move w am_zero_left (am_rev tz) am_refl am_refl
    exact am_move w am_one_left (am_rev te) (am_rev uz) am_refl
  have rr := ad_axis w four
  exact ⟨o,o,s,o,prod,am_zero_right w (am_closed w four rr),
    (rc_add_zero w am_refl).mpr am_refl,am_zero_right w (am_closed w six rr),
    am_zero_right w (ad_axis w six)⟩

#print axioms thermal_excess_endpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
