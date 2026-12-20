import AbcSpacingLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c h i j l m n p r t u v x y z : X}

/-- Multiplying by the positive height c puts both powers at index l.
    The identity tc = ru then gives the same test on u with factor hc.
    The coefficient h itself is never cancelled. -/
theorem abc_occurrence_lift (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ab : am_mul Q e o a b t) (tc : am_mul Q e o t c n)
    (hu : rc_count Q e o u) (ru : am_mul Q e o r u n)
    (jl : IntrinsicSum Q j e l) (hH : rc_count Q e o h) (hc' : am_mul Q e o h c v)
    (cj : rpow_at Q e o c j x) (rl : rpow_at Q e o r l y)
    (hy : am_mul Q e o h y z) (ul : rpow_at Q e o u l i) (tl : rpow_at Q e o t l m)
    (vm : am_mul Q e o v m p) : Within Q e o x z ↔ Within Q e o i p := by
  obtain ⟨hc,nc,_,_,hr,_⟩ := abc_positive w point
  have ht := count_mul w point.1 point.2.1 ab
  have hv := count_mul w hH hc hc'
  have hx := abc_power_count w hc cj
  have hz := count_mul w hH (abc_power_count w hr rl) hy
  have hi := abc_power_count w hu ul
  have hp := count_mul w hv (abc_power_count w ht tl) vm
  obtain ⟨A,_,cx⟩ := cd_mul w hc hx
  obtain ⟨B,_,cz⟩ := cd_mul w hc hz
  have vy := am_compose w (aq_comm w hc' (cd_axis w hc)) hy cz
  have test := (abc_dilate w hz hx hc nc cz cx).trans
    (abc_mass_gap w point ab tc hu ru hv (rpow_succ cj jl cx) rl vy tl ul vm)
  constructor
  · exact fun xz => (abc_order w hi hp).resolve_right (fun pi => read_no_back w (test.mpr pi) xz)
  exact fun ip => (abc_order w hx hz).resolve_right (fun zx => read_no_back w (test.mp zx) ip)

#print axioms abc_occurrence_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
