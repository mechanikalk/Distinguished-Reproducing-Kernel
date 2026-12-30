import OPCycleDonor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A common divisor of the two faces has norm dividing both
    the trace 2x and x²+1. It therefore divides two, hence x
    at an even input. Subtracting x² leaves the unit. -/
theorem op_face_separate (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t) (hc : Gaussian Q e o i c)
    (cz : Divides Q e o i c z) (ct : Divides Q e o i c t) : LatticeUnit Q e o i c := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  obtain ⟨m,cm,hm⟩ := gaussian_norm w hi hc
  have mn := op_norm_dvd w hi cz cm zn
  obtain ⟨s,sum⟩ := plus z t
  have trace := gaussian_trace w hi (.inl hx) one ie xi zt sum
  have hs := count_add w hx hx trace
  have ms := (op_scalar w hi hx xi hc cz cm hs).mp ((multiples_linear w hi c).1 cz ct sum)
  obtain ⟨r,_,sx⟩ := cd_mul w hs hx
  obtain ⟨p,nn⟩ := plus n n
  have aa := ad_right w law trace xx xx sx
  have rd := raq_medial w ae ae aa two nn
  have mr := cd_trans w ms (show CountDvd Q e o s r from ⟨x,hx,sx⟩)
  have md := cd_diff w hm (rc_succ (count_one w) two) mr (cd_add w mn mn nn) rd
  have ma := cd_trans w (cd_trans w md dx) (show CountDvd Q e o x a from ⟨x,hx,xx⟩)
  obtain ⟨v,hv,mv⟩ := cd_diff w hm (count_one w) ma mn ae
  exact (unit_iff_norm w hi hc).mpr (row_norm_transport w cm (factor_one w hm hv mv).1)

#print axioms op_face_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
