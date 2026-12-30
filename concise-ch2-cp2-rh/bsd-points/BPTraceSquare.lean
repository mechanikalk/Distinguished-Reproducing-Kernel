import BPTangent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c k r t u v x y : X}

/-- A square witnessed in the rational rows of the selected unit. -/
def BPSquare (Q : X → X → Prop) (e o x : X) : Prop :=
  ∃ v, ZRational Q e o v ∧ am_mul Q e o v v x

/-- When the ordinate squared is the product of the distance and
    the trace, a rational square root of either nonzero factor gives
    one of the other by dividing the ordinate by that root. -/
theorem bp_trace_square (w : rw_marked Q e o f M D P)
    (rr : ZRational Q e o r) (rt : ZRational Q e o t) (ry : ZRational Q e o y)
    (nr : ¬ SameRow Q r o) (nt : ¬ SameRow Q t o)
    (prod : am_mul Q e o r t k) (yy : am_mul Q e o y y k) :
    BPSquare Q e o r ↔ BPSquare Q e o t := by
  have tr := aq_comm w prod (zr_axis w rt)
  constructor
  · rintro ⟨a,ra,aa⟩
    have na : ¬ SameRow Q a o := fun ao => nr ((am_zero w aa).mpr (.inl ao))
    exact bp_square_distance w ra ry na aa (aq_comm w tr (zr_axis w rr)) yy
  rintro ⟨b,rb,bb⟩
  have nb : ¬ SameRow Q b o := fun bo => nt ((am_zero w bb).mpr (.inl bo))
  exact bp_square_distance w rb ry nb bb tr yy

/-- Rotating the factors preserves the product by rows. -/
theorem bp_square_swap (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (xc : am_mul Q e o x c u)
    (bc : am_mul Q e o b c y) (ya : am_mul Q e o y a v)
    (ra : Aligned Q e a) : SameRow Q u v :=
  am_assoc w ab bc xc (aq_comm w ya ra)

#print axioms BPSquare
#print axioms bp_trace_square
#print axioms bp_square_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
