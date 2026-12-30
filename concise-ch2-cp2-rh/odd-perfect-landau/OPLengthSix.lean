import OPScanLonger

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

/-- A positive double other than two is four or reaches six.
    Peel two unit steps from its multiplier before doubling. -/
theorem op_length_six (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (six : IntrinsicSum Q t t i)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (da : am_mul Q e o d a j) (miss : ¬ SameRow Q j d) :
    SameRow Q j l ∨ Within Q e o i j := by
  have hd := rc_succ (count_one w) two
  obtain ⟨b,hb,be⟩ := (rc_cases ha).resolve_left na
  have nb : ¬ SameRow Q b o := fun bo =>
    miss (am_congr w da (am_one_right w (cd_axis w hd)) am_refl
      (am_rev ((rc_add_zero w bo).mp (an_swap w be))))
  obtain ⟨c,hc,ce⟩ := (rc_cases hb).resolve_left nb
  have cd := az_rotate w ce two be
  rcases rc_cases hc with co|⟨x,hx,xe⟩
  · have ad := am_rev ((rc_add_zero w co).mp (an_swap w cd))
    exact .inl (am_congr w da (op_four w two three four) am_refl ad)
  have ta : Within Q e o t a := ⟨x,hx,an_swap w (az_rotate w xe (an_swap w three) cd)⟩
  exact .inr (op_within_mul w hd ta ((ri_double w two).mpr six) da)

#print axioms op_length_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
