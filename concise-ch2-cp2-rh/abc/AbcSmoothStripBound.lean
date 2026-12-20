import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k l s c j x y z t v : X}

/-- The strip j s^k < c^k ≤ s^(k+1) bounds the label by j < s
    and the height by c ≤ s² for every positive k. -/
theorem abc_smooth_strip_bound (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (kl : IntrinsicSum Q k e l)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hj : rc_count Q e o j)
    (ck : rpow_at Q e o c k x) (sk : rpow_at Q e o s k y)
    (sl : rpow_at Q e o s l z) (jy : am_mul Q e o j y t)
    (tx : Smaller Q e o t x) (xz : Within Q e o x z)
    (ss : am_mul Q e o s s v) : Smaller Q e o j s ∧ Within Q e o c v := by
  have sy := (rpow_step w sk kl).mp sl
  refine ⟨(abc_order w hs hj).resolve_left ?_,
    abc_occurrence_fourth w hc nc hs ns hs ns hk nk ck sk sy ss xz⟩
  intro sj
  have zt := abc_mul_mono w hs (abc_power_count w hs sk) sj (abc_within_self w y) sy jy
  exact read_no_back w tx (within_trans w xz zt)

#print axioms abc_smooth_strip_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
