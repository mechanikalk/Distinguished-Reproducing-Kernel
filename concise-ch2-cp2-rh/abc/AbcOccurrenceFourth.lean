import AbcSpacingLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i n r t u v x y z : X}

/-- Every positive exponent gives h ≤ h^d. Thus x^d ≤ h y^d
    puts x^d at most at (hy)^d and forces x ≤ hy. -/
theorem abc_occurrence_fourth (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (hH : rc_count Q e o h) (nH : ¬ SameRow Q h o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (xd : rpow_at Q e o x d u) (yd : rpow_at Q e o y d v)
    (hv : am_mul Q e o h v t) (hy' : am_mul Q e o h y z)
    (ut : Within Q e o u t) : Within Q e o x z := by
  obtain ⟨A,hA,ha,_⟩ := abc_power w hH nH hd
  have cv := abc_power_count w hy yd
  obtain ⟨B,_,Av⟩ := cd_mul w ha cv
  have tB := abc_mul_mono w hH cv (abc_radix_bound w nd hH nH hA) (abc_within_self w v) hv Av
  have zd := (rpow_product w hy' hA yd).mpr Av
  have hz := count_mul w hH hy hy'
  have nz := aq_live w hy' nH ny
  exact (abc_order w hx hz).resolve_right fun zx =>
    read_no_back w (abc_power_strict w hz nz hx nx zx nd zd xd) (within_trans w ut tB)

/-- Since n = abc and each summand is at most c, cn ≤ c^4. -/
theorem abc_occurrence_growth_gap (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (two : IntrinsicSum Q e e i) (four : IntrinsicSum Q i i d)
    (cd' : rpow_at Q e o c d x) (cn : am_mul Q e o c n y) : Within Q e o y x := by
  obtain ⟨_,_,hn,_⟩ := abc_positive w point
  exact abc_fourth w point two four (aq_comm w cn (cd_axis w hn)) cd'

#print axioms abc_occurrence_fourth
#print axioms abc_occurrence_growth_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
