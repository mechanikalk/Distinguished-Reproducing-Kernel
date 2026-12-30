import OPCarryLift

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

/-- Matched carries force equality of the starting offsets
    by propagation from a peak. -/
theorem op_carry_equal (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z) (hg : rc_count Q e o g)
    (ht : rc_count Q e o t) (hu : rc_count Q e o u)
    (same : ∀ i, rc_count Q e o i → ∃ d h,
      OPOrbitCarry Q e o r z g t i d ∧ OPOrbitCarry Q e o r z g u i h ∧ SameRow Q d h)
    (na : ¬ SameRow Q a o) (ra : rpow_at Q e o r a p)
    (pe : CongruentCount Q e o z p e)
    (first : OPOrbitOffset Q e o r z t u o x) (second : OPOrbitOffset Q e o r z t u e y) :
    SameRow Q x y := by
  obtain ⟨h,zz⟩ := (an_group w).reversible.toProbeSum.total z z
  refine op_peak_constant w (OPOrbitOffset Q e o r z t u) (count_add w hz.1 hz.1 zz)
    (fun _ => op_offset_exists w hr hz ht hu) (fun _ _ _ => op_offset_bound w zz)
    (fun _ _ _ _ _ _ ij => op_offset_single w hz ij)
    (rpow_count ra) na ?_ hg ?_ first second
  · rintro i j v _ ij ⟨hv,d,s,td,us,off⟩
    exact ⟨hv,d,s,op_orbit_period w hr hz ra pe ht ij td,op_orbit_period w hr hz ra pe hu ij us,off⟩
  intro i j k x y v hi ie ig fx fy fv
  obtain ⟨_,_,left,right,dh⟩ := same i hi
  exact op_carry_offset w hz left right dh ie ig fx fy fv

/-- Each step has only three possible carries. The two return
    laws thus force z ≤ 3^a whenever r misses the unit. -/
theorem op_carry_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (hz : CountPrime Q e o z)
    (rg : rpow_at Q e o r g b) (rb : IntrinsicSum Q r b c) (cm : CongruentCount Q e o z c m)
    (na : ¬ SameRow Q a o) (ra : rpow_at Q e o r a p)
    (pe : CongruentCount Q e o z p e) (la : rpow_at Q e o n a h)
    (ne : ¬ CongruentCount Q e o z r e) : Within Q e o z h := by
  have hn := rc_succ (rc_succ (count_one w) two) three
  apply (op_bound w hz.1 (op_period_power_count w hn la)).resolve_right
  intro hz'
  obtain ⟨t,u,ht,tz,hu,uz,diff,same⟩ :=
    op_carry_match w two three hr hz rg rb cm na ra pe la hz'
  obtain ⟨x,first⟩ := op_offset_exists w hr hz ht hu (rc_null am_refl)
  obtain ⟨y,second⟩ := op_offset_exists w hr hz ht hu (count_one w)
  have xy := op_carry_equal w hr hz (rpow_count rg) ht hu same na ra pe first second
  exact ne (op_orbit_close w hz hr nr ht tz hu uz diff first second xy)

#print axioms op_carry_equal
#print axioms op_carry_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
