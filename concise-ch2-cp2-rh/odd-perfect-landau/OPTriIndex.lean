import OPQuadNonunit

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

/-- For (1+y)^n = 1+yb, a power of an odd prime dividing b
    must divide n whenever the prime also divides y. -/
theorem op_tri_return (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (odd : ¬ CountDvd Q e o d p) (pk : rpow_at Q e o p k a)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (py : CountDvd Q e o p y) (ey : IntrinsicSum Q e y x)
    (xn : rpow_at Q e o x n v) (yb : am_mul Q e o y b z)
    (ez : IntrinsicSum Q e z v) (ab : CountDvd Q e o a b) : CountDvd Q e o a n := by
  obtain ⟨i,hi,ai⟩ := ab
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pk p).1 am_refl)
  obtain ⟨c,hc,ya⟩ := cd_mul w hy ha
  have ve := residue_symm (residue_add_multiple w (count_one w) hc (aq_live w ya ny na) hi
    (am_compose w ya ai yb) ez)
  have pe : ¬ CountDvd Q e o p e := by
    rintro ⟨j,hj,pj⟩
    exact hp.2.2.1 (factor_one w hp.1 hj pj).1
  exact op_return_order w two hp odd pk hy ny py (count_one w) pe
    (am_one_right w (cd_axis w hy)) ey ya xn ve

/-- If all prime divisors of b are odd and divide y, the
    entire multiplier b divides the return index n. -/
theorem op_tri_index (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ey : IntrinsicSum Q e y x)
    (xn : rpow_at Q e o x n v) (nn : ¬ SameRow Q n o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (yb : am_mul Q e o y b z) (ez : IntrinsicSum Q e z v)
    (rule : ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
      (¬ CountDvd Q e o d p) ∧ CountDvd Q e o p y) : CountDvd Q e o b n := by
  apply (multiplicity_order w hb nb (rpow_count xn) nn).mpr
  intro p i j hp bi nj
  rcases hs_row_cases w i o with io|live
  · exact ⟨j,tally_output w (hit_weight w p) nj,(ag_rows w (am_rev io) am_refl am_refl).mp
      (((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1)⟩
  obtain ⟨odd,py⟩ := rule p hp ((multiplicity_support w hp bi).mpr live)
  obtain ⟨a,pi,ab⟩ := (multiplicity_greatest w hp bi).1
  exact (multiplicity_power_test w hp nj pi).mp
    (op_tri_return w two hp odd pi hy ny py ey xn yb ez ab)

#print axioms op_tri_return
#print axioms op_tri_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
