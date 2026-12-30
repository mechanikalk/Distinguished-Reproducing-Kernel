import BDLocal
import BSDCoefficient

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b i j k m n p q z N : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- At z = −3 the same prime columns give area 3 at shift 1
    and area 8 − N at shift 2, where N is the prime norm. -/
theorem bd_bound (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p N)
    (seq : HVSequence Q e o i p C)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jj : IntrinsicSum Q j j k)
    (qz : IntrinsicSum Q q z o)
    (read : BIShift Q e o C z e b) (other : BIShift Q e o C z n m) :
    SameRow Q b q ∧ IntrinsicSum Q N m k := by
  have grp := an_group w
  have rn := ad_axis w nn
  have rz := az_diff_axis w (an_sum_axis w am_unit rn en) (am_null w) qz
  obtain ⟨c,nc⟩ := grp.reversible.onto n N
  obtain ⟨_,eN⟩ := grp.reversible.toProbeSum.total e N
  have qc := defect_assoc w en nc eN
  have val := bsd_prime_trial w hi hp pn eN rz (ro_back w (an_swap w qc) qz) seq
  obtain ⟨l,cl⟩ := grp.reversible.onto c q
  obtain ⟨bc,step⟩ := bd_local (a := l) w hi seq pn eN val read other two cl (an_swap w en) rn
  have bq := grp.cancel (an_swap w bc) (an_swap w qc) am_refl
  have ql := (ag_rows w bq am_refl am_refl).mp (step.mp am_one_left)
  obtain ⟨_,qq⟩ := grp.reversible.toProbeSum.total q q
  have eq := az_rotate w two en ((ri_double w two).mp nn)
  exact ⟨bq,defect_assoc w nc (az_rotate w cl (an_swap w ql) qq)
    (bp_grid w eq eq jj two qq)⟩

#print axioms bd_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
