import BPoReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f A B h i p d g j k : X}

/-- At p² the increment in each divisor pass is the new reading at p.
    Those two readings differ by the unit, so g + k = j + j + e. -/
theorem bin_square_data (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p d) (first : G d g) (middle : BODiv Q e o G d j)
    (last : BODiv Q e o (BODiv Q e o G) d k) :
    ∃ x y, IntrinsicSum Q g k x ∧ IntrinsicSum Q j j y ∧ IntrinsicSum Q y e x := by
  have plus := (an_group w).reversible.toProbeSum.total
  have pow := rpow_one w (cd_axis w hp.1)
  have next := bo_repeat_data w data
  have one : BODiv Q e o G e e := bo_initial w (cd_self w (count_one w)) unit
  obtain ⟨a,pa⟩ := next.1 p hp.1 hp.2.1
  obtain ⟨b,ae⟩ := plus a e
  have pb := bo_prime_step w next one hp pa ae
  have ag := bv_power w data hp pow pp pa first middle
  have bj := bv_power w next hp pow pp pb middle last
  obtain ⟨t,aj⟩ := plus a j
  obtain ⟨x,gk⟩ := plus g k
  obtain ⟨y,jj⟩ := plus j j
  exact ⟨x,y,gk,jj,defect_assoc w (az_rotate w (an_swap w ag) aj jj)
    (bp_swap w ae bj aj) gk⟩

/-- The initial coefficient keeps its unit at every depth. The same
    comparison therefore holds at retained and omitted primes alike. -/
theorem bin_square (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p d)
    (first : G d g) (middle : BODiv Q e o G d j)
    (last : BODiv Q e o (BODiv Q e o G) d k) :
    ∃ x y, IntrinsicSum Q g k x ∧ IntrinsicSum Q j j y ∧ IntrinsicSum Q y e x :=
  bin_square_data w (bo_layer w (bu_reading w hA hB mask).1 path).2
    (bk_unit w (bu_start am_refl am_refl) path) hp pp first middle last

#print axioms bin_square_data
#print axioms bin_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
