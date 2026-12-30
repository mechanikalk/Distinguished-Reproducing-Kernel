import OPResidueTail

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

/-- Every prime row present in the endpoint has a full power whose
    divisor sum is divisible by r. -/
def OPResiduePart (Q : X → X → Prop) (e o r n : X) : Prop :=
  ∀ q k a i b, CountPrime Q e o q → CountDvd Q e o q n →
    CountMultiplicity Q e o q n k → rpow_at Q e o q k a →
    DivisorRead Q e o a i b → CountDvd Q e o r b

/-- Adjoin a supplying power. Its base is absent from the remainder,
    so its own multiplicity is exact and all other tallies are unchanged. -/
theorem op_residue_part_push (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (power : DivisorRead Q e o a c b) (rb : CountDvd Q e o r b)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (free : ¬ CountDvd Q e o p m) (am : am_mul Q e o a m n)
    (rest : OPResiduePart Q e o r m) : OPResiduePart Q e o r n := by
  intro q j y i z hq qn tj qy scan
  obtain ⟨l,tl⟩ := tally_exists w (hit_weight w q) hm nm
  rcases hs_row_cases w p q with pq|diff
  · have lo := (hs_row_cases w l o).resolve_right (fun nl =>
      free (cd_move w ((multiplicity_support w hq tl).mpr nl) (am_rev pq) am_refl))
    have tall := tally_product w ((multiplicity_power w hp pow q).1 pq) tl am
      ((rc_add_zero w lo).mpr am_refl)
    have kj := tally_unique w (hit_weight w q) tall tj
    have ay := rpow_congr w pow qy pq kj
    exact cd_move w rb am_refl (divisor_read_unique w power scan ay).2
  have tall := tally_product w ((multiplicity_power w hp pow q).2 diff) tl am
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1
  have lj := tally_unique w (hit_weight w q) tall tj
  have qm := (multiplicity_support w hq tl).mpr
    (fun lo => (multiplicity_support w hq tj).mp qn (am_trans (am_rev lj) lo))
  exact rest q l y i z hq qm tl (rpow_move w qy am_refl (am_rev lj) am_refl) scan

#print axioms OPResiduePart
#print axioms op_residue_part_push
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
