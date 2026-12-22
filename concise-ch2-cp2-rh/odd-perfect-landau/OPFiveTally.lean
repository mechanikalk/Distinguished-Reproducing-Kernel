import OPFiveEleven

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


/-- Missing a prime gives exactly zero in the tally of its row. -/
theorem op_five_tally_zero (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (miss : ¬ CountDvd Q e o p x) : CountMultiplicity Q e o p x o := by
  obtain ⟨i,ti⟩ := tally_exists w (hit_weight w p) hx nx
  have hi := tally_output w (hit_weight w p) ti
  rcases rc_cases hi with io|⟨j,hj,je⟩
  · exact tally_move w ti am_refl io
  exact (miss ((multiplicity_support w hp ti).mpr (roc_live w hj je))).elim

/-- Compare the two products on the same row. If the outside
    factors both miss the prime, the other two tallies agree. -/
theorem op_five_tally (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (pb : ¬ CountDvd Q e o p b)
    (pd : ¬ CountDvd Q e o p d) (vb : am_mul Q e o v b z) (dm : am_mul Q e o d m z)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (tv : CountMultiplicity Q e o p v h) : CountMultiplicity Q e o p m h := by
  obtain ⟨i,ti⟩ := tally_exists w (hit_weight w p) hm nm
  have tb := op_five_tally_zero w hp hb nb pb
  have td := op_five_tally_zero w hp hd nd pd
  have zh := ((an_group w).reversible.toProbeSum.zero (ra_origin w) h).1
  have zi := ((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1
  exact tally_move w ti am_refl (tally_unique w (hit_weight w p)
    (tally_product w td ti dm zi) (tally_product w tv tb vb (an_swap w zh)))

#print axioms op_five_tally_zero
#print axioms op_five_tally
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
