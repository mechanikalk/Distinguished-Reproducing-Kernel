import AbcQuietLower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d t : X}

/-- A root at three would identify three with two or give it the
    same remainder as one below four. Both identifications fail. -/
theorem abc_column_turn (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) :
    ¬ TurnRoot Q e o t := by
  intro root
  have g := an_group w
  have pt := count_prime_three w two three
  obtain ⟨h,four⟩ := g.reversible.toProbeSum.total t e
  rcases (count_prime_root_iff w pt two three four).mp root with td|te
  · exact am_one_live w (g.cancel three (g.reversible.toProbeSum.zero (ra_origin w) d).2 td)
  have th : Smaller Q e o t h := ⟨e,count_one w,am_one_live w,four⟩
  have eh : Smaller Q e o e h := ⟨t,pt.1,pt.2.1,an_swap w four⟩
  exact pt.2.2.1 (residue_small_eq w (rc_succ pt.1 four) pt.1 (count_one w) th eh te)

#print axioms abc_column_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
