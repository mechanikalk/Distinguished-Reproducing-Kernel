import OPIsolateFactor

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


/-- Opposite weak and strict comparisons with the same doubled
    scale suffice to place a sum strictly below the endpoint. -/
theorem op_isolate_half (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (aa : IntrinsicSum Q a a x) (bb : IntrinsicSum Q b b y)
    (ab : IntrinsicSum Q a b s) (xn : Smaller Q e o x n)
    (yn : Within Q e o y n) : Smaller Q e o s n := by
  refine (op_bound w hn (count_add w ha hb ab)).resolve_left fun ns => ?_
  have ba := (op_shift w bb (an_swap w ab)).mp (within_trans w yn ns)
  exact read_no_back w xn (within_trans w ns ((op_shift w ab aa).mpr ba))

/-- An excess controlled by the new precision cannot coexist
    with a multiple of four on just one side of the equality. -/
theorem op_isolate_high {H : X} (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (hm : rc_count Q e o m)
    (lu : CountDvd Q e o l u) (um : am_mul Q e o u m r)
    (miss : ¬ CountDvd Q e o l z)
    (hg : rc_count Q e o g) (rg : IntrinsicSum Q r g z)
    (hg' : am_mul Q e o H g y) (ym : Smaller Q e o y m)
    (mh : Within Q e o m H) : False := by
  have go := op_isolate_zero w hH hg hg' ym mh
  exact miss (cd_move w (cd_trans w lu ⟨m,hm,um⟩) am_refl ((rc_add_zero w go).mp rg))

#print axioms op_isolate_half
#print axioms op_isolate_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
