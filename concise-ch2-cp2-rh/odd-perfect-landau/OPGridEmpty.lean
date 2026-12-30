import OPGridBins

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

variable {H : X → X → Prop}

theorem op_grid_empty (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) (io : SameRow Q i o) :
    OPGridBins Q e o (fun _ a => SameRow Q a o) b i o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) o
  refine rc_induct hb (fun j => OPGridBins Q e o (fun _ a => SameRow Q a o) j i o)
    (fun _ jo _ start _ => start _ _ _ jo io am_refl) ?_
  exact fun _ _ _ old il => op_grid_push old il am_refl (rc_null am_refl)
    (rc_null am_refl) (am_zero_right w (cd_axis w (rc_null am_refl))) zero.2 ((rc_add_zero w am_refl).mpr am_refl) zero.2

/-- When the label is outside the prefix, keep the entire count. -/
theorem op_grid_skip (w : rw_marked Q e o f M D P)
    (read : OPGridBins Q e o H b n s) (br : Within Q e o b r) :
    OPGridBins Q e o (OPGridInc Q e H r) b n s := by
  refine (read (fun i j k => rc_count Q e o i ∧
    (Within Q e o i r → OPGridBins Q e o (OPGridInc Q e H r) i j k)) ?_ ?_).2 br
  · exact fun _ _ _ io jo ko => ⟨rc_null io,fun _ _ start _ => start _ _ _ io jo ko⟩
  intro i j k l m u a t v old il hit ha ht aa at' ja kt
  refine ⟨rc_succ old.1 il,?_⟩
  intro lr
  have ir := within_trans w (show Within Q e o i l from ⟨e,count_one w,il⟩) lr
  have diff : ¬ SameRow Q i r := fun eq => read_no_back w
    (show Smaller Q e o i l from ⟨e,count_one w,am_one_live w,il⟩)
    (within_trans w lr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
  exact op_grid_push (old.2 ir) il ⟨a,hit,.inr ⟨diff,am_refl⟩⟩ ha ht aa at' ja kt

#print axioms op_grid_empty
#print axioms op_grid_skip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
