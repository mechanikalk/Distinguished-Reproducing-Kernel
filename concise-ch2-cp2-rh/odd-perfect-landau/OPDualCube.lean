import OPDualRead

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

/-- If b is smaller than a, then b³ ≤ ba² < a³. The strict
    step uses the positive square of the larger count. -/
theorem op_dual_cube_order (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (aa : am_mul Q e o a a i) (ax : am_mul Q e o a i x)
    (bb : am_mul Q e o b b j) (by' : am_mul Q e o b j y)
    (xy : Within Q e o x y) : Within Q e o a b := by
  apply (op_bound w ha hb).resolve_right
  intro ba
  obtain ⟨c,hc,nc,bc⟩ := id ba
  have na : ¬ SameRow Q a o := fun ao => nc (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w hc) ((ag_rows w am_refl am_refl ao).mp bc)).2
  have hi := count_mul w ha ha aa
  have bound : Within Q e o b a := ⟨c,hc,bc⟩
  have ji := op_mul_limits w ha hb bound bound bb aa
  obtain ⟨z,_,bi⟩ := cd_mul w hb hi
  have zx := op_growth_three_scale w hi (aq_live w aa na na) ba
    (aq_comm w bi (cd_axis w hi)) (aq_comm w ax (cd_axis w hi))
  exact read_no_back w zx (within_trans w xy (op_within_mul w hb ji by' bi))

theorem op_dual_cube (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (aa : am_mul Q e o a a i) (ax : am_mul Q e o a i x)
    (bb : am_mul Q e o b b j) (by' : am_mul Q e o b j y)
    (xy : SameRow Q x y) : SameRow Q a b :=
  count_bound_antisymm w
    (op_dual_cube_order w ha hb aa ax bb by' ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xy⟩)
    (op_dual_cube_order w hb ha bb by' aa ax ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev xy)⟩)

#print axioms op_dual_cube_order
#print axioms op_dual_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
