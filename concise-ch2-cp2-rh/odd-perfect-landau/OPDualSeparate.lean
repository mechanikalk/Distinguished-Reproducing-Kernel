import OPDualPartner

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

/-- The image marked by the return can sit strictly inside
    an immediate image missing a prescribed positive row. -/
theorem op_dual_separate (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o) :
    ∃ x n p A B C E, rc_count Q e o x ∧ rc_count Q e o n ∧ CountEven Q e o x ∧
      (∀ j, Turn Q e o j → OPColumnReturn Q e j x n) ∧
      pmv_pair Q A B ∧ A e n ∧ pmv_pair Q C E ∧ C e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) C) ∧
      Inside (RowMoved Q (rc_count Q e o) A) (RowMoved Q (rc_count Q e o) C) ∧
      (¬ RowMoved Q (rc_count Q e o) A p) ∧ (¬ RowMoved Q (rc_count Q e o) C z) ∧
      ¬ ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  obtain ⟨x,p,hx,⟨g,hg,_,zg⟩,even,hp,xp,all⟩ := op_first_row_split w hz
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have hn := rc_succ ha ae
  obtain ⟨A,B,pair,en⟩ := (ra_axis w (cd_axis w hn)).resolve_left (roc_live w ha ae)
  have ab := pmv_of pair
  obtain ⟨first,miss⟩ := all i hi
  have whole := op_first_row_whole w hi hx xx ae first
  obtain ⟨C,E,ce,ep,imm,⟨b,hit,cb⟩,_⟩ := first
  have ret := op_column_return w hi hx xx ae
  have pn := cd_move w ((count_image_action w ce ep b).mp cb) am_refl
    (am_rev ((ret b).mp hit))
  refine ⟨x,n,p,A,B,C,E,hx,hn,even,fun _ hj => (op_column_return w hj hx xx ae n).mpr am_refl,
    ab,en,ce,ep,imm,?_,?_,?_,?_⟩
  · exact fun {t} at' => (count_image_action w ce ep t).mpr
      (cd_trans w pn ((count_image_action w ab en t).mp at'))
  · exact fun ap => miss ((ret p).mpr (cd_antisymm w ((count_image_action w ab en p).mp ap) pn))
  · exact fun cz => read_no_back w xp (within_trans w
      (divisor_within w hp nz ((count_image_action w ce ep z).mp cz)) ⟨g,hg,zg⟩)
  exact fun cover => miss (whole.mpr ((count_action_cover w ab en).mpr cover))

#print axioms op_dual_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
