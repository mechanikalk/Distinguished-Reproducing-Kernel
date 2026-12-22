import AbcLateRange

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- One degree below U uses just the first available index,
    determined by j+1 = 2r(h+1). -/
def AbcLateStage (Q : X → X → Prop) (e o d h Y U a t : X) : Prop :=
  ∀ r T i j l W A, rpow_at Q e o d t r → Smaller Q e o r U →
    IntrinsicSum Q r r T → IntrinsicSum Q h e i → rc_count Q e o j →
    IntrinsicSum Q j e l → am_mul Q e o T i l →
    rpow_at Q e o Y T W → rpow_at Q e o a r A → AbcLayerRead Q e o j W A

/-- Enlarge the index and the cutoff without changing the
    prime-power tests. Transport the tested divisor by rows. -/
theorem abc_late_cover (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (kj : Within Q e o k j) (WZ : Within Q e o W Z)
    (ab : SameRow Q a b) (read : AbcLayerRead Q e o k W a) :
    AbcLayerRead Q e o j Z b := by
  intro p n s t u y z hp hn ns nn tu py pz yb
  obtain ⟨c,hc,cW,pick,zc⟩ := read p n s t u y z hp hn ns nn tu py pz
    (cd_move w yb am_refl (am_rev ab))
  exact ⟨c,hc,within_trans w cW WZ,abc_quiet_lower w hj kj pick,zc⟩

/-- Any representatives of the arithmetic rows give the same verdict. -/
theorem abc_late_stage (w : rw_marked Q e o f M D P)
    (dr : rpow_at Q e o d t r) (rU : Smaller Q e o r U)
    (rr : IntrinsicSum Q r r T) (hi : IntrinsicSum Q h e i)
    (hj : rc_count Q e o j) (jl : IntrinsicSum Q j e l) (Ti : am_mul Q e o T i l)
    (YW : rpow_at Q e o Y T W) (aA : rpow_at Q e o a r A) :
    AbcLateStage Q e o d h Y U a t ↔ AbcLayerRead Q e o j W A := by
  refine ⟨fun all => all r T i j l W A dr rU rr hi hj jl Ti YW aA,?_⟩
  intro read q S g k L Z B dq _ qq hg hk kL Sg YZ aB
  have rq := rpow_unique w dr dq
  have TS := (an_group w).single ((ag_rows w rq rq am_refl).mp rr) qq
  have lL := am_congr w Ti Sg TS ((an_group w).single hi hg)
  have jk := abc_first_narrow_cancel w (an_swap w jl) (an_swap w kL)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr lL⟩
  exact abc_late_cover w hk jk
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (rpow_congr w YW YZ am_refl TS)⟩
    (rpow_congr w aA aB am_refl rq) read

#print axioms AbcLateStage
#print axioms abc_late_cover
#print axioms abc_late_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
