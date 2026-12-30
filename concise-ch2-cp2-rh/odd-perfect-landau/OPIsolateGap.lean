import OPTailPoint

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


/-- The excess of v times the divisor reading over u times the
    input is g. We control it by Lg < n. If it is positive then
    four must divide u and must miss the weighted reading. -/
def OPIsolateAt (Q : X → X → Prop) (e o d l B L n s : X) : Prop :=
  ∃ u v r z g y, rc_count Q e o u ∧ Within Q e o u B ∧ CountDvd Q e o d u ∧
    rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ am_mul Q e o u n r ∧ am_mul Q e o v s z ∧
    (¬ CountDvd Q e o l z) ∧ rc_count Q e o g ∧ IntrinsicSum Q r g z ∧
    am_mul Q e o L g y ∧ Smaller Q e o y n ∧ (SameRow Q g o ∨ CountDvd Q e o l u)

/-- The unit is already a hit before a nonunit endpoint. -/
theorem op_isolate_sum (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (ne : ¬ SameRow Q n e) :
    Smaller Q e o n s := by
  have hn := (count_read_counts w read.2).1
  obtain ⟨a,_,t,ha,prev,ae,hit⟩ := (count_read_cases read.2).resolve_left (fun start => read.1 start.1)
  have na : ¬ SameRow Q a o := fun ao => ne (am_rev ((rc_add_zero w ao).mp (an_swap w ae)))
  rcases hit with ⟨_,_,ts⟩|⟨miss,_⟩
  · exact ⟨t,(count_read_counts w prev).2.2,(divisor_prefix_live w hn prev na).2,an_swap w ts⟩
  exact (miss (cd_self w hn)).elim

/-- A positive multiplier L cannot shrink g. -/
theorem op_isolate_gap {L : X} (w : rw_marked Q e o f M D P)
    (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o) (hg : rc_count Q e o g)
    (lg : am_mul Q e o L g y) : Within Q e o g y := by
  obtain ⟨i,hi,ie⟩ := (rc_cases hL).resolve_left nL
  obtain ⟨j,hj,ig⟩ := cd_mul w hi hg
  exact ⟨j,hj,ad_right w (an_group w) (an_swap w ie) am_one_left ig lg⟩

/-- Below the first full step, the higher coefficient must be on
    the input side. At equal coefficients either the last hit is
    the only one or four divides the weighted reading. -/
theorem op_isolate_order (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (ne : ¬ SameRow Q n e)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (un : am_mul Q e o u n r) (vs : am_mul Q e o v s z) (miss : ¬ CountDvd Q e o l z)
    (_hg : rc_count Q e o g) (rg : IntrinsicSum Q r g z) (gn : Smaller Q e o g n)
    (alt : SameRow Q g o ∨ CountDvd Q e o l u) : Smaller Q e o v u := by
  obtain ⟨hn,_,hs⟩ := count_read_counts w read.2
  obtain ⟨i,_,vn⟩ := cd_mul w hv hn
  apply (op_bound w hu hv).resolve_left
  rintro ⟨a,ha,ua⟩
  rcases hs_row_cases w a o with ao|na
  · have uv := (rc_add_zero w ao).mp ua
    rcases alt with go|lu
    · have rz := (rc_add_zero w go).mp rg
      exact read_no_back w (op_growth_three_scale w hv nv (op_isolate_sum w read ne) vn vs)
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
          (am_trans (am_rev rz) (am_congr w un vn uv am_refl))⟩
    exact miss (cd_trans w (cd_move w lu am_refl uv) ⟨s,hs,vs⟩)
  obtain ⟨j,_,an'⟩ := cd_mul w ha hn
  have jg := (op_shift w (ad_right w (an_group w) ua un an' vn) rg).mp
    (op_within_mul w hv (op_sum_bound w read) vn vs)
  exact read_no_back w gn (within_trans w (op_isolate_gap w ha na hn an') jg)

#print axioms OPIsolateAt
#print axioms op_isolate_sum
#print axioms op_isolate_gap
#print axioms op_isolate_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
