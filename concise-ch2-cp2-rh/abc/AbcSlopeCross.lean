import AbcSlopeDivisor
import AbcSlopeEqual

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k m n p q r s u v x y z : X}

/-- Adding ai to both cross products carries aj + d = bi
    to ak + d = ic without changing the gap. -/
theorem abc_slope_cross (w : rw_marked Q e o f M D P)
    (left : AbcPoint Q e o a b c n r) (right : AbcPoint Q e o i j k m s)
    (aj : am_mul Q e o a j u) (bi : am_mul Q e o b i v) (gap : IntrinsicSum Q u d v) :
    ∃ A B, am_mul Q e o a k A ∧ am_mul Q e o i c B ∧ IntrinsicSum Q A d B := by
  obtain ⟨ha,hb,_,_,_,sum,_⟩ := left
  obtain ⟨hi,hj,_,_,_,add,_⟩ := right
  obtain ⟨t,_,ai⟩ := cd_mul w ha hi
  obtain ⟨A,_,ak⟩ := cd_mul w ha (count_add w hi hj add)
  obtain ⟨B,_,ic⟩ := cd_mul w hi (count_add w ha hb sum)
  have ut := ag_distrib w (an_swap w add) aj ai ak
  have vt := ad_right w (an_group w) (an_swap w sum) bi ai
    (aq_comm w ic (cd_axis w (count_add w ha hb sum)))
  exact ⟨A,B,ak,ic,an_swap w (az_rotate w (an_swap w gap) ut vt)⟩

/-- With both cross products at most xyz, their gap is strictly
    below xyz because both are positive. Divisibility forces it to vanish. -/
theorem abc_slope_cross_bound (w : rw_marked Q e o f M D P)
    (left : AbcPoint Q e o a b c n r) (right : AbcPoint Q e o i j k m s)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xa : CountDvd Q e o x a) (yb : CountDvd Q e o y b) (zc : CountDvd Q e o z c)
    (xi : CountDvd Q e o x i) (yj : CountDvd Q e o y j) (zk : CountDvd Q e o z k)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (aj : am_mul Q e o a j u) (bi : am_mul Q e o b i v)
    (uq : Within Q e o u q) (vq : Within Q e o v q) :
    SameRow Q a i ∧ SameRow Q b j ∧ SameRow Q c k := by
  have hu := count_mul w left.1 right.2.1 aj
  have hv := count_mul w left.2.1 right.1 bi
  have hq := count_mul w (count_mul w hx hy xy) hz pz
  rcases rc_distance w hu hv with ⟨d,hd,ud|vd⟩
  · obtain ⟨A,B,ak,ic,AB⟩ := abc_slope_cross w left right aj bi ud
    rcases hs_row_cases w d o with dz|nd
    · exact abc_slope_equal w left right ak ic ((rc_add_zero w dz).mp AB)
    have qd := abc_slope_divisor w left right hx hy hz xa yb zc xi yj zk xy pz ak ic hd AB
    have nu := aq_live w aj left.2.2.1 right.2.2.2.1
    have dv : Smaller Q e o d v := ⟨u,hu,nu,an_swap w ud⟩
    exact (read_no_back w dv (within_trans w vq (divisor_within w hq nd qd))).elim
  obtain ⟨B,A,ic,ak,BA⟩ := abc_slope_cross w right left
    (aq_comm w bi (cd_axis w right.1)) (aq_comm w aj (cd_axis w right.2.1)) vd
  rcases hs_row_cases w d o with dz|nd
  · exact abc_slope_equal w left right ak ic (am_rev ((rc_add_zero w dz).mp BA))
  have qd := abc_slope_divisor w right left hx hy hz xi yj zk xa yb zc xy pz ic ak hd BA
  have nv := aq_live w bi left.2.2.2.1 right.2.2.1
  have du : Smaller Q e o d u := ⟨v,hv,nv,an_swap w vd⟩
  exact (read_no_back w du (within_trans w uq (divisor_within w hq nd qd))).elim

#print axioms abc_slope_cross
#print axioms abc_slope_cross_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
