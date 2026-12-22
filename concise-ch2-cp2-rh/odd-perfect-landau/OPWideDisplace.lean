import OPWideOpposite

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

/-- A single small displacement fully separates the cofactor
    from the unit. The input and the displacement are multiples
    of the same step. -/
theorem op_wide_displace (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dx : CountDvd Q e o d x)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (gj : am_mul Q e o g j x)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (bq : am_mul Q e o b q v) (vj : Within Q e o v j)
    (xk : IntrinsicSum Q x x k) (kp : Smaller Q e o k p) :
    ∃ y s t u, rc_count Q e o y ∧ CountDvd Q e o g y ∧ rc_count Q e o s ∧ rc_count Q e o t ∧
      IntrinsicSum Q s y x ∧ IntrinsicSum Q x y t ∧ am_mul Q e o b y u ∧ Smaller Q e o u x ∧ Smaller Q e o y x ∧
      CountGCD Q e o s n q ∧ CountCoprime Q e o t n ∧
      (SameRow Q q e ↔ SameRow Q y o) := by
  have hx := count_mul w hg hj gj
  have nx := aq_live w gj ng nj
  have nq : ¬ SameRow Q q o :=
    fun qo => roc_live w (count_mul w hx hx xx) ae ((am_zero w pq).mpr (.inr qo))
  obtain ⟨y,s,u,hy,gy,hs,sy,qs,bu,ux,yx,zero⟩ := op_wide_remainder w hg ng hj gj hb nb hq nq bq vj
  obtain ⟨t,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  have ht := count_add w hx hy xy
  have ns : ¬ SameRow Q s o := fun so => read_no_back w yx
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w so).mp (an_swap w sy)))⟩
  have nt : ¬ SameRow Q t o := fun to' => nx (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hy) ((ag_rows w am_refl am_refl to').mp xy)).1
  have sk := within_trans w (show Within Q e o s x from ⟨y,hy,sy⟩) ⟨x,hx,xk⟩
  have tk := (op_shift w xy xk).mpr ⟨s,hs,an_swap w sy⟩
  obtain ⟨left,right⟩ := op_wide_sides w two dx xx ae hp hq nq pq hs sy xy qs
    (op_limit_strict w hs hp.1 sk kp) (op_limit_strict w ht hp.1 tk kp) ns nt
  refine ⟨y,s,t,u,hy,gy,hs,ht,sy,xy,bu,ux,yx,left,right,?_,?_⟩
  · exact zero
  intro yo
  have qx := cd_move w qs am_refl ((rc_add_zero w yo).mp sy)
  exact (op_column_omit w hx qx xx ae).1 q hq (cd_self w hq) left.2.2.1

#print axioms op_wide_displace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
