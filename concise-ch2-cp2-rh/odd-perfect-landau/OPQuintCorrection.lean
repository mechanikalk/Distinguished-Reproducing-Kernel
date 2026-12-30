import OPQuintHigh

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- In X=q^j M, assume M returns modulo r² at a length
    missing r. If q^k=1+rl, comparing both k-th powers on
    that same X forces k to agree with 2jl modulo r. -/
theorem op_quint_correction (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s p) (gg : IntrinsicSum Q g g p)
    (hq : rc_count Q e o q) (pow : rpow_at Q e o q j y) (qk : rpow_at Q e o q k n)
    (hl : rc_count Q e o l) (rl : am_mul Q e o r l u) (eu : IntrinsicSum Q e u n)
    (jl : am_mul Q e o j l v) (vv : IntrinsicSum Q v v z)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m x) (period : OPFreePeriod Q e o r t m) :
    CongruentCount Q e o r k z := by
  have hj := rpow_count pow
  have hk := rpow_count qk
  have one := count_one w
  have hn := count_add w one (count_mul w hr.1 hl rl) eu
  have hy := op_period_power_count w hq pow
  obtain ⟨a,_,xk,_⟩ := rpow_total w (cd_axis w (count_add w one hg eg)) hk
  obtain ⟨c,_,nj,_⟩ := rpow_total w (cd_axis w hn) hj
  obtain ⟨i,_,yk,_⟩ := rpow_total w (cd_axis w hy) hk
  obtain ⟨j',_,jk⟩ := cd_mul w hj hk
  have ic := rpow_congr w (op_iterated_power w pow yk jk)
    (op_iterated_power w qk nj (aq_comm w jk (cd_axis w hk))) am_refl am_refl
  have ne := residue_symm (residue_add_multiple w one hr.1 hr.2.1 hl rl eu)
  obtain ⟨g',hg',rg'⟩ := rg
  have xe := residue_symm (residue_add_multiple w one hr.1 hr.2.1 hg' rg' eg)
  have ac := op_free_equal w hr rr hm ym xk (rpow_move w yk am_refl am_refl ic)
    (op_period_raise w hr.1 hr.2.1 xe xk) (op_period_raise w hr.1 hr.2.1 ne nj) period
  exact op_linear_compare w hr rr hg ⟨g',hg',rg'⟩ eg hs se rs gg hl rl eu xk nj jl vv ac

#print axioms op_quint_correction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
