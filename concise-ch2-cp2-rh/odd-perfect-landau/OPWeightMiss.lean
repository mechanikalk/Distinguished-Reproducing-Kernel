import OPLinearCompare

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

/-- If a full power reads exactly r, the rest of x cannot
    have a return modulo r² with exponent missing r. -/
theorem op_weight_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s p) (gg : IntrinsicSum Q g g p)
    (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q) (dj : Within Q e o d j)
    (pow : rpow_at Q e o q j y) (read : DivisorRead Q e o y h b) (br : SameRow Q b r)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m x) :
    ¬ OPFreePeriod Q e o r t m := by
  intro period
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hj := rpow_count pow
  obtain ⟨k,je⟩ := plus j e
  have hk := rc_succ hj je
  obtain ⟨l,hl,le⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨v,hv,jl⟩ := cd_mul w hj hl
  obtain ⟨z,vv⟩ := plus v v
  have hz := count_add w hv hv vv
  obtain ⟨kz,zb⟩ := op_weight_bound w two hq odd dj pow read hl le je jl vv
  obtain ⟨u,_,rl⟩ := cd_mul w hr.1 hl
  have lb := am_move w (aq_comm w rl (cd_axis w hl)) am_refl (am_rev br) am_refl
  have hy := (count_read_counts w read.2).1
  obtain ⟨n,hn,qy⟩ := cd_mul w hq.1 hy
  have eu := an_swap w (op_geometric w hq pow read le qy lb)
  have qk := rpow_succ pow je qy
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
  have eq := op_linear_compare w hr rr hg ⟨g',hg',rg'⟩ eg hs se rs gg hl rl eu xk nj jl vv ac
  obtain ⟨i',hi',ni',zi⟩ := zb
  have zr : Smaller Q e o z r := ⟨i',hi',ni',(ag_rows w am_refl am_refl br).mp zi⟩
  obtain ⟨m',hm',_,km⟩ := id kz
  have kr := (op_bound w hr.1 hk).resolve_left (fun rk =>
    read_no_back w zr (within_trans w rk ⟨m',hm',km⟩))
  have same := residue_small_eq w hr.1 hk hz kr zr eq
  exact read_no_back w kz ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev same)⟩

#print axioms op_weight_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
