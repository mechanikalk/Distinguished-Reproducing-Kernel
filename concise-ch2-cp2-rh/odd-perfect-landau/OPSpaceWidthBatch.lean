import OPSpaceWidthFactor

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

/-- The product capturing shared divisors stays strictly below
    two to the power twenty times the square of the width. -/
theorem op_space_width_batch {C J N W T U V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (eight : am_mul Q e o l d i) (nine : IntrinsicSum Q i e N) (ten : IntrinsicSum Q N e W)
    (twenty : am_mul Q e o d W T) (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (dj : am_mul Q e o d J z) (cz : Within Q e o C z)
    (lc : am_mul Q e o l C m) (dm : rpow_at Q e o d m v)
    (hg : rc_count Q e o g) (gv : Within Q e o g v) (batch : OPBatch Q e o g o J U)
    (tj : am_mul Q e o T J b) (bj : am_mul Q e o b J V) (dv : rpow_at Q e o d V y) :
    Smaller Q e o U y := by
  have one := count_one w
  have hd := rc_succ one two
  obtain ⟨x,hx,gj⟩ := cd_mul w hg hJ
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have hn := rc_succ ha ae
  obtain ⟨L,Y,hL,lb,dl,ny⟩ := op_space_width_factor w two three four eight nine ten twenty
    hJ nJ dj cz lc dm hg gv gj xx ae tj
  obtain ⟨A,_,na,_⟩ := rpow_total w (cd_axis w hn) hJ
  obtain ⟨B,_,yb,_⟩ := rpow_total w (cd_axis w (op_period_power_count w hd dl)) hJ
  have ub := within_trans w (op_batch_ceiling w hg hJ batch gj xx ae na)
    (op_pow_base w hn na yb ny)
  obtain ⟨r,_,lj⟩ := cd_mul w hL hJ
  have rv := op_growth_three_scale w hJ nJ lb
    (aq_comm w lj (cd_axis w hJ)) (aq_comm w bj (cd_axis w hJ))
  exact op_limit_strict w (op_batch_live w hg (rc_null am_refl) batch).2.1
    (op_period_power_count w hd dv) ub (op_pow_rise w hd ⟨e,one,am_one_live w,two⟩
      (op_iterated_power w dl yb lj) dv rv)

#print axioms op_space_width_batch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
