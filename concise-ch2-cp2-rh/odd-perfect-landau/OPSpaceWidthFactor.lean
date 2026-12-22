import OPSpacePick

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

/-- The last norm costs at most nineteen doublings per position.
    Keep the spare doubling for a strict batch bound. -/
theorem op_space_width_factor {C J N W T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (eight : am_mul Q e o l d i) (nine : IntrinsicSum Q i e N) (ten : IntrinsicSum Q N e W)
    (twenty : am_mul Q e o d W T) (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (dj : am_mul Q e o d J z) (cz : Within Q e o C z)
    (lc : am_mul Q e o l C m) (dm : rpow_at Q e o d m v)
    (hg : rc_count Q e o g) (gv : Within Q e o g v) (gj : am_mul Q e o g J x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (tj : am_mul Q e o T J b) :
    ∃ L Y, rc_count Q e o L ∧ Smaller Q e o L b ∧ rpow_at Q e o d L Y ∧ Within Q e o n Y := by
  have one := count_one w
  have hd := rc_succ one two
  have big : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  have hl := rc_succ (rc_succ hd three) four
  have hi := count_mul w hl hd eight
  have hN := rc_succ hi nine
  obtain ⟨k,hk,ik⟩ := cd_mul w hi hJ
  have mk := op_within_mul w hl cz lc (op_reassociate w eight dj ik)
  obtain ⟨G,_,dG,_⟩ := rpow_total w (cd_axis w hd) hk
  have gG := within_trans w gv (op_delete_pad w hd (roc_live w one two) dm mk dG)
  obtain ⟨I,_,dI,_⟩ := rpow_total w (cd_axis w hd) hJ
  obtain ⟨r,hr,nj⟩ := cd_mul w hN hJ
  have kr := ad_right w (an_group w) nine ik am_one_left nj
  have hG := op_period_power_count w hd dG
  obtain ⟨Z,hZ,gi⟩ := cd_mul w hG (op_period_power_count w hd dI)
  have xz := op_mul_limits w hG hJ gG (op_pow_covers w hd big dI) gj gi
  have dr := rpow_add w dG dI kr gi
  have hx := count_mul w hg hJ gj
  obtain ⟨B,_,zz⟩ := cd_mul w hZ hZ
  have ab := op_mul_limits w hZ hx xz xz xx zz
  obtain ⟨q,hq,wj⟩ := cd_mul w (rc_succ hN ten) hJ
  have rq := ad_right w (an_group w) ten nj am_one_left wj
  have qq := (ri_double w two).mp (op_reassociate w twenty wj tj)
  obtain ⟨A,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  obtain ⟨L,rs⟩ := (an_group w).reversible.toProbeSum.total r q
  have hL := count_add w hr hq rs
  obtain ⟨Y,_,dL,_⟩ := rpow_total w (cd_axis w hd) hL
  have by' := op_pow_rise w hd big (rpow_add w dr dr rr zz) dL
    ⟨J,hJ,nJ,bezout_translate w rq rr rs⟩
  exact ⟨L,Y,hL,⟨J,hJ,nJ,bezout_translate w rq (an_swap w rs) qq⟩,dL,
    op_many_succ w (op_limit_strict w (count_mul w hx hx xx) (op_period_power_count w hd dL) ab by') ae⟩

#print axioms op_space_width_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
