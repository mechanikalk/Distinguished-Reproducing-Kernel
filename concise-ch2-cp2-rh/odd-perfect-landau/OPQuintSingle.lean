import OPQuintCorrection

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

/-- If the exact block belongs to five, removing one five
    leaves exponent three. The resulting doubled correction
    is even and below r, whereas the length five is odd. -/
theorem op_quint_single {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (odd : ¬ CountDvd Q e o d F)
    (full : rpow_at Q e o F l y) (read : DivisorRead Q e o y i b) (br : SameRow Q b r)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m n) (fx : am_mul Q e o F x n)
    (back : OPFreePeriod Q e o r p m) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hf := op_five_prime w two three four five
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,_,cube,_⟩ := rpow_total w (cd_axis w hf.1) ht
  have fu := (rpow_step w cube four).mp full
  obtain ⟨c,_,um⟩ := cd_mul w (op_period_power_count w hf.1 cube) hm
  have cx := (am_cancel w hf.2.1 (op_reassociate w fu um ym) fx).mpr am_refl
  obtain ⟨v,hv,tl⟩ := cd_mul w ht hl
  obtain ⟨z,vv⟩ := plus v v
  obtain ⟨b',_,rl⟩ := cd_mul w hr.1 hl
  obtain ⟨k,_,fy⟩ := cd_mul w hf.1 (op_period_power_count w hf.1 full)
  have lb := am_move w (aq_comm w rl (cd_axis w hl)) am_refl (am_rev br) am_refl
  have eu := an_swap w (op_geometric w hf full read five fy lb)
  have eq := op_quint_correction w hr rr hg rg eg hs se rs gg hf.1 cube
    (rpow_succ full five fy) hl rl eu tl vv hm (am_move w um am_refl am_refl cx) back
  obtain ⟨j,hj,ll⟩ := cd_mul w hl hl
  obtain ⟨h,jj⟩ := plus j j
  have dl : Within Q e o d l := ⟨d,hd,az_rotate w three two four⟩
  obtain ⟨⟨k',hk',_,fk⟩,⟨m',hm',nm',hb⟩⟩ :=
    op_weight_bound w two hf odd dl full read hl five five ll jj
  have hr' : Smaller Q e o h r := ⟨m',hm',nm',(ag_rows w am_refl am_refl br).mp hb⟩
  have fh : Within Q e o F h := ⟨k',hk',fk⟩
  have fr := (op_bound w hr.1 hf.1).resolve_left (fun rf => read_no_back w hr' (within_trans w rf fh))
  have vj := op_within_mul w hl ⟨e,one,four⟩ (aq_comm w tl (cd_axis w hl)) ll
  have zh := op_within_mul w hd vj ((ri_double w two).mpr vv) ((ri_double w two).mpr jj)
  have zr := (op_bound w hr.1 (count_add w hv hv vv)).resolve_left
    (fun rz => read_no_back w hr' (within_trans w rz zh))
  have fz := residue_small_eq w hr.1 hf.1 (count_add w hv hv vv) fr zr eq
  exact odd ⟨v,hv,am_move w ((ri_double w two).mpr vv) am_refl am_refl (am_rev fz)⟩

#print axioms op_quint_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
