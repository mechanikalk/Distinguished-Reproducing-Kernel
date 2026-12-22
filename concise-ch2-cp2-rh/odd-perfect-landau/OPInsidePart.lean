import OPInsideBatchBound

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

variable {G : X → X → Prop} {L W : X}

/-- Each prime whose full multiplicity misses the grid is itself
    a whole return in the part of the scan starting at m. -/
theorem op_inside_part (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mm : am_mul Q e o m m L)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (prod : OPBatch Q e o d o k u) (km : Within Q e o k m) (dk : am_mul Q e o d k x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (tn : am_mul Q e o t n s) (gl : am_mul Q e o h L g) (sg : Within Q e o s g)
    (hr : CountPrime Q e o r) (part : ¬ OPPrimePart Q e o r u W) :
    ∃ j b c v, OPResidueBand Q e o k j ∧ am_mul Q e o d j b ∧
      Within Q e o m b ∧ am_mul Q e o b b c ∧ IntrinsicSum Q c e v ∧ CountPrime Q e o v ∧
      SameRow Q v r := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hh := rc_succ (rc_succ ht four) five
  have hx := count_mul w hd (op_batch_live w hd (rc_null am_refl) prod).1 dk
  have hn := rc_succ (count_mul w hx hx xx) ae
  have ng := op_target_bound w hn (show Within Q e o e t from ⟨d,hd,an_swap w three⟩)
    am_one_left tn sg
  obtain ⟨z,hz,dl⟩ := cd_mul w hd (count_mul w hm hm mm)
  have bound : ∀ j b c v p y, OPResidueBand Q e o k j → am_mul Q e o d j b →
      Within Q e o m b → am_mul Q e o b b c → IntrinsicSum Q c e v →
      CountPrime Q e o p → CountDvd Q e o p v → rpow_at Q e o p z y → Within Q e o u y := by
    intro j b c v p y band dj _ bb ce hp pv pow
    have hb := count_mul w hd band.1 dj
    have odd : ¬ CountDvd Q e o d v := fun dv =>
      am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
        ((op_column_omit w hb ⟨j,band.1,dj⟩ bb ce).1 d hd (cd_self w hd) dv))
    have low := op_cell_five w two three four five hp.1 (fun dp => odd (cd_trans w dp pv))
      ⟨b,c,v,hb,bb,ce,pv⟩ hp.2.2.1
    exact op_inside_batch_bound w two hm nm mm hh gl hd prod km dk xx ae ng hp low dl pow
  obtain ⟨j,b,c,v,y,band,dj,mb,bb,ce,rv,pow,miss⟩ :=
    op_cell_bulk w hd (roc_live w (count_one w) two) hm mm run prod hz bound hr part
  have hb := count_mul w hd band.1 dj
  have hv := rc_succ (count_mul w hb hb bb) ce
  have bx := op_within_mul w hd band.2.2 dj dk
  have vn := (op_shift w (an_swap w ce) (an_swap w ae)).mpr (op_mul_limits w hx hb bx bx bb xx)
  obtain ⟨p,_,tv⟩ := cd_mul w ht hv
  have pg := within_trans w (op_within_mul w ht vn tv tn) sg
  obtain ⟨q,hq,rq⟩ := rv
  have qe := (hs_row_cases w q e).resolve_right fun ne =>
    miss (op_inside_full w two three four five hm nm mm run hW nW hb ⟨j,band.1,dj⟩ bb ce
      (fun prime => ne ((prime.2.2.2 r q hr.1 hq rq).resolve_left hr.2.2.1)) tv gl pg dl pow)
  have vr := am_congr w rq (am_one_right w (cd_axis w hr.1)) am_refl qe
  exact ⟨j,b,c,v,band,dj,mb,bb,ce,⟨hv,roc_live w (count_mul w hb hb bb) ce,
    fun ve => hr.2.2.1 (am_trans (am_rev vr) ve),
    fun _ _ hi hj ij => hr.2.2.2 _ _ hi hj (am_move w ij am_refl am_refl vr)⟩,vr⟩

#print axioms op_inside_part
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
