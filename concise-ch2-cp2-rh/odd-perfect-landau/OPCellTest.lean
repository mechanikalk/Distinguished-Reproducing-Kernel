import OPCellPart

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

/-- In the window 2L < n and 2n ≤ 5L, the grid misses the first
    mark of a whole return. Otherwise it contains even the power
    of the entire return at twice the number of grid positions. -/
theorem op_cell_test (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : am_mul Q e o m m L) (ll : IntrinsicSum Q L L z)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (first : OPFirstRow Q e o i x p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (zn : Smaller Q e o z n) (nn : IntrinsicSum Q n n u)
    (gl : am_mul Q e o h L v) (high : Within Q e o u v)
    (pow : rpow_at Q e o n z y) :
    (CountDvd Q e o p W ↔ CountDvd Q e o y W) ∧
    (CountDvd Q e o y W ↔ ¬ SameRow Q q e) := by
  obtain ⟨hp,xp,pn⟩ := (op_first_row_test w hi two hx dx xx ae).mp first
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hL := count_mul w hm hm mm
  have hn := rc_succ (count_mul w hx hx xx) ae
  have dl := (ri_double w two).mpr ll
  have nz := aq_live w dl (roc_live w (count_one w) two) (aq_live w mm nm nm)
  have back : CountDvd Q e o y W → CountDvd Q e o p W :=
    fun yw => cd_trans w pn (cd_trans w (op_cell_base w hn nz pow) yw)
  have miss : CountDvd Q e o p W → ¬ SameRow Q q e := by
    intro hit qe
    have np := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe
    obtain ⟨s,hs,ns,zs⟩ := zn
    exact op_cell_miss w hm mm ll run hp ⟨s,hs,ns,(ag_rows w am_refl am_refl np).mp zs⟩ hit
  suffices fill : (¬ SameRow Q q e) → CountDvd Q e o y W from
    ⟨⟨fun hit => fill (miss hit),back⟩,⟨fun yw => miss (back yw),fill⟩⟩
  intro ne
  have odd : ¬ CountDvd Q e o d n := fun dn =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hx dx xx ae).1 d hd (cd_self w hd) dn))
  have qn : CountDvd Q e o q n := ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
  have low := op_cell_five w two three four five hq (fun dq => odd (cd_trans w dq qn))
    (show TurnRoot Q e o q from ⟨x,a,n,hx,xx,ae,qn⟩) ne
  obtain ⟨c,pp⟩ := (an_group w).reversible.toProbeSum.total p p
  have cl := op_cell_window w (rc_succ hl five) (roc_live w hl five) hL hp.1 low pq nn gl high pp
  obtain ⟨qx,free,_⟩ := op_large w hx nx xx ae hp xp hq pq
  have nq : ¬ SameRow Q q o := fun qo => roc_live w (count_mul w hx hx xx) ae
    ((am_zero w pq).mpr (.inr qo))
  obtain ⟨g,hg,_,xg⟩ := xp
  have qp := within_trans w qx ⟨g,hg,xg⟩
  refine op_cell_collect w two hm nm run hW nW hx xx ae odd hn (cd_self w hn) ?_ dl pow
  intro r j b s hr _ rb bn bb
  have bp := op_cell_part w hp hq nq pq qp free hr rb bn
  exact within_trans w (op_limit_add w bp bp bb pp) cl

#print axioms op_cell_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
