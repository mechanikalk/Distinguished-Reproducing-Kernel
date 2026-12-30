import BPfYoung

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- In the recurrence z + px = ay, the strict gap a² < 4p pays for
    at least one full x² in the comparison x² + 4xz ≤ 4y². -/
theorem bxq_square (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hp : rc_count Q e o p) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (two : IntrinsicSum Q e e n) (four : IntrinsicSum Q n n q)
    (aa : am_mul Q e o a a b) (qp : am_mul Q e o q p t) (gap : Smaller Q e o b t)
    (px : am_mul Q e o p x l) (ay : am_mul Q e o a y r) (next : IntrinsicSum Q z l r)
    (xx : am_mul Q e o x x c) (yy : am_mul Q e o y y u)
    (xz : am_mul Q e o x z v) (qv : am_mul Q e o q v i)
    (qu : am_mul Q e o q u j) (ci : IntrinsicSum Q c i k) : Within Q e o k j := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hn := rc_succ (count_one w) two
  have hq := count_add w hn hn four
  have hc := count_mul w hx hx xx
  have hl := count_mul w hp hx px
  have hr := count_add w hz hl next
  obtain ⟨A,hA,ax⟩ := cd_mul w ha hx
  obtain ⟨Y,hY,ny⟩ := cd_mul w hn hy
  obtain ⟨B,_,bc⟩ := cd_mul w (count_mul w ha ha aa) hc
  obtain ⟨T,_,tc⟩ := cd_mul w (count_mul w hq hp qp) hc
  obtain ⟨L,_,xl⟩ := cd_mul w hx hl
  obtain ⟨R,hR,xr⟩ := cd_mul w hx hr
  obtain ⟨U,_,nR⟩ := cd_mul w hn hR
  obtain ⟨V,_,qR⟩ := cd_mul w hq hR
  -- Read 4xr first as twice the product of ax and 2y.
  have Ay := am_compose w (aq_comm w ax (cd_axis w hx)) ay xr
  have AY := packet_commute w ny Ay nR
  obtain ⟨J,Bj⟩ := plus B j
  have young := bpf_twice w hA hY (rr_square_product w aa xx ax bc)
    (rr_square_product w ((ri_double w two).mpr four) yy ny qu) AY
    (ad_right w (an_group w) four nR nR qR) Bj
  -- Read that same product as 4xz + 4p x².
  have pc := bhc_assoc w px xx (aq_comm w xl (cd_axis w hl))
  have iT := ag_distrib w (ag_distrib w next xz xl xr) qv (bhc_assoc w qp pc tc) qR
  obtain ⟨d,hd,nd,bd⟩ := gap
  obtain ⟨D',_,cd⟩ := cd_mul w hc hd
  have pay := be_mono w hc (be_pos w hd nd) (am_one_right w (cd_axis w hc)) cd
  have DB := an_swap w (ag_distrib w bd (aq_comm w bc (cd_axis w hc)) cd
    (aq_comm w tc (cd_axis w hc)))
  obtain ⟨S,cB⟩ := plus c B
  obtain ⟨W,iS⟩ := plus i S
  have ST := bds_harmonic_add w pay (bo_inside w) cB DB
  have WV := bds_harmonic_add w (bo_inside w) ST iS iT
  exact be_skip w (defect_assoc w (an_swap w ci) cB iS) (an_swap w Bj)
    (within_trans w WV young)

#print axioms bxq_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
