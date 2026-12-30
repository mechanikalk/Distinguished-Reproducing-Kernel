import OPInsideCompare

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

/-- Every composite even-input return contributes its full
    multiplicity in both orders, including repeated factors. -/
theorem op_inside_full {G : X → X → Prop} {L W : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : am_mul Q e o m m L)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e n) (comp : ¬ CountPrime Q e o n)
    (tn : am_mul Q e o t n s) (gl : am_mul Q e o h L g)
    (sg : Within Q e o s g) (dl : am_mul Q e o d L z) (pow : rpow_at Q e o n z y) :
    CountDvd Q e o y W := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hh := rc_succ hl five
  have hn := rc_succ (count_mul w hx hx xx) ae
  have nn := roc_live w (count_mul w hx hx xx) ae
  have odd : ¬ CountDvd Q e o d n := fun dn =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hx dx xx ae).1 d hd (cd_self w hd) dn))
  have low : ∀ p, rc_count Q e o p → CountDvd Q e o p n → (¬ SameRow Q p e) →
      Within Q e o h p := fun p hp pn ne =>
    op_cell_five w two three four five hp (fun dp => odd (cd_trans w dp pn)) ⟨x,a,n,hx,xx,ae,pn⟩ ne
  refine op_cell_collect_level w two hm nm run hW nW hx xx ae odd hn (cd_self w hn) ?_ dl pow
  intro p i c u hp ni ti ic pc
  have pn := (multiplicity_support w hp ti).mpr ni
  obtain ⟨b,hb,pb⟩ := id pn
  have nb : ¬ SameRow Q b o := fun bo => nn ((am_zero w pb).mpr (.inr bo))
  have be : ¬ SameRow Q b e := by
    intro be
    have np := am_congr w pb (am_one_right w (cd_axis w hp.1)) am_refl be
    exact comp ⟨hn,nn,fun ne => hp.2.2.1 (am_trans (am_rev np) ne),
      fun _ _ hu hv uv => hp.2.2.2 _ _ hu hv (am_move w uv am_refl am_refl np)⟩
  have lower := low b hb ⟨p,hp.1,aq_comm w pb (cd_axis w hb)⟩ be
  obtain ⟨B,pi,bn⟩ := (multiplicity_greatest w hp ti).1
  obtain ⟨j,hj,ji⟩ := (rc_cases (rpow_count pi)).resolve_left ni
  obtain ⟨v,_,pj,_⟩ := rpow_total w (cd_axis w hp.1) hj
  have vb := op_unscale w hp.2.1 (op_period_power_count w hp.1 pj) ((rpow_step w pj ji).mp pi) pb bn
  obtain ⟨r,k,q,hr,tr,gr,ck,qb⟩ := op_inside_weight w two three hp (low p hp.1 pn hp.2.2.1)
    nb lower pj vb ji ic hh
  exact op_inside_compare w hr ht hh (roc_live w hl five) hp.1 (rc_succ (rpow_count pi) ic)
    (count_mul w hm hm mm) tr gr ck qb pb pc tn gl sg

#print axioms op_inside_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
