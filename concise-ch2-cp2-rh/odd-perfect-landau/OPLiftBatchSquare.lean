import OPLiftBatchPull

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

variable {F H L U V W : X}

/-- With a unique index, the whole square dividing the product
    must come from the same individual reading. -/
theorem op_lift_batch_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p) (pp : am_mul Q e o p p h)
    (hf : rc_count Q e o F) (prod : OPBatch Q e o F o k V)
    (band : OPResidueBand Q e o k j) (fj : am_mul Q e o F j y)
    (yy : am_mul Q e o y y b) (be : IntrinsicSum Q b e s)
    (only : ∀ i z c n, rc_count Q e o i → Within Q e o i k →
      am_mul Q e o F i z → am_mul Q e o z z c → IntrinsicSum Q c e n →
      CountDvd Q e o p n → SameRow Q i j) : CountDvd Q e o h V ↔ CountDvd Q e o h s := by
  have zero : ∀ z, IntrinsicSum Q o z z :=
    fun z => ((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1
  refine ⟨?_,fun hs => cd_trans w hs (op_batch_include w hf (rc_null am_refl) prod
    band fj (zero y) yy be)⟩
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  refine op_batch_induct prod (fun l v => Within Q e o l k →
    CountDvd Q e o h v → CountDvd Q e o h s) ?_ ?_
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  · intro i v _ ve _ hv
    have pe := cd_move w (cd_trans w (show CountDvd Q e o p h from ⟨p,hp.1,pp⟩) hv) am_refl ve
    obtain ⟨t,ht,pt⟩ := pe
    exact (hp.2.2.1 (factor_one w hp.1 ht pt).1).elim
  intro i l r z c n v u old ih il fr rz zz ce nv lk hu
  obtain ⟨hi,hv,_⟩ := op_batch_live w hf (rc_null am_refl) old
  have hl := rc_succ hi il
  have fz := am_move w fr am_refl am_refl ((an_group w).single (zero r) rz)
  have hz := count_mul w hf hl fz
  have hn := rc_succ (count_mul w hz hz zz) ce
  have ik := within_trans w (show Within Q e o i l from ⟨e,count_one w,il⟩) lk
  rcases cd_decide w hp.1 hn with pn|miss
  · have lj := only l z c n hl lk fz zz ce pn
    have absent : ¬ CountDvd Q e o p v := by
      intro pv
      obtain ⟨t,g,x,a,m,tb,fg,gx,xx,ae,pm⟩ := op_batch_hit w hf (rc_null am_refl) old hp pv
      have fx := am_move w fg am_refl am_refl ((an_group w).single (zero g) gx)
      have tj := only t x a m tb.1 (within_trans w tb.2.2 ik) fx xx ae pm
      exact ((op_band_remove w il).mp tb).2 (am_trans tj (am_rev lj))
    have zy := am_congr w fz fj am_refl lj
    have ns := (an_group w).single ((ag_rows w (am_congr w zz yy zy zy) am_refl am_refl).mp ce) be
    exact cd_move w (op_power_cancel w hp pow hv hn absent (aq_comm w nv (cd_axis w hv)) hu)
      am_refl ns
  exact ih ik (op_power_cancel w hp pow hn hv miss nv hu)

#print axioms op_lift_batch_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
