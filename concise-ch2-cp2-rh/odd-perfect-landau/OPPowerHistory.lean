import OPPowerLimit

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

/-- A dividing power divides the full power of the same prime.
    Its square is therefore bounded by the full square, which
    lies strictly below the odd perfect endpoint. -/
theorem op_power_square_limit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (an : CountDvd Q e o a n)
    (aa : am_mul Q e o a a h) : Smaller Q e o h n := by
  have hn := (count_read_counts w read.2).1
  obtain ⟨j,b,m,tj,full,hm,_,bm,free⟩ := op_strip w hp hn read.1
  have ta := (multiplicity_power w hp pow p).1 am_refl
  have tb := (multiplicity_power w hp full p).1 am_refl
  have ha := (tally_input w ta).1
  obtain ⟨hb,nb⟩ := tally_input w tb
  have kj := (multiplicity_power_test w hp tj pow).mp an
  have ab := divisor_within w ha nb ((multiplicity_power_test w hp tb pow).mpr kj)
  obtain ⟨r,hr,nr,br⟩ := op_power_limit w two three four read odd perfect hp full hm bm free
  obtain ⟨u,_,bb⟩ := cd_mul w hb hb
  obtain ⟨v,hv,prod⟩ := cd_mul w hb hr
  have un : Smaller Q e o u n := ⟨v,hv,aq_live w prod nb nr,ag_distrib w br bb prod bm⟩
  obtain ⟨z,_,ba⟩ := cd_mul w hb ha
  have hu := op_target_bound w ha ab aa ba (op_within_mul w hb ab ba bb)
  exact (op_bound w hn (count_mul w ha ha aa)).resolve_left
    (fun nh => read_no_back w un (within_trans w nh hu))

/-- Every dividing prime power in a perfect even-input norm is
    at most the input. One earlier even norm contains that whole
    power, including all the copies of the prime being tested. -/
theorem op_power_history (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (read : DivisorRead Q e o b j u) (perfect : IntrinsicSum Q b b u)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k q) (qb : CountDvd Q e o q b) :
    Within Q e o q x ∧
      ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
        Smaller Q e o y q ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s := by
  have hd := rc_succ (count_one w) two
  have odd : ¬ CountDvd Q e o d b := by
    intro db
    obtain ⟨i,hi,di⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩) db ae
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hi di).1)
  obtain ⟨hq,nq⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨h,_,qq⟩ := cd_mul w hq hq
  have hb := op_power_square_limit w two three four read odd perfect hp pow qb qq
  have ha : Within Q e o h a := by
    obtain ⟨v,hv,_,hv'⟩ := id hb
    exact (odd_upper w ae (show Within Q e o h b from ⟨v,hv,hv'⟩)).resolve_right
      (fun eq => read_no_back w hb ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
  have qx : Within Q e o q x := by
    apply (op_bound w hq hx).resolve_right
    rintro ⟨r,hr,nr,xr⟩
    obtain ⟨v,_,prod⟩ := cd_mul w hq hx
    obtain ⟨z,hz,qr⟩ := cd_mul w hq hr
    have vh : Smaller Q e o v h := ⟨z,hz,aq_live w qr nq nr,ag_distrib w xr prod qr qq⟩
    have av := op_within_mul w hx ⟨r,hr,xr⟩ xx (aq_comm w prod (cd_axis w hx))
    exact read_no_back w vh (within_trans w ha av)
  have nx : ¬ SameRow Q x o := by
    obtain ⟨r,hr,qr⟩ := qx
    exact fun xo => nq (ro_proper w (roc_nonnegative w hq) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl xo).mp qr)).1
  exact ⟨qx,op_smaller_return w two hx nx dx xx ae hq qb qx⟩

#print axioms op_power_square_limit
#print axioms op_power_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
