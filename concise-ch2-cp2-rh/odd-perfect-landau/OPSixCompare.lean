import OPSixSplit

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

/-- The geometric bound and six copies of the power suffice. -/
theorem op_six_compare (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (jv : am_mul Q e o j v u)
    (ta : am_mul Q e o t a i) (ii : IntrinsicSum Q i i c)
    (low : Within Q e o c u) (lp : am_mul Q e o l p z) : Smaller Q e o z v := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hb := count_mul w hp.1 hj pj
  have hz := count_mul w hl hp.1 lp
  obtain ⟨g,hg,db⟩ := cd_mul w hd hb
  obtain ⟨m,_,dg⟩ := cd_mul w hd hg
  have lb := am_compose w (op_four w two three four) db dg
  have zj := am_compose w lp pj lb
  have mc := op_growth_three_scale w hd (roc_live w (count_one w) two)
    (op_power_odd_bound w two three hr odd pow power db ta) dg ((ri_double w two).mpr ii)
  exact (op_bound w hv hz).resolve_left fun vz =>
    read_no_back w mc (within_trans w low
      (op_within_mul w hj vz jv (aq_comm w zj (cd_axis w hj))))

/-- Once five copies fit, the next unequal multiple has at least six. -/
theorem op_six_next (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (five : IntrinsicSum Q t d l)
    (hl : rc_count Q e o l) (ha : rc_count Q e o a) (av : CountDvd Q e o a v)
    (fa : am_mul Q e o l a b) (ta : am_mul Q e o t a i) (ii : IntrinsicSum Q i i c)
    (low : Within Q e o b v) (diff : ¬ SameRow Q b v) : Within Q e o c v := by
  obtain ⟨g,hg,bg⟩ := low
  have ag := cd_diff w ha hg ⟨l,hl,aq_comm w fa (cd_axis w ha)⟩ av bg
  have ng : ¬ SameRow Q g o := fun go => diff ((rc_add_zero w go).mp bg)
  obtain ⟨u,_,da⟩ := cd_mul w (rc_succ (count_one w) two) ha
  have ua := ad_right w (an_group w) three da am_one_left ta
  have iu := ad_right w (an_group w) five ta da fa
  exact (op_shift w (bezout_translate w ua iu ii) bg).mpr (divisor_within w ha ng ag)

#print axioms op_six_compare
#print axioms op_six_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
