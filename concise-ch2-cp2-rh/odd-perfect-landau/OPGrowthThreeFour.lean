import OPGrowthThreeBase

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

/-- The next square fits into two copies of the old square.
    The same comparison holds after multiplication by g. -/
theorem op_growth_three_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hg : rc_count Q e o g)
    (hi : rc_count Q e o i) (ti : Within Q e o t i) (ij : IntrinsicSum Q i e j)
    (ii : am_mul Q e o i i r) (gr : am_mul Q e o g r s)
    (jj : am_mul Q e o j j u) (gu : am_mul Q e o g u v)
    (ha : rc_count Q e o a) (la : am_mul Q e o l a b)
    (sa : Smaller Q e o s a) : Smaller Q e o v b := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hr := count_mul w hi hi ii
  obtain ⟨x,hx,dr⟩ := cd_mul w hd hr
  obtain ⟨y,_,gx⟩ := cd_mul w hg hx
  have ux := op_double_growth_square w two three hi ti ij ii dr jj
  have vy := op_within_mul w hg ux gu gx
  have ds := (ri_double w two).mpr (ag_distrib w ((ri_double w two).mp dr) gr gr gx)
  obtain ⟨z,_,da⟩ := cd_mul w hd ha
  have yz := op_growth_three_scale w hd (roc_live w one two) sa ds da
  have dl : Within Q e o d l := ⟨d,hd,(ri_double w two).mp (op_four w two three four)⟩
  have zb := op_within_mul w ha dl (aq_comm w da (cd_axis w ha)) (aq_comm w la (cd_axis w ha))
  have hj := rc_succ hi ij
  have hv := count_mul w hg (count_mul w hj hj jj) gu
  exact (op_bound w (count_mul w hl ha la) hv).resolve_left
    (fun bv => read_no_back w yz (within_trans w zb (within_trans w bv vy)))

/-- The fixed multiplier 2·3² times the squared length stays
    strictly below 4^k from exponent five onwards. -/
theorem op_growth_three_four (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (tt : am_mul Q e o t t u) (du : am_mul Q e o d u g)
    (pow : rpow_at Q e o l k a) (ke : IntrinsicSum Q k e j)
    (jj : am_mul Q e o j j r) (gr : am_mul Q e o g r s)
    (big : Within Q e o m k) : Smaller Q e o s a := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hm := rc_succ hl five
  have hg := count_mul w hd (count_mul w ht ht tt) du
  refine (rpow_induct pow (fun i x => rc_count Q e o x ∧
    ∀ j r s, IntrinsicSum Q i e j → am_mul Q e o j j r → am_mul Q e o g r s →
      Within Q e o m i → Smaller Q e o s x) ?_ ?_).2 j r s ke jj gr big
  · intro i x io xe
    refine ⟨count_move w one (am_rev xe),?_⟩
    rintro _ _ _ _ _ _ ⟨v,hv,mv⟩
    exact (roc_live w hl five (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl io).mp mv)).1).elim
  rintro i n x y px ⟨hx,ih⟩ ie ly
  refine ⟨count_mul w hl hx ly,?_⟩
  intro j' r' s' ne square prod mn
  have hn := rc_succ (rpow_count px) ie
  obtain ⟨v,hv,lv⟩ := (op_shift w (an_swap w five) (an_swap w ie)).mp mn
  rcases rc_cases hv with vo|⟨q,hq,qe⟩
  · have li := (rc_add_zero w vo).mp lv
    have nm := (an_group w).single ((ag_rows w (am_rev li) am_refl am_refl).mp ie) five
    have pm := rpow_move w (rpow_succ px ie ly) am_refl nm am_refl
    exact op_growth_three_base w two three four five tt du pm
      ((ag_rows w nm am_refl am_refl).mp ne) square prod
  have mi : Within Q e o m i := ⟨q,hq,bezout_translate w (an_swap w qe) five lv⟩
  have tn : Within Q e o t n := within_trans w ⟨d,hd,az_rotate w four two five⟩ mn
  obtain ⟨b,hb,nn⟩ := cd_mul w hn hn
  obtain ⟨c,_,gb⟩ := cd_mul w hg hb
  exact op_growth_three_step w two three four hg hn tn ne nn gb square prod hx ly
    (ih n b c ie nn gb mi)

#print axioms op_growth_three_step
#print axioms op_growth_three_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
