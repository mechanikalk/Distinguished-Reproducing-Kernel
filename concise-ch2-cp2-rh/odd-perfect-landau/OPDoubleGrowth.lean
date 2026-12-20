import OPDoublePeriod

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

/-- At length three the comparison reduces to 24 + 1 = 25.
    Both products 4·6 and 5·5 start at 4·5. -/
theorem op_double_growth_base (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (hp : rc_count Q e o p) (low : Within Q e o m p)
    (pp : am_mul Q e o p p a) (dl : am_mul Q e o d l b)
    (tt : am_mul Q e o t t r) (br : am_mul Q e o b r s)
    (ta : am_mul Q e o t a u) : Smaller Q e o s u := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hm := rc_succ hl five
  obtain ⟨i,hi,dt⟩ := cd_mul w hd ht
  obtain ⟨q,_,lm⟩ := cd_mul w hl hm
  obtain ⟨x,_,li⟩ := cd_mul w hl hi
  obtain ⟨y,hy,mm⟩ := cd_mul w hm hm
  have mi := bezout_translate w three (az_rotate w four two five) ((ri_double w two).mp dt)
  have ql := ag_distrib w mi lm (am_one_right w (cd_axis w hl)) li
  have qm := ag_distrib w five (aq_comm w lm (cd_axis w hm)) (am_one_right w (cd_axis w hm)) mm
  have xy := bezout_translate w five ql qm
  have bt := am_compose w (aq_comm w dl (cd_axis w hl)) dt li
  have tx := aq_comm w (am_compose w bt tt br) (cd_axis w ht)
  obtain ⟨z,_,ty⟩ := cd_mul w ht hy
  have sz : Smaller Q e o s z :=
    ⟨t,ht,roc_live w hd three,ag_distrib w xy tx (am_one_right w (cd_axis w ht)) ty⟩
  obtain ⟨v,_,pm⟩ := cd_mul w hp hm
  have ya := op_target_bound w hm low mm pm (op_within_mul w hp low pm pp)
  have hs := count_mul w (count_mul w hd hl dl) (count_mul w ht ht tt) br
  exact (op_bound w (count_mul w ht (count_mul w hp hp pp) ta) hs).resolve_left
    (fun us => read_no_back w sz (within_trans w (op_within_mul w ht ya ty ta) us))

/-- For i at least three, the two new summands i and i+1
    together fit inside 3i and hence inside the previous square. -/
theorem op_double_growth_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hi : rc_count Q e o i) (ti : Within Q e o t i) (ij : IntrinsicSum Q i e j)
    (ii : am_mul Q e o i i r) (dr : am_mul Q e o d r s)
    (jj : am_mul Q e o j j b) : Within Q e o b s := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have ei : Within Q e o e i := within_trans w ⟨d,hd,an_swap w three⟩ ti
  obtain ⟨v,_,di⟩ := cd_mul w hd hi
  obtain ⟨y,_,it⟩ := cd_mul w hi ht
  have jv := (op_shift w ij ((ri_double w two).mp di)).mpr ei
  have vi := ag_distrib w three (aq_comm w di (cd_axis w hi)) (am_one_right w (cd_axis w hi)) it
  obtain ⟨g,ig⟩ := (an_group w).reversible.toProbeSum.total i j
  have gy := (op_shift w ig (an_swap w vi)).mpr jv
  obtain ⟨x,_,prod⟩ := cd_mul w hi (rc_succ hi ij)
  have ri := ag_distrib w ij ii (am_one_right w (cd_axis w hi)) prod
  have xj := ad_right w (an_group w) ij prod am_one_left jj
  exact (op_shift w (az_rotate w ri ig xj) ((ri_double w two).mp dr)).mpr
    (within_trans w gy (op_within_mul w hi ti it ii))

/-- Doubling the power and at most doubling the square costs at most
    four copies. Multiplication by p covers these with the gap intact. -/
theorem op_double_growth_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (hp : rc_count Q e o p) (low : Within Q e o m p)
    (hi : rc_count Q e o i) (ti : Within Q e o t i) (ij : IntrinsicSum Q i e j)
    (hb : rc_count Q e o b) (db : am_mul Q e o d b c)
    (ii : am_mul Q e o i i r) (br : am_mul Q e o b r s)
    (jj : am_mul Q e o j j x) (cx : am_mul Q e o c x y)
    (hu : rc_count Q e o u) (up : am_mul Q e o u p z)
    (su : Smaller Q e o s u) : Smaller Q e o y z := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hr := count_mul w hi hi ii
  obtain ⟨v,_,dr⟩ := cd_mul w hd hr
  obtain ⟨a,_,ls⟩ := cd_mul w hl (count_mul w hb hr br)
  obtain ⟨n,_,lu⟩ := cd_mul w hl hu
  have cv := aq_quad w (op_four w two three four) br db dr ls
  have xv := op_double_growth_square w two three hi ti ij ii dr jj
  have hc := count_mul w hd hb db
  have ya := op_within_mul w hc xv cx cv
  have lp : Within Q e o l p := within_trans w ⟨e,one,five⟩ low
  have nz := op_within_mul w hu lp (aq_comm w lu (cd_axis w hu)) up
  obtain ⟨g,hg,ng,sg⟩ := su
  obtain ⟨h,hh,lg⟩ := cd_mul w hl hg
  have gap : Smaller Q e o a n :=
    ⟨h,hh,aq_live w lg (roc_live w ht four) ng,ag_distrib w sg ls lg lu⟩
  have hj := rc_succ hi ij
  have hy := count_mul w hc (count_mul w hj hj jj) cx
  exact (op_bound w (count_mul w hu hp up) hy).resolve_left
    (fun zy => read_no_back w gap (within_trans w nz (within_trans w zy ya)))

/-- For k at least two and p at least five, 2^(k+1) copies of
    the squared chain length fit strictly inside three copies of p^k. -/
theorem op_double_growth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (hp : rc_count Q e o p) (low : Within Q e o m p)
    (pow : rpow_at Q e o p k a) (ke : IntrinsicSum Q k e j)
    (dbl : rpow_at Q e o d j b) (jj : am_mul Q e o j j r)
    (br : am_mul Q e o b r s) (ta : am_mul Q e o t a u)
    (big : Within Q e o d k) : Smaller Q e o s u := by
  have law := an_group w
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  refine rpow_induct pow (fun i x => ∀ j b r s u, IntrinsicSum Q i e j →
    rpow_at Q e o d j b → am_mul Q e o j j r → am_mul Q e o b r s →
    am_mul Q e o t x u → Within Q e o d i → Smaller Q e o s u)
    ?_ ?_ j b r s u ke dbl jj br ta big
  · intro i x io _
    rintro _ _ _ _ _ _ _ _ _ _ ⟨v,hv,dv⟩
    exact (roc_live w one two (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl io).mp dv)).1).elim
  intro i n x y px ih ie py j' b' r' s' u' ne power square prod ty dn
  have hn := rc_succ (rpow_count px) ie
  obtain ⟨v,hv,ev⟩ := (op_shift w two (an_swap w ie)).mp dn
  rcases rc_cases hv with vo|⟨g,hg,ge⟩
  · have ei := (rc_add_zero w vo).mp ev
    have xp := rpow_congr w px (rpow_one w (cd_axis w hp)) am_refl (am_rev ei)
    have nd := law.single ((ag_rows w (am_rev ei) am_refl am_refl).mp ie) two
    have jt := law.single ((ag_rows w nd am_refl am_refl).mp ne) three
    have dl := rpow_succ (rpow_one w (cd_axis w hd)) two (op_four w two three four)
    have tb := rpow_move w power am_refl jt am_refl
    exact op_double_growth_base w two three four five hp low
      (am_move w py am_refl xp am_refl) ((rpow_step w dl three).mp tb)
      (am_move w square jt jt am_refl) prod ty
  have di : Within Q e o d i := ⟨g,hg,bezout_translate w (an_swap w ge) two ev⟩
  have tn := (op_shift w (an_swap w three) (an_swap w ie)).mpr di
  obtain ⟨c,_,dc,_⟩ := rpow_total w (cd_axis w hd) hn
  have closed : ∀ {b i x}, rc_count Q e o b → rpow_at Q e o b i x → rc_count Q e o x := by
    intro b i x hb bx
    exact rpow_induct bx (fun _ a => rc_count Q e o a)
      (fun _ _ _ ae => count_move w one (am_rev ae))
      (fun _ _ _ _ _ h _ ba => count_mul w hb h ba)
  have hc := closed hd dc
  obtain ⟨q,hq,nn⟩ := cd_mul w hn hn
  obtain ⟨z,_,cq⟩ := cd_mul w hc hq
  have hx := closed hp px
  obtain ⟨a',ha,tx⟩ := cd_mul w ht hx
  have up := am_compose w tx (aq_comm w py (cd_axis w hx)) ty
  exact op_double_growth_step w two three four five hp low hn tn ne hc
    ((rpow_step w dc ne).mp power) nn cq square prod ha up (ih n c q z a' ie dc nn cq tx di)

#print axioms op_double_growth_base
#print axioms op_double_growth_square
#print axioms op_double_growth_step
#print axioms op_double_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
