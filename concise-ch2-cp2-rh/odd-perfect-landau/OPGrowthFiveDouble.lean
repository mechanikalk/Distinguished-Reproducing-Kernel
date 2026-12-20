import OPGrowthFiveBase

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

/-- Once n reaches three, the next squared length fits in twice
    the current square. Multiplying by the same factor keeps the gap. -/
theorem op_growth_five_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hx : rc_count Q e o x) (hi : rc_count Q e o i) (ti : Within Q e o t i)
    (ij : IntrinsicSum Q i e j) (xi : am_mul Q e o x i m) (mm : am_mul Q e o m m a)
    (xa : am_mul Q e o x a b) (xj : am_mul Q e o x j n) (nn : am_mul Q e o n n c)
    (xc : am_mul Q e o x c r) (da : am_mul Q e o d u v)
    (bu : Smaller Q e o b u) : Smaller Q e o r v := by
  have hd := rc_succ (count_one w) two
  have hj := rc_succ hi ij
  obtain ⟨h,hh,ii⟩ := cd_mul w hi hi
  obtain ⟨k,hk,jj⟩ := cd_mul w hj hj
  obtain ⟨l,hl,dh⟩ := cd_mul w hd hh
  have kl := op_double_growth_square w two three hi ti ij ii dh jj
  obtain ⟨y,hy,xx⟩ := cd_mul w hx hx
  obtain ⟨p,_,yh⟩ := cd_mul w hy hh
  obtain ⟨q,_,yk⟩ := cd_mul w hy hk
  have ya := am_move w yh am_refl am_refl (am_congr w (aq_quad w xx ii xi xi yh) mm am_refl am_refl)
  have yc := am_move w yk am_refl am_refl (am_congr w (aq_quad w xx jj xj xj yk) nn am_refl am_refl)
  obtain ⟨s,hs,yl⟩ := cd_mul w hy hl
  have as' := ag_distrib w ((ri_double w two).mp dh) ya ya yl
  obtain ⟨z,hz,xs⟩ := cd_mul w hx hs
  have bz := (ri_double w two).mpr (ag_distrib w as' xa xa xs)
  have rz := op_within_mul w hx (op_within_mul w hy kl yc yl) xc xs
  have zv := op_growth_three_scale w hd (roc_live w (count_one w) two) bu bz da
  obtain ⟨p',hp',_,zp⟩ := id zv
  have hn := count_mul w hx hj xj
  exact (op_bound w (count_add w hz hp' zp) (count_mul w hx (count_mul w hn hn nn) xc)).resolve_left
    (fun vr => read_no_back w zv (within_trans w vr rz))

/-- For n ≥ 25 the exponential 2^(n-1) exceeds 10·(10n)². -/
theorem op_growth_five_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (gg : am_mul Q e o g g v) (dg : am_mul Q e o d g x)
    (ke : IntrinsicSum Q k e j) (pow : rpow_at Q e o d k y)
    (xj : am_mul Q e o x j m) (mm : am_mul Q e o m m n)
    (xn : am_mul Q e o x n z) (big : Within Q e o v j) : Smaller Q e o z y := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hg := op_five_prime w two three four five
  have hv := count_mul w hg.1 hg.1 gg
  have hx := count_mul w hd hg.1 dg
  have tg : Smaller Q e o t g := ⟨d,hd,roc_live w one two,az_rotate w four two five⟩
  have gv := divisor_within w hg.1 (aq_live w gg hg.2.1 hg.2.1)
    (show CountDvd Q e o g v from ⟨g,hg.1,gg⟩)
  refine rpow_induct pow (fun i u => ∀ j m n z, IntrinsicSum Q i e j →
    am_mul Q e o x j m → am_mul Q e o m m n → am_mul Q e o x n z →
    Within Q e o v j → Smaller Q e o z u) ?_ ?_ j m n z ke xj mm xn big
  · intro i u io _ j' _ _ _ ie _ _ _ vj
    have ej := (rc_add_zero w io).mp (an_swap w ie)
    have jt : Within Q e o j' t := ⟨d,hd,(ag_rows w ej am_refl am_refl).mp (an_swap w three)⟩
    exact (read_no_back w tg (within_trans w gv (within_trans w vj jt))).elim
  intro i k' u y' prev ih ik dy j' m' n' z' kj xm square prod vj
  obtain ⟨a,ha,va⟩ := vj
  rcases rc_cases ha with ao|⟨r,hr,re⟩
  · have same := (rc_add_zero w ao).mp va
    exact op_growth_five_base w two three four five gg dg
      ((ag_rows w am_refl am_refl (am_rev same)).mp kj) (rpow_succ prev ik dy)
      (am_move w xm am_refl (am_rev same) am_refl) square prod
  have hk := rc_succ (rpow_count prev) ik
  obtain ⟨s,vr⟩ := (an_group w).reversible.toProbeSum.total v r
  have sk := rc_injective w (bezout_translate w re vr va) kj am_refl
  have vk : Within Q e o v k' := ⟨r,hr,(ag_rows w am_refl am_refl sk).mp vr⟩
  have tk := within_trans w (show Within Q e o t g from ⟨d,hd,az_rotate w four two five⟩)
    (within_trans w gv vk)
  obtain ⟨b,hb,xb⟩ := cd_mul w hx hk
  obtain ⟨c,hc,bc⟩ := cd_mul w hb hb
  obtain ⟨p,_,xp⟩ := cd_mul w hx hc
  exact op_growth_five_step w two three hx hk tk kj xb bc xp xm square prod dy
    (ih k' b c p ik xb bc xp vk)

#print axioms op_growth_five_step
#print axioms op_growth_five_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
