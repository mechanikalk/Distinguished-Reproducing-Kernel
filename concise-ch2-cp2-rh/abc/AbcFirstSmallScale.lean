import AbcFirstBranch

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d m n r s t x y A B C F H L : X}

/-- If t b ≤ L a and t is positive, the outer step gives
    (t+1) b² ≤ L (4ac). The two comparisons use b ≤ c and t+1 ≤ 4t. -/
theorem abc_first_small_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hL : rc_count Q e o L)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (tm : IntrinsicSum Q t e m)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (sum : IntrinsicSum Q a b c)
    (tb : am_mul Q e o t b x) (La : am_mul Q e o L a y) (xy : Within Q e o x y)
    (ac : am_mul Q e o a c r) (dr : am_mul Q e o d r s) (ds : am_mul Q e o d s A)
    (bb : am_mul Q e o b b B) :
    ∃ u v, am_mul Q e o m B u ∧ am_mul Q e o L A v ∧ Within Q e o u v := by
  have hd := rc_succ (count_one w) two
  have hc := count_add w ha hb sum
  have hr := count_mul w ha hc ac
  have hA := count_mul w hd (count_mul w hd hr dr) ds
  have hB := count_mul w hb hb bb
  obtain ⟨p,hp,dt⟩ := cd_mul w hd ht
  obtain ⟨q,_,dp⟩ := cd_mul w hd hp
  obtain ⟨z,hz,tB⟩ := cd_mul w ht hB
  obtain ⟨l,hl,Lr⟩ := cd_mul w hL hr
  have zl := abc_mul_mono w (count_mul w ht hb tb) hc xy ⟨a,ha,an_swap w sum⟩
    (am_compose w tb bb tB) (am_compose w La ac Lr)
  have mq := within_trans w (abc_double_ceiling w two ht nt (an_swap w tm) dt)
    (show Within Q e o p q from ⟨p,hp,(ri_double w two).mp dp⟩)
  obtain ⟨h,hh,dd⟩ := cd_mul w hd hd
  obtain ⟨u,_,mB⟩ := cd_mul w (rc_succ ht tm) hB
  obtain ⟨v,_,LA⟩ := cd_mul w hL hA
  obtain ⟨i,_,hz'⟩ := cd_mul w hh hz
  have qB := am_compose w (am_compose w dd dt dp) tB hz'
  have hl' := aq_quad w am_one_left (am_compose w dd dr ds) am_one_left Lr LA
  have ui := abc_mul_mono w (rc_succ ht tm) hB mq (abc_within_self w B) mB qB
  have iv := abc_mul_mono w hh hl (abc_within_self w h) zl hz' hl'
  exact ⟨u,v,mB,LA,within_trans w ui iv⟩

/-- At t = L (4L) the common factor L cancels. Multiply the
    resulting bound 4L b ≤ a by a and use a ≤ c on both factors. -/
theorem abc_first_small_finish (w : rw_marked Q e o f M D P)
    (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o)
    (dd : am_mul Q e o d d F) (hH : rc_count Q e o H)
    (LF : am_mul Q e o L F H) (LH : am_mul Q e o L H t)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (sum : IntrinsicSum Q a b c)
    (tb : am_mul Q e o t b x) (La : am_mul Q e o L a y) (xy : Within Q e o x y)
    (ab : am_mul Q e o a b r) (dr : am_mul Q e o d r s) (ds : am_mul Q e o d s A)
    (cc : am_mul Q e o c c C) (LA : am_mul Q e o L A n) : Within Q e o n C := by
  obtain ⟨q,hq,Hb⟩ := cd_mul w hH hb
  have Lq := aq_quad w LH am_one_left (am_one_right w (cd_axis w hL)) Hb tb
  have qa := (abc_order w hq ha).resolve_right fun aq =>
    read_no_back w ((abc_dilate w ha hq hL nL La Lq).mp aq) xy
  have ac : Within Q e o a c := ⟨b,hb,sum⟩
  have Hr := am_compose w LF (am_compose w dd dr ds) LA
  have prod := am_compose w Hb (aq_comm w ab (cd_axis w hb)) Hr
  exact abc_mul_mono w hq (count_add w ha hb sum) (within_trans w qa ac) ac prod cc

#print axioms abc_first_small_step
#print axioms abc_first_small_finish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
