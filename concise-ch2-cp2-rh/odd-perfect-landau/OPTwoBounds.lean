import OPSeven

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

/-- The scaled gap witnesses the comparison of the two products. -/
theorem op_within_mul (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m)
    (ab : Within Q e o a b) (ma : am_mul Q e o m a r) (mb : am_mul Q e o m b g) :
    Within Q e o r g := by
  obtain ⟨x,hx,ax⟩ := ab
  obtain ⟨y,hy,mx⟩ := cd_mul w hm hx
  exact ⟨y,hy,ag_distrib w ax ma mx mb⟩

theorem op_reassociate (w : rw_marked Q e o f M D P)
    (xy : am_mul Q e o x y a) (yz : am_mul Q e o y z b) (az : am_mul Q e o a z c) :
    am_mul Q e o x b c := by
  obtain ⟨v,xb,_⟩ := am_total w (ad_axis w xy) b
  exact am_move w xb am_refl am_refl (am_rev (am_assoc w xy yz az xb))

/-- A pass removes u and retains a. When p is at least t = m+1,
    cancelling u from tu ≤ u+a gives mu ≤ a. Adding ma to both
    sides compares the original sum and the retained sum. -/
theorem op_pass_bound (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (ha : rc_count Q e o a) (hm : rc_count Q e o m)
    (mt : IntrinsicSum Q m e t) (tp : Within Q e o t p)
    (ua : IntrinsicSum Q u a s) (pu : am_mul Q e o p u i) (is' : Within Q e o i s)
    (ms : am_mul Q e o m s r) (ta : am_mul Q e o t a g) : Within Q e o r g := by
  obtain ⟨y,_,mu⟩ := cd_mul w hm hu
  obtain ⟨z,_,tu⟩ := cd_mul w (rc_succ hm mt) hu
  have uy := ad_right w (an_group w) (an_swap w mt) am_one_left mu tu
  have ya := (op_shift w uy ua).mp (op_target_bound w hu tp tu pu is')
  obtain ⟨x,_,ma⟩ := cd_mul w hm ha
  have xy := an_swap w (ag_distrib w ua mu ma ms)
  have xa := ad_right w (an_group w) mt ma am_one_left ta
  exact (op_shift w xy xa).mpr ya

/-- With s = 2n the first pass gives 4n ≤ 3a. The next gives
    ma ≤ (m+1)b. Both comparisons meet at the same product 3ma. -/
theorem op_two_bounds (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hu : rc_count Q e o u) (ha : rc_count Q e o a)
    (hv : rc_count Q e o v) (hb : rc_count Q e o b) (hm : rc_count Q e o m)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (mn : IntrinsicSum Q m e x)
    (tp : Within Q e o t p) (nq : Within Q e o x q) (perfect : IntrinsicSum Q n n s)
    (ua : IntrinsicSum Q u a s) (vb : IntrinsicSum Q v b a)
    (pu : am_mul Q e o p u i) (qv : am_mul Q e o q v j)
    (is' : Within Q e o i s) (ja : Within Q e o j a)
    (lm : am_mul Q e o l m c) (tn : am_mul Q e o t x z)
    (ln' : am_mul Q e o c n r) (tb : am_mul Q e o z b g) : Within Q e o r g := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨k,_,dk⟩ := cd_mul w hd hn
  have ks := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dk) perfect
  have dn := am_move w dk am_refl am_refl ks
  obtain ⟨h,_,ds⟩ := cd_mul w hd (count_add w hu ha ua)
  obtain ⟨y,_,ta⟩ := cd_mul w ht ha
  have first := op_pass_bound w hu ha hd three tp ua pu is' ds ta
  obtain ⟨a',_,ma⟩ := cd_mul w hm ha
  obtain ⟨b',_,xb⟩ := cd_mul w (rc_succ hm mn) hb
  have second := op_pass_bound w hv hb hm mn nq vb qv ja ma xb
  have ln := am_compose w (op_four w two three four) dn ds
  have mh := op_reassociate w (aq_comm w lm (cd_axis w hm)) ln ln'
  obtain ⟨f',hf,mt⟩ := cd_mul w hm ht
  obtain ⟨j',_,fa⟩ := cd_mul w hf ha
  have my := op_reassociate w mt ta fa
  have ta' := op_reassociate w (aq_comm w mt (cd_axis w ht)) ma fa
  exact within_trans w (op_within_mul w hm first mh my)
    (op_within_mul w ht second ta' (op_reassociate w tn xb tb))

#print axioms op_within_mul
#print axioms op_reassociate
#print axioms op_pass_bound
#print axioms op_two_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
