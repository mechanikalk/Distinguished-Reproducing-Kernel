import OPExactPair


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


/-- If a proper factor received the whole previous norm,
    cancellation would force its complementary factor to be one. -/
theorem op_exact_proper (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hh : rc_count Q e o h) (gh : am_mul Q e o g h r) (ne : ¬ SameRow Q h e)
    (gcd : CountGCD Q e o r q g) : ¬ CountDvd Q e o r q := by
  intro rq
  have rg := count_greatest w gcd (count_mul w hg hh gh)
    (cd_self w (count_mul w hg hh gh)) rq
  have gr : CountDvd Q e o g r := ⟨h,hh,gh⟩
  exact ne ((am_cancel w ng gh (am_one_right w (cd_axis w hg))).mpr (cd_antisymm w rg gr))

/-- Every composite norm on the positive even column admits a pair
    of later composite marks that split it simultaneously between
    their norms and between their cofactors. -/
theorem op_exact_split {R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hy : rc_count Q e o y)
    (ny : ¬ SameRow Q y o) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r) (no : ¬ CountPrime Q e o r)
    (hm : rc_count Q e o m)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (dR : CountDvd Q e o d R) :
    ∃ x n q z b s u v a, OPExactLater Q e o d R m x n q ∧ OPExactLater Q e o d R m z b s ∧
      Smaller Q e o y x ∧ Smaller Q e o x z ∧ am_mul Q e o q s u ∧ am_mul Q e o n b v ∧
      CountDvd Q e o r u ∧ CountDvd Q e o r v ∧
      (¬ CountDvd Q e o r q) ∧ (¬ CountDvd Q e o r s) ∧
      (¬ CountDvd Q e o r n) ∧ (¬ CountDvd Q e o r b) ∧
      CountDvd Q e o a r ∧ CountGCD Q e o q s a ∧ CountGCD Q e o q b a ∧
        CountGCD Q e o n s a ∧ CountGCD Q e o n b a := by
  have hc := count_mul w hy hy yy
  have nr := roc_live w hc ce
  have nc : ¬ SameRow Q c o := fun co => ((am_zero w yy).mp co).elim ny ny
  have re : ¬ SameRow Q r e := fun eq => nc
    (rc_injective w ce ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨g,h,hg,hh,gh,ge,he⟩ := (count_split w (rc_succ hc ce) nr re).resolve_left no
  have gr : CountDvd Q e o g r := ⟨h,hh,gh⟩
  have hg' := aq_comm w gh (cd_axis w hh)
  have hr : CountDvd Q e o h r := ⟨g,hg,hg'⟩
  obtain ⟨x,n,q,z,b,s,left,right,yx,xz,_,_,rq,rn,rs,rb,all⟩ :=
    op_exact_pair w two hy dy yy ce hg gr hh hr hm hR nR dR
  obtain ⟨_,_,_,hn,_,_,hq,_⟩ := id left
  obtain ⟨_,_,_,hb,_,_,hs,_⟩ := id right
  obtain ⟨u,_,qs⟩ := cd_mul w hq hs
  obtain ⟨v,_,nb⟩ := cd_mul w hn hb
  obtain ⟨a,gcd⟩ := count_gcd w hg hh
  have ng := fun go' => nr ((am_zero w gh).mpr (.inl go'))
  have nh := fun ho => nr ((am_zero w gh).mpr (.inr ho))
  exact ⟨x,n,q,z,b,s,u,v,a,left,right,yx,xz,qs,nb,
    op_pair_dvd w hh hs rq.2.2.1 rs.2.2.1 gh qs,
    op_pair_dvd w hh hb rn.2.2.1 rb.2.2.1 gh nb,
    op_exact_proper w hg ng hh gh he rq,op_exact_proper w hh nh hg hg' ge rs,
    op_exact_proper w hg ng hh gh he rn,op_exact_proper w hh nh hg hg' ge rb,
    cd_trans w gcd.2.1 gr,all a gcd⟩

#print axioms op_exact_proper
#print axioms op_exact_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
