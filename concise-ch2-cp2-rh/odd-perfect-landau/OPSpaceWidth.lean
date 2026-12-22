import OPSpaceWidthCover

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

/-- For K = 288 choose a positive depth k beyond b and put
    n = (H+1)k and J = Kn. The fixed batch at step g fits strictly
    below (J^k)^k while g covers all positive counts through J+b+1. -/
theorem op_space_width {H K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i u j)
    (double : am_mul Q e o j d K) (hb : rc_count Q e o b) (hH : rc_count Q e o H) :
    ∃ h k n J v c g F U x y, IntrinsicSum Q H e h ∧ rc_count Q e o k ∧
      (¬ SameRow Q k o) ∧ Smaller Q e o b k ∧ am_mul Q e o h k n ∧ am_mul Q e o K n J ∧
      rc_count Q e o J ∧ (¬ SameRow Q J o) ∧ IntrinsicSum Q J b v ∧ IntrinsicSum Q v e c ∧
      rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ am_mul Q e o d g F ∧
      (∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a c → CountDvd Q e o a g) ∧
      OPBatch Q e o g o J U ∧ rpow_at Q e o J k x ∧ rpow_at Q e o x k y ∧ Smaller Q e o U y ∧
      ∃ N W T L A E B, IntrinsicSum Q i e N ∧ IntrinsicSum Q N e W ∧ am_mul Q e o d W T ∧
        am_mul Q e o K h L ∧ am_mul Q e o T L A ∧ am_mul Q e o A L E ∧
        rpow_at Q e o d E B ∧ Smaller Q e o B J := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have nt := roc_live w hd three
  have hi := count_mul w (rc_succ ht four) hd eight
  have hj := count_mul w hi (count_mul w (count_mul w ht hd six) ht eighteen) scale
  have nj := aq_live w scale (aq_live w eight (roc_live w ht four) nd)
    (aq_live w eighteen (aq_live w six nt nd) nt)
  have hK := count_mul w hj hd double
  obtain ⟨h,he⟩ := plus H e
  have hh := rc_succ hH he
  obtain ⟨L,hL,kh⟩ := cd_mul w hK hh
  obtain ⟨N,nine⟩ := plus i e
  obtain ⟨W,ten⟩ := plus N e
  obtain ⟨T,hT,twenty⟩ := cd_mul w hd (rc_succ (rc_succ hi nine) ten)
  obtain ⟨A,hA,tl⟩ := cd_mul w hT hL
  obtain ⟨E,hE,al⟩ := cd_mul w hA hL
  obtain ⟨B,_,de,_⟩ := rpow_total w (cd_axis w hd) hE
  have hB := op_period_power_count w hd de
  obtain ⟨r,br⟩ := plus b B
  obtain ⟨k,re⟩ := plus r e
  have hr := count_add w hb hB br
  have hk := rc_succ hr re
  have nk := roc_live w hr re
  have rk : Smaller Q e o r k := ⟨e,one,am_one_live w,re⟩
  have bk := op_limit_strict w hb hk ⟨B,hB,br⟩ rk
  have Bk := op_limit_strict w hB hk ⟨b,hb,an_swap w br⟩ rk
  obtain ⟨n,hn,hk'⟩ := cd_mul w hh hk
  obtain ⟨J,hJ,kn⟩ := cd_mul w hK hn
  have lk := am_compose w kh hk' kn
  have nJ := aq_live w lk (aq_live w kh (aq_live w double nj nd) (roc_live w hH he)) nk
  have kj := divisor_within w hk nJ ⟨L,hL,aq_comm w lk (cd_axis w hk)⟩
  have bj := (op_bound w hJ hb).resolve_left fun jb => read_no_back w bk (within_trans w kj jb)
  have BJ := (op_bound w hJ hB).resolve_left fun jB => read_no_back w Bk (within_trans w kj jB)
  obtain ⟨v,jb⟩ := plus J b
  obtain ⟨c,ve⟩ := plus v e
  obtain ⟨g,F,U,x,y,hg,ng,dg,cover,batch,jx,xy,uy⟩ := op_space_width_cover w two three four
    eight nine ten twenty tl al de BJ hk lk hJ nJ hb jb ve bj
  exact ⟨h,k,n,J,v,c,g,F,U,x,y,he,hk,nk,bk,hk',kn,hJ,nJ,jb,ve,hg,ng,dg,cover,batch,jx,xy,uy,
    N,W,T,L,A,E,B,nine,ten,twenty,kh,tl,al,de,BJ⟩

#print axioms op_space_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
