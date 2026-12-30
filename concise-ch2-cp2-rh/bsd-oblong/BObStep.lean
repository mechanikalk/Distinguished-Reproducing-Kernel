import BObHalf
import BObTwo

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A pair of divisor weights recovers the linear weight at d
    with error at most twice the same fixed factor c. -/
theorem bob_step (w : rw_marked Q e o f M D P) {M' R T : X}
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s) (st : IntrinsicSum Q s e t)
    (rs' : am_mul Q e o r s N) (st' : am_mul Q e o s t M')
    (rr : am_mul Q e o r r R) (tt : am_mul Q e o t t T)
    (Nt : am_mul Q e o N t c) (hg : rc_count Q e o g)
    (price : IntrinsicSum Q c c g ∨ (SameRow Q g o ∧ IntrinsicSum Q e e r))
    (hn : rc_count Q e o n) (nN : IntrinsicSum Q n e N)
    (hm : rc_count Q e o m) (mM : IntrinsicSum Q m e M')
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hi : rc_count Q e o i) (di : IntrinsicSum Q d i r) (ij : IntrinsicSum Q i e j)
    (one : BKAt Q e o (BLongAfter Q e o r) n d x)
    (next : BKAt Q e o (BLongAfter Q e o s) m d y)
    (Tx : am_mul Q e o T x a) (cj : am_mul Q e o c j b)
    (Ry : am_mul Q e o R y v) (ab : IntrinsicSum Q a b u) :
    BCnGap Q e o u v g := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hj := rc_succ hi ij
  have hs := rc_succ hr rs
  have ht := rc_succ hs st
  have hN := count_mul w hr hs rs'
  have hc := count_mul w hN ht Nt
  have hT := count_mul w ht ht tt
  have hR := count_mul w hr hr rr
  obtain ⟨k,jk⟩ := plus j e
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨q,hq,pd⟩ := cd_mul w (rc_succ (count_one w) two) hd
  have double := ad_right w grp two am_one_left am_one_left pd
  obtain ⟨a',ha',ij'⟩ := cd_mul w hi hj
  obtain ⟨b',hb',jk'⟩ := cd_mul w hj (rc_succ hj jk)
  obtain ⟨X',hX,Na⟩ := cd_mul w hN ha'
  obtain ⟨Y',hY,Mb⟩ := cd_mul w (count_mul w hs ht st') hb'
  obtain ⟨U',_,TX⟩ := cd_mul w hT hX
  obtain ⟨V',_,RY⟩ := cd_mul w hR hY
  obtain ⟨d',_,dd⟩ := cd_mul w hd hd
  obtain ⟨g',_,dg⟩ := cd_mul w hd hg
  obtain ⟨l,dx,_⟩ := am_total w (cd_axis w hd) x
  obtain ⟨l',dy,_⟩ := am_total w (cd_axis w hd) y
  obtain ⟨z,qx,_⟩ := am_total w (cd_axis w hq) x
  obtain ⟨z',qy,_⟩ := am_total w (cd_axis w hq) y
  obtain ⟨A',hA,Ad,XA,za⟩ := bob_weight_exact w hr rs rs' hn nN hd nd hi di ij one ij' Na dx
    (ad_right w grp double dx dx qx) dd
  obtain ⟨B',hB,Bd,YB,zb⟩ := bob_weight_exact w hs st st' hm mM hd nd hj (az_rotate w di ij rs)
    jk next jk' Mb dy (ad_right w grp double dy dy qy) dd
  obtain ⟨a₁,_,TA⟩ := cd_mul w hT hA
  obtain ⟨b₁,_,RB⟩ := cd_mul w hR hB
  have boxes : Box Q e o a₁ g' ∧ Box Q e o b₁ g' := by
    rcases price with cc|⟨go,two'⟩
    · exact bob_bound w hr rs st rs' rr tt Nt cc hd ⟨i,hi,di⟩ dd dg hA hB Ad Bd TA RB
    obtain ⟨dn,dm⟩ := bob_divides w two' rs st rs' st' hd nd ⟨i,hi,di⟩
    have zero := (am_zero w dg).mpr (.inr go)
    have a0 := (am_zero w TA).mpr (.inr (za dn))
    have b0 := (am_zero w RB).mpr (.inr (zb dm))
    have box := be_self w (count_mul w hd hg dg)
    exact ⟨bo_box w (am_trans zero (am_rev a0)) box,bo_box w (am_trans zero (am_rev b0)) box⟩
  have hb := count_mul w hc hj cj
  obtain ⟨u₁,_,db⟩ := cd_mul w hd hb
  obtain ⟨u₂,_,qb⟩ := cd_mul w hq hb
  have gain := bob_cancel w hr hd hi ij jk di rs st rs' st' rr tt ij' jk' Na Mb RY TX Nt
    cj db (ad_right w grp double db db qb)
  obtain ⟨j',qa,_⟩ := am_total w (cd_axis w hq) a
  obtain ⟨u',qu,_⟩ := am_total w (cd_axis w hq) u
  obtain ⟨v',qv,_⟩ := am_total w (cd_axis w hq) v
  have left := ag_distrib w XA TX TA (packet_commute w qx Tx qa)
  have right := ag_distrib w YB RY RB (packet_commute w qy Ry qv)
  obtain ⟨h',add⟩ := plus a₁ u₂
  have sum := az_rotate w left add (ag_distrib w ab qa qb qu)
  have hx := (bk_at_data w (blong_after w hr) hn).2.1 d x hd nd one
  have hy := (bk_at_data w (blong_after w hs) hm).2.1 d y hd nd next
  exact bob_half w hd nd hg dg two pd
    (whole_add w (whole_mul w (.inl hT) hx Tx) (.inl hb) ab)
    (whole_mul w (.inl hR) hy Ry) qu qv
    (defect_assoc w gain (an_swap w add) sum) right boxes.1 boxes.2

#print axioms bob_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
