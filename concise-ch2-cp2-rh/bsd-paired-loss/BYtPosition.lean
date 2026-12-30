import BYtCells
import BYtCollect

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
variable {F : X → X → Prop} {A B : X}

/-- The remainder is strictly below p. The spare unit pays for the
    successor in each copy of the doubled remainder. -/
theorem byt_position_bound (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e j) (four : IntrinsicSum Q j j d)
    (cell : BYtCell Q e o A B p F x y z v) :
    rc_count Q e o v ∧ ∃ b, am_mul Q e o d p b ∧ Within Q e o v b := by
  obtain ⟨a,n,k,ha,⟨b,hb,nb,ab⟩,_,aa,ne,kk⟩ := byt_area w hp cell
  have hk := rc_succ (count_add w ha ha aa) ne
  obtain ⟨c,hc,ce⟩ := (rc_cases hb).resolve_left nb
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨_,ae⟩ := plus a e
  obtain ⟨h,cb⟩ := plus c b
  obtain ⟨_,hh⟩ := plus h h
  have hj := rc_succ (count_one w) two
  obtain ⟨_,_,jp⟩ := cd_mul w hj hp.1
  obtain ⟨l,_,dp⟩ := cd_mul w (count_add w hj hj four) hp.1
  have pp := ad_right w grp two am_one_left am_one_left jp
  have kh := bp_grid w (defect_assoc w ae (an_swap w ce) ab) ab pp
    (bp_swap w aa ne ae) cb
  have gap := count_add w hc hb cb
  exact ⟨count_add w hk hk kk,l,dp,_,count_add w gap gap hh,
    bp_grid w kh kh (ad_right w grp four jp jp dp) kk hh⟩

/-- Comparing the remainders suffices even when the two grids use
    different representatives of the same prime. -/
theorem byt_position_same (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pq : SameRow Q p q)
    (first : BYtCell Q e o A B p F x y z u)
    (second : BYtCell Q e o A B q F x y z v) : SameRow Q u v := by
  obtain ⟨a,_,_,ha,ap,xa,aa,ie,kk⟩ := byt_area w hp first
  obtain ⟨b,_,_,hb,⟨g,hg,ng,bg⟩,⟨l,bl,m,c,d,hm,qm,hc,ml,qc⟩,bb,je,rr⟩ :=
    byt_area w (bpg_move w hp pq) second
  have xb : BVAt Q e o p x b :=
    ⟨l,bl,m,c,d,hm,fun pm => qm (cd_move w pm pq am_refl),hc,ml,
      am_move w qc (am_rev pq) am_refl am_refl⟩
  have ab := bv_unique w hp ha hb ap
    ⟨g,hg,ng,(ag_rows w am_refl am_refl (am_rev pq)).mp bg⟩ xa xb
  have grp := an_group w
  have ij := grp.single ((ag_rows w ab ab am_refl).mp aa) bb
  have kr := grp.single ((ag_rows w ij am_refl am_refl).mp ie) je
  exact grp.single ((ag_rows w kr kr am_refl).mp kk) rr

/-- The mark is read from both grid deletions at the same retained prime. -/
def BYtMark (Q : X → X → Prop) (e o A B r : X) (F : X → X → Prop) (x y z : X) :=
  BFsKeep Q o (BPgPrime Q e o r) (fun p v => BYtCell Q e o A B p F x y z v)

theorem byt_position (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r)
    (keep : ∀ p, BPgPrime Q e o r p → BPgPrime Q e o t p ∧ ∃ v, BYtCell Q e o A B p F x y z v)
    (two : IntrinsicSum Q e e j) (four : IntrinsicSum Q j j d) :
    BOData Q e o (BYtMark Q e o A B r F x y z) ∧
      BYtWeight Q e o t d (BYtMark Q e o A B r F x y z) := by
  have weight : BYtWeight Q e o t d (BYtMark Q e o A B r F x y z) := by
    rintro p v _ _ (⟨ok,hit⟩|⟨_,vo⟩)
    · obtain ⟨hv,cap⟩ := byt_position_bound w ok.1 two four hit
      exact ⟨hv,.inl ⟨(keep p ok).1,cap⟩⟩
    exact ⟨rc_null vo,.inr vo⟩
  have test := bpg_test w hr
  refine ⟨⟨?_,fun p v hp np hit => .inl (weight p v hp np hit).1,?_⟩,weight⟩
  · intro p hp np
    rcases test.1 p hp np with ok|miss
    · obtain ⟨v,hit⟩ := (keep p ok).2
      exact ⟨v,.inl ⟨ok,hit⟩⟩
    exact ⟨o,.inr ⟨miss,am_refl⟩⟩
  rintro p q u v hp np pq (⟨keep,hit⟩|⟨miss,uo⟩) (⟨yes,other⟩|⟨no,vo⟩)
  · exact byt_position_same w keep.1 pq hit other
  · exact (no ((test.2 p q hp np pq).mp keep)).elim
  · exact (miss ((test.2 p q hp np pq).mpr yes)).elim
  exact am_trans uo (am_rev vo)

#print axioms byt_position_bound
#print axioms byt_position_same
#print axioms BYtMark
#print axioms byt_position
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
