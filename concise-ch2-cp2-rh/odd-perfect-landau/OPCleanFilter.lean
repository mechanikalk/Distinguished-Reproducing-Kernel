import OPCleanTail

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


/-- The stride covers the initial prime rows. The tail estimate
    removes at most h of more than h+h marks. Every kept label
    still refers to its original cofactor and scan. -/
theorem op_clean_filter {F B J R : X} {S : X → Prop} {A : X → X → Prop}
    (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (four : IntrinsicSum Q d d l) (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (fj : am_mul Q e o l J R)
    (cover : ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → Within Q e o c R → CountDvd Q e o c F)
    (hh : rc_count Q e o h) (jh : am_mul Q e o J h k) (bk : Within Q e o B k)
    (hl : IntrinsicSum Q h h j) (prod : OPRowProduct Q e o S i z) (ji : Smaller Q e o j i)
    (all : ∀ p, S p → ∃ q, OPResidueBand Q e o B q ∧ OPNestHit Q e o F k v p q ∧ A p q) :
    ∃ T b y, OPRowProduct Q e o T b y ∧ Smaller Q e o h b ∧
      ∀ p, T p → ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ A p q ∧ OPClean Q e o q := by
  have hd := rc_succ (count_one w) two
  have ht := count_add w hd hd four
  have hR := count_mul w ht hJ fj
  have nR := aq_live w fj (aq_live w ((ri_double w two).mpr four)
    (roc_live w (count_one w) two) (roc_live w (count_one w) two)) nJ
  have hk := count_mul w hJ hh jh
  have cases : ∀ p, S p → OPCleanBad Q e o F k v R p ∨
      ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ A p q ∧ OPClean Q e o q := by
    intro p sp
    obtain ⟨q,⟨hq,nq,qb⟩,hit,old⟩ := all p sp
    rcases op_clean_decide w hq nq with ⟨c,s,pc,cc,sq⟩|clean
    · have sk := within_trans w (divisor_within w (count_mul w pc.1 pc.1 cc) nq sq) (within_trans w qb bk)
      refine .inl ⟨q,c,s,hq,hit,pc,(op_bound w pc.1 hR).resolve_left ?_,cc,sk,sq⟩
      intro cr
      obtain ⟨hp,_,a,x,b,n,ba,fa,xx,be,pq⟩ := hit
      have cx := cd_trans w (cover c pc.1 pc.2.1 cr) ⟨a,ba.1,fa⟩
      have cn := cd_trans w (cd_trans w ⟨c,pc.1,cc⟩ sq) ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
      exact pc.2.2.1 (op_near_unit w (count_mul w hf ba.1 fa) xx be pc.1 cx cn)
    exact .inr ⟨q,hq,hit,old,clean⟩
  obtain ⟨U,T,a,b,x,y,ab,first,rest,left,right⟩ := op_crowd_split w prod cases
  have ha := (op_row_counts w first).1
  obtain ⟨t,_,ra⟩ := cd_mul w hR ha
  obtain ⟨r,_,lk⟩ := cd_mul w ht hk
  have tr := op_clean_tail w two hf nf df fk uv four hk lk hR nR first ra (fun p sp => (left p sp).2)
  have ah := op_limit_cancel w hR nR ha hh ra (am_compose w fj jh lk) tr
  exact ⟨T,b,y,rest,(op_bound w (op_row_counts w rest).1 hh).resolve_left
    (fun bh => read_no_back w ji (op_limit_add w ah bh ab hl)),fun p sp => (right p sp).2⟩

#print axioms op_clean_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
