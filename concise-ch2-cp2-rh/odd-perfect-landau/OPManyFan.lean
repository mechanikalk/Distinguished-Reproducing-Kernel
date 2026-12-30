import OPManyBlock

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

/-- Keep H marks with equal cofactor after dropping blocks
    which contain fewer than H distinct large marks. -/
theorem op_many_fan {F H J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i u j)
    (double : am_mul Q e o j d J) (jm : am_mul Q e o J H m)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ r z, am_mul Q e o F m r ∧
      rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ L h k u v, rc_count Q e o L → Within Q e o z L → am_mul Q e o H L h →
      am_mul Q e o J h k → am_mul Q e o F k u → am_mul Q e o r u v →
    ∃ q S P', OPResidueBand Q e o L q ∧ OPRowProduct Q e o S H P' ∧
      ∀ p, S p → (CountPrime Q e o p ∧ Smaller Q e o v p ∧
        ∃ a x b n, OPResidueBand Q e o k a ∧ am_mul Q e o F a x ∧
          am_mul Q e o x x b ∧ IntrinsicSum Q b e n ∧ am_mul Q e o p q n) ∧
        ∃ a R y, OPResidueBand Q e o L a ∧ OPManyBlock Q e o F k v m p a ∧
          OPRowProduct Q e o R H y ∧ ∀ p', R p' → OPManyBlock Q e o F k v m p' a := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have nt := roc_live w hd three
  have hs := count_mul w ht hd six
  have ns := aq_live w six nt nd
  have hi := count_mul w (rc_succ ht four) hd eight
  have nj := aq_live w scale (aq_live w eight (roc_live w ht four) nd) (aq_live w eighteen ns nt)
  have hj := count_mul w hi (count_mul w hs ht eighteen) scale
  have hf := count_mul w hd hg dg
  have hJ := count_mul w hj hd double
  have hm := count_mul w hJ hH jm
  obtain ⟨r,hr,fr⟩ := cd_mul w hf hm
  have nm := aq_live w jm (aq_live w double nj nd) nH
  have nr := aq_live w fr (aq_live w dg nd ng) nm
  have dr := cd_trans w (show CountDvd Q e o d F from ⟨g,hg,dg⟩) ⟨m,hm,fr⟩
  obtain ⟨z,hz,nz,supply⟩ := op_many_supply w two three four six eighteen eight scale hg ng dg hr nr dr
  refine ⟨r,z,fr,hz,nz,?_⟩
  intro L h k u v hL low HL jh fk ru
  have hh := count_mul w hH hL HL
  have hk := count_mul w hJ hh jh
  obtain ⟨h',hh',dh⟩ := cd_mul w hd hh
  have jh' := op_reassociate w double dh jh
  have hv := count_mul w hr (count_mul w hf hk fk) ru
  have mL := am_compose w jm HL jh
  have rL := am_compose w fr mL fk
  have nL : ¬ SameRow Q L o := by
    intro Lo
    obtain ⟨i,hi,zi⟩ := low
    exact nz (ro_proper w (roc_nonnegative w hz) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl Lo).mp zi)).1
  have nk := aq_live w mL nm nL
  have nv := aq_live w ru nr (aq_live w fk (aq_live w dg nd ng) nk)
  have zk := within_trans w low (divisor_within w hL nk ⟨m,hm,aq_comm w mL (cd_axis w hL)⟩)
  obtain ⟨D',hD,vv⟩ := cd_mul w hv hv
  obtain ⟨W,_,pow,_⟩ := rpow_total w (cd_axis w hD) hh'
  refine op_crowd_fan (A := OPManyBlock Q e o F k v m)
    (T := fun p q => CountPrime Q e o p ∧ Smaller Q e o v p ∧
        ∃ a x b n, OPResidueBand Q e o k a ∧ am_mul Q e o F a x ∧
          am_mul Q e o x x b ∧ IntrinsicSum Q b e n ∧ am_mul Q e o p q n) w hH hL hh hD (aq_live w vv nv nv) HL
        ((ri_double w two).mp dh) pow ?_ ?_ ?_
  · rintro p q q' ⟨hp,vp,a,x,b,n,band,fa,xx,be,pq⟩ eq
    exact ⟨hp,vp,a,x,b,n,band,fa,xx,be,am_move w pq am_refl eq am_refl⟩
  · rintro p a a' ⟨hp,vp,y,z,i,hy,yz,ma,band,hit⟩ eq
    exact ⟨hp,vp,y,z,i,hy,yz,am_move w ma am_refl eq am_refl,band,hit⟩
  intro E hE nE ew
  obtain ⟨a,x,b,n,p,q,band,fa,xx,be,hp,vp,pd,hq,pq,miss,y,rq,yx⟩ :=
    supply k h' k u v D' W E hk zk hh' jh' ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
      fk ru vv pow hE nE ew
  have hx := count_mul w hf band.1 fa
  have nq : ¬ SameRow Q q o := fun qo => roc_live w (count_mul w hx hx xx)
    be ((am_zero w pq).mpr (.inr qo))
  have qL := op_limit_cancel w hr nr hq hL rq rL (within_trans w yx (op_within_mul w hf band.2.2 fa fk))
  obtain ⟨l',y',z',bl,hy,yz,ml,ya,az⟩ := op_many_label w hm nm hL mL band
  exact ⟨p,q,l',⟨hp,vp,a,x,b,n,band,fa,xx,be,pq⟩,
    ⟨hp,vp,y',z',a,hy,yz,ml,band,band.1,ya,az,x,b,n,fa,xx,be,⟨q,hq,pq⟩⟩,hp,pd,⟨hq,nq,qL⟩,bl,miss⟩

#print axioms op_many_fan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
