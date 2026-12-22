import OPCleanFan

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

/-- Use the enlarged block to absorb the square-divisor
    exclusions. Every retained cofactor has its prescribed
    number of witnesses on the original scan. -/
theorem op_clean_block {F H J T G I N Y R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i u j)
    (double : am_mul Q e o j d J) (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (fj : am_mul Q e o l J R)
    (cover : ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → Within Q e o c R → CountDvd Q e o c F)
    (jm : am_mul Q e o J H m)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hH : rc_count Q e o H) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ht : rc_count Q e o T) (tg : am_mul Q e o H T G) (nG : ¬ SameRow Q G o)
    (mi : am_mul Q e o m T I)
    (hn : rc_count Q e o N) (ny : am_mul Q e o N T Y) (nn : IntrinsicSum Q N N H) :
    ∃ r z, am_mul Q e o F I r ∧
      rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ B L h k u v, rc_count Q e o B → Within Q e o z B →
      am_mul Q e o T B L → am_mul Q e o G B h →
      am_mul Q e o J h k → am_mul Q e o F k u → am_mul Q e o r u v →
      Within Q e o u v →
    ∃ a S P', OPResidueBand Q e o L a ∧ OPRowProduct Q e o S N P' ∧
      ∀ p, S p → OPManyBlock Q e o F k v m p a ∧
        ∃ q R y, OPResidueBand Q e o B q ∧ OPNestHit Q e o F k v p q ∧
          OPRowProduct Q e o R Y y ∧ (∀ p', R p' → OPNestHit Q e o F k v p' q) ∧
          OPClean Q e o q := by
  have jg := op_reassociate w jm tg mi
  have hG := count_mul w hH ht tg
  obtain ⟨r,z,fr,hz,nz,supply⟩ :=
    op_nest_supply w two three four six eighteen eight scale double jg hg ng dg hG nG
  refine ⟨r,z,fr,hz,nz,?_⟩
  intro B L h k u v hB low tb gb jh fk ru uv
  have hL := count_mul w ht hB tb
  have HL := op_reassociate w tg tb gb
  have ml := am_compose w jm HL jh
  obtain ⟨D',h',W,hD,nD,dbl,pow,choose⟩ := supply B h k u v hB low gb jh fk ru
  have hf := count_mul w (rc_succ (count_one w) two) hg dg
  have nf := aq_live w dg (roc_live w (count_one w) two) ng
  have df : CountDvd Q e o d F := ⟨g,hg,dg⟩
  obtain ⟨a,ha,nl⟩ := cd_mul w hn hL
  have yb := am_compose w ny tb nl
  have aa := ad_right w (an_group w) nn nl nl HL
  have nB : ¬ SameRow Q B o := by
    intro bo
    obtain ⟨c,hc,zc⟩ := low
    exact nz (ro_proper w (roc_nonnegative w hz) (roc_nonnegative w hc)
      ((ag_rows w am_refl am_refl bo).mp zc)).1
  have bh := divisor_within w hB (aq_live w gb nG nB) ⟨G,hG,aq_comm w gb (cd_axis w hB)⟩
  have hk := divisor_within w (count_mul w hG hB gb) (aq_live w jh nJ (aq_live w gb nG nB))
    ⟨J,hJ,aq_comm w jh (cd_axis w (count_mul w hG hB gb))⟩
  refine op_clean_fan (T := OPManyBlock Q e o F k v m) w two hf nf df fk uv
    (az_rotate w three two four) hJ nJ fj cover jh (within_trans w bh hk)
    hn hL (count_mul w hn ht ny) hB ha hD nD nl yb aa dbl pow ?_ ?_
  · rintro p a a' ⟨hp,vp,y,z,i,hy,yz,ma,band,hit⟩ eq
    exact ⟨hp,vp,y,z,i,hy,yz,am_move w ma am_refl eq am_refl,band,hit⟩
  intro E hE nE ew
  obtain ⟨p,q,_,hit,_,hp,pd,bq,_,miss⟩ := choose E hE nE ew
  obtain ⟨_,vp,i,x,c,N,band,fi,xx,ce,pq⟩ := hit
  obtain ⟨a,y,z,ba,hy,yz,ma,yi,iz⟩ := op_many_label w hm nm hL ml band
  exact ⟨p,a,q,⟨hp,vp,y,z,i,hy,yz,ma,band,band.1,yi,iz,x,c,N,fi,xx,ce,⟨q,bq.1,pq⟩⟩,
    ⟨hp,vp,i,x,c,N,band,fi,xx,ce,pq⟩,hp,pd,ba,bq,miss⟩

#print axioms op_clean_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
