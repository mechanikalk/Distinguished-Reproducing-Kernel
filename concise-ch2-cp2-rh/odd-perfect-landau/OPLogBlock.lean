import OPLogSupply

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


/-- Recover a block count by cancelling its positive stride. -/
theorem op_log_blocks {f' : X} (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nf : ¬ SameRow Q f' o) (fm : am_mul Q e o f' m r)
    (ri : am_mul Q e o r i u) (fk : am_mul Q e o f' k u) : am_mul Q e o m i k := by
  obtain ⟨a,mi,_⟩ := am_total w (cd_axis w hm) i
  exact am_move w mi am_refl am_refl ((am_cancel w nf (op_reassociate w fm mi ri) fk).mpr am_refl)

/-- Attach the original block and cofactor labels to the marks
    supplied at the specified square. The two label counts differ. -/
theorem op_log_block {F J L R U V T N I G : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t U)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i U j) (double : am_mul Q e o j d J)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (fj : am_mul Q e o l J V)
    (cover : ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → Within Q e o c V → CountDvd Q e o c F)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (dr : CountDvd Q e o d R)
    (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o)
    (rl : am_mul Q e o R L u) (fk : am_mul Q e o F k u) (ru : am_mul Q e o R u v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (sq : am_mul Q e o n n b)
    (db : am_mul Q e o d b k) (side : OPLogSide Q e o d t l i F R n)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hT : rc_count Q e o T) (nT : ¬ SameRow Q T o)
    (hy : rc_count Q e o y) (yy : IntrinsicSum Q y y N) (jn : am_mul Q e o J N m)
    (tl : am_mul Q e o T L I) (mk : am_mul Q e o m I k) (yt : am_mul Q e o y T G) :
    ∃ a S P', OPResidueBand Q e o I a ∧ OPRowProduct Q e o S y P' ∧
      ∀ p, S p → OPManyBlock Q e o F k v m p a ∧
        ∃ q S' z, OPResidueBand Q e o L q ∧ OPNestHit Q e o F k v p q ∧
          OPRowProduct Q e o S' G z ∧ (∀ r, S' r → OPNestHit Q e o F k v r q) ∧
          OPClean Q e o q := by
  have hI := count_mul w hT hL tl
  obtain ⟨h,hh,ni⟩ := cd_mul w (count_add w hy hy yy) hI
  have jh := op_reassociate w jn ni mk
  obtain ⟨D',h',W,hD,nD,dbl,pow,choose⟩ := op_log_supply w two three four six eighteen
    eight scale double hg ng dg hR nR dr hL nL rl fk ru hn nn sq db side hh jh
  have hf := count_mul w (rc_succ (count_one w) two) hg dg
  have nf := aq_live w dg (roc_live w (count_one w) two) ng
  have df : CountDvd Q e o d F := ⟨g,hg,dg⟩
  have uv := divisor_within w (count_mul w hR hL rl) (aq_live w ru nR (aq_live w rl nR nL))
    ⟨R,hR,aq_comm w ru (cd_axis w (count_mul w hR hL rl))⟩
  obtain ⟨a,ha,yi⟩ := cd_mul w hy hI
  have gl := am_compose w yt tl yi
  have aa := ad_right w (an_group w) yy yi yi ni
  have li := divisor_within w hL (aq_live w tl nT nL) ⟨T,hT,aq_comm w tl (cd_axis w hL)⟩
  have ik := divisor_within w hI (aq_live w mk nm (aq_live w tl nT nL))
    ⟨m,hm,aq_comm w mk (cd_axis w hI)⟩
  refine op_clean_fan (T := OPManyBlock Q e o F k v m) w two hf nf df fk uv
    (az_rotate w three two four) hJ nJ fj cover jh (within_trans w li ik)
    hy hI (count_mul w hy hT yt) hL ha hD nD yi gl aa dbl pow ?_ ?_
  · rintro p a a' ⟨hp,vp,x,z,i,hx,xz,ma,band,hit⟩ eq
    exact ⟨hp,vp,x,z,i,hx,xz,am_move w ma am_refl eq am_refl,band,hit⟩
  intro E hE nE ew
  obtain ⟨p,q,hit,pd,bq,miss⟩ := choose E hE nE ew
  obtain ⟨hp,vp,i,x,c,N',band,fi,xx,ce,pq⟩ := hit
  obtain ⟨a,y,z,ba,hy,yz,ma,yi,iz⟩ := op_many_label w hm nm hI mk band
  exact ⟨p,a,q,⟨hp,vp,y,z,i,hy,yz,ma,band,band.1,yi,iz,x,c,N',fi,xx,ce,⟨q,bq.1,pq⟩⟩,
    ⟨hp,vp,i,x,c,N',band,fi,xx,ce,pq⟩,hp,pd,ba,bq,miss⟩

#print axioms op_log_blocks
#print axioms op_log_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
