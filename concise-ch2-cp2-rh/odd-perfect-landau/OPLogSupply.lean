import OPLogScan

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


/-- At this endpoint use the whole square in the factorial comparison.
    A fresh mark still avoids any deleted product of the allowed size. -/
theorem op_log_supply {F J L R U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t U)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i U j) (double : am_mul Q e o j d J)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (dr : CountDvd Q e o d R)
    (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o)
    (rl : am_mul Q e o R L u) (fk : am_mul Q e o F k u) (ru : am_mul Q e o R u v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (sq : am_mul Q e o n n b)
    (db : am_mul Q e o d b k) (side : OPLogSide Q e o d t l i F R n)
    (hh : rc_count Q e o h) (jh : am_mul Q e o J h k) :
    ∃ D' h' W, rc_count Q e o D' ∧ (¬ SameRow Q D' o) ∧ IntrinsicSum Q h h h' ∧
      rpow_at Q e o D' h' W ∧ ∀ E, rc_count Q e o E → (¬ SameRow Q E o) → Within Q e o E W →
      ∃ p q, OPNestHit Q e o F k v p q ∧ Within Q e o p D' ∧
        OPResidueBand Q e o L q ∧ ¬ CountDvd Q e o p E := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hf := count_mul w hd hg dg
  have hk := count_mul w hd (count_mul w hn hn sq) db
  have nk := aq_live w db nd (aq_live w sq nn nn)
  have hv := count_mul w hR (count_mul w hR hL rl) ru
  have nv := aq_live w ru nR (aq_live w rl nR nL)
  obtain ⟨G,m,a,r,Y,P',H,Z,hG,grid,rf,mi,la,dy,yt,gt,gh,an,zn⟩ := side
  obtain ⟨c,hc,dk⟩ := cd_mul w hd hk
  obtain ⟨B,fac⟩ := op_fact_exists w hc
  obtain ⟨x,_,lx⟩ := cd_mul w hl hk
  obtain ⟨h',hh',dh⟩ := cd_mul w hd hh
  obtain ⟨D',hD,vv⟩ := cd_mul w hv hv
  obtain ⟨W,_,pw,_⟩ := rpow_total w (cd_axis w hD) hh'
  have kk : Within Q e o k k := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have kx := divisor_within w hk (aq_live w lx (roc_live w ht four) nk)
    ⟨l,hl,aq_comm w lx (cd_axis w hk)⟩
  refine ⟨D',h',W,hD,aq_live w vv nv nv,(ri_double w two).mp dh,pw,?_⟩
  intro E hE nE ew
  have cover := op_many_cover w two three four six eighteen eight scale hG grid
    (count_mul w hR hf rf) (aq_live w rf nR (aq_live w dg nd ng)) mi la dy yt gt gh
    hn nn sq an zn db kk lx kx hk nk dk fac hh' (op_reassociate w double dh jh)
    kk (am_compose w rf fk ru) vv pw hE ew
  obtain ⟨a',x',b',N,p,q,band,fa,xx,be,hp,vp,pd,hq,pq,miss,y,rq,yx⟩ :=
    op_many_fresh w two three hg ng dg hR nR dr hk dk fac fk ru vv hE nE cover
  have hx := count_mul w hf band.1 fa
  have nq : ¬ SameRow Q q o := fun qo => roc_live w (count_mul w hx hx xx) be
    ((am_zero w pq).mpr (.inr qo))
  have qL := op_limit_cancel w hR nR hq hL rq rl
    (within_trans w yx (op_within_mul w hf band.2.2 fa fk))
  exact ⟨p,q,⟨hp,vp,a',x',b',N,band,fa,xx,be,pq⟩,pd,⟨hq,nq,qL⟩,miss⟩

#print axioms op_log_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
