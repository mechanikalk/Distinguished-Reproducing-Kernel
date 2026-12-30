import OPRoughScan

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


/-- Every positive multiple of the stride clears the first B
    divisors and exceeds its predecessor b. Apply this to the
    original input before any choice of an equivalent reading. -/
theorem op_rough_read {F B R Z : X} (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (be : IntrinsicSum Q b e B)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (cover : ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → Within Q e o c B → CountDvd Q e o c F)
    (hR : rc_count Q e o R) (ru : am_mul Q e o R u v)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v) (uz : Within Q e o u Z)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (clean : OPClean Q e o q)
    (hit : OPNestHit Q e o F k v p q) :
    OPLogMark Q e o d b R Z o Z p q ∧
    ∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y B → SameRow Q y e := by
  obtain ⟨hp,vp,a,x,c,n,band,fa,xx,ce,pq⟩ := hit
  have hx := count_mul w hF band.1 fa
  have nx := aq_live w fa nF band.2.1
  have xu := op_within_mul w hF band.2.2 fa fk
  have fx : CountDvd Q e o F x := ⟨a,band.1,fa⟩
  have hB := rc_succ hb be
  have Bx := cd_trans w (cover B hB (roc_live w hb be)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩) fx
  have bx := (op_bound w hx hb).resolve_left fun xb =>
    read_no_back w ⟨e,count_one w,am_one_live w,be⟩ (within_trans w (divisor_within w hB nx Bx) xb)
  have ox := op_limit_strict w (rc_null am_refl) hx
    ⟨b,hb,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩ bx
  have xp := op_limit_strict w hx hp.1 (within_trans w xu uv) vp
  obtain ⟨y,z,rx,yp,rq,zx,xz⟩ := op_log_read w hR ru uz hp vp hx nx xu xx ce hq pq
  obtain ⟨_,miss,_,test⟩ := op_large w hx nx xx ce hp xp hq pq
  refine ⟨⟨hp,hq,x,c,n,y,z,hx,bx,ox,xz,cd_trans w df fx,xp,xx,ce,pq,rx,yp,rq,zx,xz,
    (op_clean_norm w hp hq pq miss).mp clean,test⟩,?_⟩
  intro y hy yq yB
  have ny : ¬ SameRow Q y o := by
    obtain ⟨_,_,prod⟩ := yq
    exact fun yo => nq ((am_zero w prod).mpr (.inl yo))
  exact (op_column_omit w hx fx xx ce).1 y hy (cover y hy ny yB)
    (cd_trans w yq ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩)

/-- Select one squarefree cofactor and T marks with that cofactor.
    The stride excludes every nonunit through B as well as the
    fixed initial range used by the squarefree selection. -/
theorem op_rough_block {F J L R U V T B Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t U)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i U j) (double : am_mul Q e o j d J)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (fj : am_mul Q e o l J V)
    (cover : ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → Within Q e o c V → CountDvd Q e o c F)
    (hb : rc_count Q e o b) (be : IntrinsicSum Q b e B)
    (skipSmall : ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → Within Q e o c B → CountDvd Q e o c F)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (jm : am_mul Q e o J d m)
    (fm : am_mul Q e o F m h) (wt : am_mul Q e o h T R)
    (hT : rc_count Q e o T) (nT : ¬ SameRow Q T o) (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o)
    (rl : am_mul Q e o R L u) (fk : am_mul Q e o F k u) (uz : Within Q e o u Z)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (sq : am_mul Q e o n n a)
    (db : am_mul Q e o d a k) (side : OPLogSide Q e o d t l i F R n) :
    ∃ q S z, OPResidueBand Q e o L q ∧ OPClean Q e o q ∧
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y B → SameRow Q y e) ∧
      OPRowProduct Q e o S T z ∧ ∀ p, S p → OPLogMark Q e o d b R Z o Z p q := by
  have hd := rc_succ (count_one w) two
  have hF := count_mul w hd hg dg
  have nF := aq_live w dg (roc_live w (count_one w) two) ng
  have df : CountDvd Q e o d F := ⟨g,hg,dg⟩
  have hw := count_mul w hF hm fm
  have hR := count_mul w hw hT wt
  have nR := aq_live w wt (aq_live w fm nF nm) nT
  have dr := cd_trans w df (cd_trans w (show CountDvd Q e o F h from ⟨m,hm,fm⟩)
    (show CountDvd Q e o h R from ⟨T,hT,wt⟩))
  have hu := count_mul w hR hL rl
  obtain ⟨v,_,ru⟩ := cd_mul w hR hu
  have uv := divisor_within w hu (aq_live w ru nR (aq_live w rl nR nL))
    ⟨R,hR,aq_comm w ru (cd_axis w hu)⟩
  obtain ⟨I,_,tl⟩ := cd_mul w hT hL
  have mk := op_log_blocks w hm nF fm (op_reassociate w wt tl rl) fk
  obtain ⟨_,A,_,_,prod,all⟩ := op_log_block w two three four six eighteen eight scale double
    hJ nJ fj cover hg ng dg hR nR dr hL nL rl fk ru hn nn sq db side hm nm hT nT
    (count_one w) two jm tl mk am_one_left
  obtain ⟨p,ap⟩ := op_crowd_row prod (am_one_live w)
  obtain ⟨_,q,S,z,band,hit,rows,each,clean⟩ := all p ap
  have read := fun {p} (h : OPNestHit Q e o F k v p q) =>
    op_rough_read w hb be hF nF df skipSmall hR ru fk uv uz band.1 band.2.1 clean h
  exact ⟨q,S,z,band,clean,(read hit).2,rows,fun r sr => (read (each r sr)).1⟩

#print axioms op_rough_read
#print axioms op_rough_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
