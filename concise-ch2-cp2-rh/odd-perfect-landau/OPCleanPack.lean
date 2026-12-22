import OPCleanBlock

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

/-- Keep the absence of every prime square as the marks
    are restricted to one short interval. The T witnesses
    retain exactly the same cofactor on the original scan. -/
theorem op_clean_pack {B F H K U W Y Z L T G I : X} {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g) (dg : am_mul Q e o d g F)
    (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F)
    (fm : am_mul Q e o F m W)
    (batch : OPBatch Q e o g o m U)
    (hm : rc_count Q e o m) (hH : rc_count Q e o H)
    (hk : rc_count Q e o K) (nk : ¬ SameRow Q K o)
    (he : IntrinsicSum Q H e h) (hn : am_mul Q e o h K n)
    (pw : rpow_at Q e o m K Y) (wy : rpow_at Q e o Y K Z)
    (uy : Smaller Q e o U Z) (hb : rc_count Q e o b) (bb : am_mul Q e o b b a)
    (be : IntrinsicSum Q a e B) (le : Within Q e o B v) (prod : OPRowProduct Q e o S n c)
    (hk' : rc_count Q e o k) (hT : rc_count Q e o T) (nT : ¬ SameRow Q T o)
    (nt : am_mul Q e o n T G) (lu : Within Q e o L u)
    (bl : OPResidueBand Q e o I l) (mk : am_mul Q e o m I k)
    (all : ∀ p, S p → OPManyBlock Q e o F k v m p l ∧
      ∃ q S' r, OPResidueBand Q e o L q ∧ OPNestHit Q e o F k v p q ∧
        OPRowProduct Q e o S' G r ∧ (∀ p', S' p' → OPNestHit Q e o F k v p' q) ∧
        OPClean Q e o q) :
    ∃ j U z l' V, rc_count Q e o j ∧ am_mul Q e o d j u ∧ OPBatch Q e o d o j U ∧
      rc_count Q e o z ∧ (∀ p a, CountPrime Q e o p → CountDvd Q e o p U →
        am_mul Q e o p p a → CongruentCount Q e o a z p) ∧
      IntrinsicSum Q z d l' ∧ OPBatch Q e o l' o j V ∧
    ∃ A C R P', rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ Within Q e o C u ∧
      OPRowProduct Q e o R H P' ∧
      (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
        OPClean Q e o q ∧ ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c) ∧
      (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
      ∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b R i := by
  have nn := aq_live w hn (roc_live w hH he) nk
  have hn' := count_mul w (rc_succ hH he) hk hn
  have tg := divisor_within w hT (aq_live w nt nn nT) ⟨n,hn',aq_comm w nt (cd_axis w hT)⟩
  obtain ⟨j,hj,gk⟩ := cd_mul w hg hk'
  have dj := op_reassociate w dg gk fk
  obtain ⟨D',s,l',V',base,hs,lock,sd,unit⟩ := op_lift_batch_exists w two hj
  obtain ⟨p,sp⟩ := op_crowd_row prod nn
  obtain ⟨_,_,y,z,_,hy,ym,ml,_⟩ := (all p sp).1
  obtain ⟨A,hA,fy⟩ := cd_mul w hf hy
  obtain ⟨C,_,fz⟩ := cd_mul w hf (count_add w hy hm ym)
  have cu := op_within_mul w hf (op_within_mul w hm bl.2.2 ml mk) fz fk
  have read : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPNestHit Q e o F k v p q := by
    intro r sr
    obtain ⟨q,_,_,bq,hit,_⟩ := (all r sr).2
    exact ⟨q,op_space_far w hb hf df fk uv bb be le bq.1 hit,hit⟩
  obtain ⟨R,V,rows,sub,apart⟩ := op_space_choose w two hg dg hf nf df fk uv cover ym ml
    batch hm hH hk nk he hn pw wy uy prod (fun r sr => (all r sr).1) read
  have pick : ∀ p, R p → ∃ q, OPNestRead Q e o d b p q := by
    intro r rr
    obtain ⟨q,rq,_⟩ := read r (sub r rr)
    exact ⟨q,rq⟩
  refine ⟨j,D',s,l',V',hj,dj,base,hs,lock,sd,unit,A,C,R,V,hA,ag_distrib w ym fy fm fz,cu,
    rows,?_,apart,(op_nest_sharp w two rows pick).mpr (.inr apart)⟩
  intro r rr
  obtain ⟨block,q,D'',i,bq,hit,rest,each,clean⟩ := all r (sub r rr)
  obtain ⟨E',i',rows',sub'⟩ := op_crowd_trim w hT rest tg
  have each' := fun t et => each t (sub' t et)
  obtain ⟨Y',joint⟩ := op_chorus_joint w two hf fk uv dg gk hg hk' hs lock base sd unit lu bq hit
    rows' nT each'
  refine ⟨q,?_,clean,?_⟩
  · refine ⟨op_space_far w hb hf df fk uv bb be le bq.1 hit,hit.2.1,
    op_space_interval w two hf nf df fk uv hb bb be le bq.1 hit block ym ml fy fz,bq,
    E',i',Y',rows',?_,joint⟩
    exact fun t et =>
      ⟨op_space_far w hb hf df fk uv bb be le bq.1 (each' t et),(each' t et).2.1⟩
  intro c pc cq
  refine (op_bound w pc.1 hm).resolve_left ?_
  intro cm
  obtain ⟨hr,_,a,x,b,n,ba,fa,xx,be,pq⟩ := hit
  have cx := cd_trans w (cover c pc.1 pc.2.1 cm) ⟨a,ba.1,fa⟩
  have cn := cd_trans w cq ⟨r,hr.1,aq_comm w pq (cd_axis w bq.1)⟩
  exact pc.2.2.1 (op_near_unit w (count_mul w hf ba.1 fa) xx be pc.1 cx cn)

#print axioms op_clean_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
