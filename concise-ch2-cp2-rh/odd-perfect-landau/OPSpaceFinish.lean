import OPSpaceAt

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

/-- Keep both readings of a selected mark. Its own input lies
    in the common interval, and its cofactor recurs across the scan. -/
theorem op_space_finish {B F H K U W Y Z L : X} {S : X → Prop} (w : rw_marked Q e o f M D P)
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
    (all : ∀ p, S p → OPManyBlock Q e o F k v m p l ∧
      ∃ q T r, OPResidueBand Q e o L q ∧ OPNestHit Q e o F k v p q ∧
        OPRowProduct Q e o T n r ∧ ∀ p', T p' → OPNestHit Q e o F k v p' q) :
    ∃ A C R V, rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ OPRowProduct Q e o R H V ∧
      (∀ p, R p → ∃ q, OPNestEcho Q e o d b H p q ∧ OPSpaceAt Q e o d b A C p q) ∧
      (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
      ∀ j, Smaller Q e o j H → OPNestAvoid Q e o d b R j := by
  have nn := aq_live w hn (roc_live w hH he) nk
  have Hn := within_trans w ⟨e,count_one w,he⟩ (divisor_within w (rc_succ hH he) nn ⟨K,hk,hn⟩)
  obtain ⟨p,sp⟩ := op_crowd_row prod nn
  obtain ⟨_,_,y,z,_,hy,ym,ml,_⟩ := (all p sp).1
  obtain ⟨A,hA,fy⟩ := cd_mul w hf hy
  obtain ⟨C,_,fz⟩ := cd_mul w hf (count_add w hy hm ym)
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
  refine ⟨A,C,R,V,hA,ag_distrib w ym fy fm fz,rows,?_,apart,
    (op_nest_sharp w two rows pick).mpr (.inr apart)⟩
  intro r rr
  obtain ⟨block,q,T,j,bq,hit,rest,each⟩ := all r (sub r rr)
  obtain ⟨T',j',rows',sub'⟩ := op_crowd_trim w hH rest Hn
  exact ⟨q,⟨op_space_far w hb hf df fk uv bb be le bq.1 hit,T',j',rows',
    fun s ts => op_space_far w hb hf df fk uv bb be le bq.1 (each s (sub' s ts))⟩,
    op_space_interval w two hf nf df fk uv hb bb be le bq.1 hit block ym ml fy fz⟩

#print axioms op_space_finish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
