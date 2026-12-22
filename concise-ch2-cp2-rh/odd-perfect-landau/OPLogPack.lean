import OPLogBlock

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


/-- A short interval of first marks and a full set of T marks for
    each cofactor. All witnesses lie under the same power bound. -/
def OPLogFamily (Q : X → X → Prop) (e o d b H W T R Z : X) : Prop :=
  ∃ A B S V, rc_count Q e o A ∧ IntrinsicSum Q A W B ∧ OPRowProduct Q e o S H V ∧
    (∀ p, S p → ∃ q, OPClean Q e o q ∧ OPLogMark Q e o d b R Z A B p q ∧
      ∃ U y, OPRowProduct Q e o U T y ∧ ∀ r, U r → OPLogMark Q e o d b R Z o Z r q) ∧
    ∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
      (¬ SameRow Q p r) → CountCoprime Q e o q i

/-- Choose the coprime subfamily while retaining the actual inputs
    of all repeated marks on the bounded scan. -/
theorem op_log_pack {B F H K U W Y Z L T G I R P' : X} {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g) (dg : am_mul Q e o d g F)
    (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F)
    (fm : am_mul Q e o F m W) (batch : OPBatch Q e o g o m U)
    (hm : rc_count Q e o m) (hH : rc_count Q e o H)
    (hk : rc_count Q e o K) (nk : ¬ SameRow Q K o)
    (he : IntrinsicSum Q H e h) (hn : am_mul Q e o h K n)
    (pw : rpow_at Q e o m K Y) (wy : rpow_at Q e o Y K P')
    (uy : Smaller Q e o U P') (hb : rc_count Q e o b) (bb : am_mul Q e o b b a)
    (be : IntrinsicSum Q a e B) (le : Within Q e o B v) (prod : OPRowProduct Q e o S n c)
    (hR : rc_count Q e o R) (ru : am_mul Q e o R u v) (ud : Within Q e o u Z)
    (hT : rc_count Q e o T) (nT : ¬ SameRow Q T o) (nt : am_mul Q e o n T G)
    (bl : OPResidueBand Q e o I l) (mk : am_mul Q e o m I k)
    (all : ∀ p, S p → OPManyBlock Q e o F k v m p l ∧
      ∃ q S' r, OPResidueBand Q e o L q ∧ OPNestHit Q e o F k v p q ∧
        OPRowProduct Q e o S' G r ∧ (∀ p', S' p' → OPNestHit Q e o F k v p' q) ∧
        OPClean Q e o q) :
    OPLogFamily Q e o d b H W T R Z := by
  have nn := aq_live w hn (roc_live w hH he) nk
  have tg := divisor_within w hT (aq_live w nt nn nT)
    ⟨n,count_mul w (rc_succ hH he) hk hn,aq_comm w nt (cd_axis w hT)⟩
  obtain ⟨p,sp⟩ := op_crowd_row prod nn
  obtain ⟨_,_,y,z,_,hy,ym,ml,_⟩ := (all p sp).1
  obtain ⟨A,hA,fy⟩ := cd_mul w hf hy
  obtain ⟨C,_,fz⟩ := cd_mul w hf (count_add w hy hm ym)
  have cu := op_within_mul w hf (op_within_mul w hm bl.2.2 ml mk) fz fk
  have read : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPNestHit Q e o F k v p q := by
    intro r sr
    obtain ⟨q,_,_,bq,hit,_⟩ := (all r sr).2
    exact ⟨q,op_space_far w hb hf df fk uv bb be le bq.1 hit,hit⟩
  obtain ⟨S',V,rows,sub,apart⟩ := op_space_choose w two hg dg hf nf df fk uv cover ym ml
    batch hm hH hk nk he hn pw wy uy prod (fun r sr => (all r sr).1) read
  refine ⟨A,C,S',V,hA,ag_distrib w ym fy fm fz,rows,?_,apart⟩
  intro r rr
  obtain ⟨block,q,E,i,bq,hit,rest,each,clean⟩ := all r (sub r rr)
  obtain ⟨E',i',rows',sub'⟩ := op_crowd_trim w hT rest tg
  have loc := op_space_interval w two hf nf df fk uv hb bb be le bq.1 hit block ym ml fy fz
  exact ⟨q,clean,op_log_mark w hb hR ru ud cu hit.1 hit.2.1 bq.1 clean loc,E',i',rows',
    fun t et => op_log_copy w hb hR ru ud hf df fk uv bb be le bq.1 clean (each t (sub' t et))⟩

#print axioms OPLogFamily
#print axioms op_log_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
