import OPSpaceLocal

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

/-- Select H distinct marks with pairwise coprime cofactors
    from a single block, before choosing any excluded rows. -/
theorem op_space_choose {F U H K W Y : X} {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g) (dg : am_mul Q e o d g F)
    (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F)
    (ym : IntrinsicSum Q y m z) (ml : am_mul Q e o m l z)
    (batch : OPBatch Q e o g o m U)
    (hm : rc_count Q e o m) (hH : rc_count Q e o H)
    (hk : rc_count Q e o K) (nk : ¬ SameRow Q K o)
    (he : IntrinsicSum Q H e h) (hn : am_mul Q e o h K n)
    (pw : rpow_at Q e o m K W) (wy : rpow_at Q e o W K Y)
    (uy : Smaller Q e o U Y) (prod : OPRowProduct Q e o S n a)
    (blocks : ∀ p, S p → OPManyBlock Q e o F k v m p l)
    (read : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPNestHit Q e o F k v p q) :
    ∃ R V, OPRowProduct Q e o R H V ∧ (∀ p, R p → S p) ∧
      ∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i := by
  obtain ⟨_,hu,nu⟩ := op_batch_live w hg (rc_null am_refl) batch
  obtain ⟨c,_,hc⟩ := cd_mul w hH hk
  have ck := ad_right w (an_group w) he hc am_one_left hn
  have nn : Within Q e o n n := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  let A := OPSpaceMeet Q e o d b
  have high : ∀ p c, S p → A p c → rc_count Q e o c ∧ Smaller Q e o m c := by
    intro p c sp pc
    obtain ⟨q,pq,hp⟩ := read p sp
    exact op_space_big w two hm hf cover pq hp pc
  have thin : ∀ p r s c d, S p → S r → S s → (¬ SameRow Q p r) →
      (¬ SameRow Q p s) → (¬ SameRow Q r s) → A p c → A r c → A s d →
      CountCoprime Q e o c d := by
    intro p r s c t sp sr ss pr ps rs pc rc st a ha ac at'
    obtain ⟨q,pq,hp⟩ := read p sp
    obtain ⟨i,ri,hr⟩ := read r sr
    obtain ⟨j,sj,hs⟩ := read s ss
    exact op_nest_thin w two hf nf df fk uv cover ym ml hp hr hs
      (blocks p sp) (blocks r sr) (blocks s ss) pq.2.1 ri.2.1 sj.2.1 pr ps rs ha
      (cd_trans w ac (op_space_read w two pc pq)) (cd_trans w ac (op_space_read w two rc ri))
      (cd_trans w at' (op_space_read w two st sj))
  have all : ∀ p r c, S p → S r → (¬ SameRow Q p r) → A p c → A r c → CountDvd Q e o c U := by
    intro p r c sp sr pr pc rc
    obtain ⟨q,pq,hp⟩ := read p sp
    obtain ⟨i,ri,hr⟩ := read r sr
    exact op_space_local w two hg dg hf nf df fk uv cover ym ml batch hp hr (blocks p sp)
      (blocks r sr) pq.2.1 ri.2.1 pr pc.1 (op_space_read w two pc pq) (op_space_read w two rc ri)
  have test : ∀ p q, S p → S q → (¬ SameRow Q p q) →
      (∃ c, A p c ∧ A q c) ∨ ¬ ∃ c, A p c ∧ A q c := by
    intro p r sp sr _
    obtain ⟨_,pq,_⟩ := read p sp
    obtain ⟨_,ri,_⟩ := read r sr
    exact op_space_test w two pq ri
  obtain ⟨R,V,rows,sub,apart⟩ :=
    op_space_pick w hm hk nk pw hH prod hc ck nn wy hu nu uy high thin all test
  refine ⟨R,V,rows,sub,?_⟩
  intro p r q i rp rr pq ri pr a ha aq ai
  exact (hs_row_cases w a e).resolve_right fun ae =>
    apart p r a rp rr pr ⟨ha,ae,q,pq,aq⟩ ⟨ha,ae,i,ri,ai⟩

#print axioms op_space_choose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
