import OPChorusBlock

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

variable {F U V L : X}

/-- A stride mark has the same input at index ga in the full
    even scan. Its square detects the cofactor at every shift
    below that mark, with the same lock for all such tests. -/
theorem op_chorus_joint_mark (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F) (fk : am_mul Q e o F k u)
    (uv : Within Q e o u v) (dg : am_mul Q e o d g F) (gk : am_mul Q e o g k j)
    (hg : rc_count Q e o g) (hk : rc_count Q e o k) (hz : rc_count Q e o z)
    (lock : ∀ p h, CountPrime Q e o p → CountDvd Q e o p U → am_mul Q e o p p h →
      CongruentCount Q e o h z p)
    (base : OPBatch Q e o d o j U) (zd : IntrinsicSum Q z d l) (unit : OPBatch Q e o l o j V)
    (lu : Within Q e o L u) (band : OPResidueBand Q e o L q) (hit : OPNestHit Q e o F k v p q) :
    CountPrime Q e o p ∧ Smaller Q e o L p ∧
    ∀ h, am_mul Q e o p p h → (CountDvd Q e o h V ↔ SameRow Q q e) ∧
      ∀ t s G W, rc_count Q e o t → Smaller Q e o t p → am_mul Q e o z t s →
        IntrinsicSum Q s d G → OPBatch Q e o G o j W → (CountDvd Q e o h W ↔ SameRow Q t q) := by
  obtain ⟨hp,vp,a,x,b,n,ba,fa,xx,be,pq⟩ := hit
  obtain ⟨r,hr,qr⟩ := band.2.2
  have hL := count_add w band.1 hr qr
  have up := op_limit_strict w (count_mul w hf hk fk) hp.1 uv vp
  refine ⟨hp,op_limit_strict w hL hp.1 lu up,?_⟩
  intro h square
  have ng : ¬ SameRow Q g o := by
    intro go
    have uo := (am_zero w fk).mpr (.inl ((am_zero w dg).mpr (.inr go)))
    obtain ⟨s,hs,qs⟩ := within_trans w band.2.2 lu
    exact band.2.1 (ro_proper w (roc_nonnegative w band.1) (roc_nonnegative w hs)
      ((ag_rows w am_refl am_refl uo).mp qs)).1
  obtain ⟨i,hi,ga⟩ := cd_mul w hg ba.1
  have bi : OPResidueBand Q e o j i :=
    ⟨hi,aq_live w ga ng ba.2.1,op_within_mul w hg ba.2.2 ga gk⟩
  have dj := op_reassociate w dg gk fk
  have di := op_reassociate w dg ga fa
  have nu := op_batch_include w (rc_succ (count_one w) two) (rc_null am_refl) base bi di
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1 xx be
  have key := lock p h hp (cd_trans w ⟨q,band.1,pq⟩ nu) square
  obtain ⟨_,_,qp,first,_,_⟩ := op_lift_batch_read w two dj base hz zd unit hp up square key
    bi di xx be band.1 pq
  refine ⟨first,?_⟩
  intro t s G W ht tp zt sd scan
  exact (op_lift_batch_step w two dj hp up square bi di xx be band.1 pq hz key ht zt sd scan).2.trans
    ⟨residue_small_eq w hp.1 ht band.1 tp qp,residue_of_row w hp.1 hp.2.1 ht⟩

#print axioms op_chorus_joint_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
