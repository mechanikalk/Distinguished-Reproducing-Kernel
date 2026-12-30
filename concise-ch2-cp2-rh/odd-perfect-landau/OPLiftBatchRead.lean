import OPLiftBatchStep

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

variable {F U V W : X}

/-- Read the first occurrence of the square from the two
    fixed products. At the unit step this tests the whole norm. -/
theorem op_lift_batch_read (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dk : am_mul Q e o d k u)
    (base : OPBatch Q e o d o k U) (hz : rc_count Q e o z) (zd : IntrinsicSum Q z d g)
    (unit : OPBatch Q e o g o k V)
    (hp : CountPrime Q e o p) (up : Smaller Q e o u p) (pp : am_mul Q e o p p h)
    (lock : CongruentCount Q e o h z p)
    (band : OPResidueBand Q e o k j) (dj : am_mul Q e o d j x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q n) :
    CountDvd Q e o p V ∧ (¬ CountDvd Q e o h U) ∧ Smaller Q e o q p ∧
    (CountDvd Q e o h V ↔ SameRow Q q e) ∧ (CountDvd Q e o h V ↔ CountPrime Q e o n) ∧
    ∀ t s F W i j' b, rc_count Q e o t → am_mul Q e o z t s → IntrinsicSum Q s d F →
      OPBatch Q e o F o k W → am_mul Q e o t U i → am_mul Q e o t V j' → IntrinsicSum Q U j' b →
      CountDvd Q e o p W ∧ (CountDvd Q e o h W ↔ CongruentCount Q e o h b i) ∧
      (CongruentCount Q e o h b i ↔ CongruentCount Q e o p t q) ∧
      (Smaller Q e o t p → (CongruentCount Q e o h b i ↔ SameRow Q t q)) := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have hx := count_mul w hd band.1 dj
  have nx := aq_live w dj nd band.2.1
  have xp := op_limit_strict w hx hp.1 (op_within_mul w hd band.2.2 dj dk) up
  obtain ⟨qx,_,_,test⟩ := op_large w hx nx xx ae hp xp hq pq
  have qp := op_limit_strict w hq hp.1 qx xp
  have once := op_batch_once w two hd nd (cd_self w hd) (rc_null am_refl)
    (cd_zero w hd am_refl) base dk ((an_group w).reversible.toProbeSum.zero (ra_origin w) u).1 hp up pp
  obtain ⟨r,hr,re⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ep : Smaller Q e o e p := ⟨r,hr,fun ro =>
    hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w re))),an_swap w re⟩
  obtain ⟨pv,hit⟩ := op_lift_batch_step w two dk hp up pp band dj xx ae hq pq hz lock
    one (am_one_right w (cd_axis w hz)) zd unit
  have first : CountDvd Q e o h V ↔ SameRow Q q e :=
    ⟨fun yes => am_rev (residue_small_eq w hp.1 one hq ep qp (hit.mp yes)),
      fun eq => hit.mpr (residue_symm (residue_of_row w hp.1 hp.2.1 hq eq))⟩
  refine ⟨pv,once,qp,first,first.trans test.symm,?_⟩
  intro t s F W i j' b ht zt sd prod tu tv uy
  obtain ⟨y,hy,py,_⟩ := op_lock_multiple w hp hz pp lock
  obtain ⟨pw,ret⟩ := op_lift_batch_step w two dk hp up pp band dj xx ae hq pq hz lock ht zt sd prod
  have line := op_lock_line_test w two hp.1 hp.2.1 pp hz ⟨y,hy,py⟩ ht zt zd sd base unit prod tu tv uy
  have exact' := line.symm.trans ret
  exact ⟨pw,line,exact',fun tp => exact'.trans
    ⟨residue_small_eq w hp.1 ht hq tp qp,residue_of_row w hp.1 hp.2.1 ht⟩⟩

#print axioms op_lift_batch_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
