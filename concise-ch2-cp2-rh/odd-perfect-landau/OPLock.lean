import OPQuadCube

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

/-- A prime missing a row still has its square coprime to
    the square of that row. -/
theorem op_lock_coprime (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m) (free : ¬ CountDvd Q e o p m)
    (pp : am_mul Q e o p p a) (mm : am_mul Q e o m m b) : CountCoprime Q e o a b := by
  intro c hc ca cb
  refine (hs_row_cases w c e).resolve_right fun ne => ?_
  have nc : ¬ SameRow Q c o := by
    obtain ⟨_,_,ck⟩ := ca
    exact fun co => aq_live w pp hp.2.1 hp.2.1 ((am_zero w ck).mpr (.inl co))
  obtain ⟨q,hq,qc⟩ := count_prime_factor w hc nc ne
  have qp := count_euclid w hq hp.1 hp.1 pp (cd_trans w qc ca)
  obtain ⟨i,hi,qi⟩ := qp.elim id id
  have ie := (hp.2.2.2 q i hq.1 hi qi).resolve_left hq.2.2.1
  have pq := am_congr w qi (am_one_right w (cd_axis w hq.1)) am_refl ie
  have qm := count_euclid w hq hm hm mm (cd_trans w qc cb)
  exact free (cd_move w (qm.elim id id) (am_rev pq) am_refl)

/-- Strip one full prime power. The selector for the remainder
    is preserved modulo its square when the prime is inserted. -/
theorem op_lock_exists (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) :
    ∃ z, rc_count Q e o z ∧ ∀ p a, CountPrime Q e o p → CountDvd Q e o p u →
      am_mul Q e o p p a → CongruentCount Q e o a z p := by
  refine row_count_descent w (fun v => (¬ SameRow Q v o) →
    ∃ z, rc_count Q e o z ∧ ∀ p a, CountPrime Q e o p → CountDvd Q e o p v →
      am_mul Q e o p p a → CongruentCount Q e o a z p) ?_ hu nu
  intro v hv ih nv
  rcases hs_row_cases w v e with ve|ne
  · refine ⟨e,count_one w,?_⟩
    rintro p a hp ⟨k,hk,pk⟩ _
    exact (hp.2.2.1 (factor_one w hp.1 hk (am_move w pk am_refl am_refl ve)).1).elim
  obtain ⟨p,hp,pv⟩ := count_prime_factor w hv nv ne
  obtain ⟨k,d,m,_,pow,hm,nm,dm,free⟩ := op_strip w hp hv nv
  have hd := op_period_power_count w hp.1 pow
  have nde : ¬ SameRow Q d e := fun de =>
    free (cd_move w pv am_refl (am_congr w dm am_one_left de am_refl))
  obtain ⟨x,hx,old⟩ := ih m hm (cd_drop w hm hd nv (aq_comm w dm (cd_axis w hm)) nde) nm
  obtain ⟨a,ha,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨b,hb,mm⟩ := cd_mul w hm hm
  obtain ⟨z,hz,zp,zx⟩ := crt_exists w ha hb (aq_live w pp hp.2.1 hp.2.1) (aq_live w mm nm nm)
    (op_lock_coprime w hp hm free pp mm) hp.1 hx
  refine ⟨z,hz,?_⟩
  intro q c hq qv qq
  have hc := count_mul w hq.1 hq.1 qq
  have nc := aq_live w qq hq.2.1 hq.2.1
  rcases count_euclid w hq hd hm dm qv with qd|qm
  · have pq := (hs_row_cases w p q).resolve_right fun diff =>
      (multiplicity_support w hq ((multiplicity_power w hp pow q).2 diff)).mp qd am_refl
    have ca := cd_move w (cd_self w ha) (am_congr w pp qq pq pq) am_refl
    exact residue_trans w hc (crt_restrict w hc nc ca zp) (residue_of_row w hc nc hp.1 pq)
  exact residue_trans w hc (crt_restrict w hc nc (op_pair_dvd w hq.1 hm qm qm qq mm) zx)
    (old q c hq qm qq)

#print axioms op_lock_coprime
#print axioms op_lock_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
