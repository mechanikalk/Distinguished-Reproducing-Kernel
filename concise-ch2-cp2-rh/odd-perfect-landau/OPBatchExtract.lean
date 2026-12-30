import OPBatchOnce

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

/-- Existence of the common comparison, before asking what it detects. -/
theorem op_batch_gcd (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (prod : OPBatch Q e o a b n u)
    (proj : OPBandProjector Q e o m v) :
    ∃ l g, rc_count Q e o l ∧ IntrinsicSum Q l e v ∧ CountGCD Q e o l u g := by
  obtain ⟨_,hv,nv⟩ := op_projector_live w proj
  obtain ⟨l,hl,le⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨g,gcd⟩ := count_gcd w hl (op_batch_live w ha hb prod).2.1
  exact ⟨l,g,hl,le,gcd⟩

/-- A prime of the comparison exceeds the cutoff. Only the lower
    readings of the projector are needed for this implication. -/
theorem op_batch_high (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v) (he : IntrinsicSum Q h e v)
    (gcd : CountGCD Q e o h u y) (hp : CountPrime Q e o p) (py : CountDvd Q e o p y) :
    Smaller Q e o m p := by
  apply (op_bound w hp.1 (op_projector_live w proj).1).resolve_left
  intro pm
  have pv := residue_zero_dvd w hp.1 (op_projector_low w proj hp.1 hp.2.1 pm)
  obtain ⟨q,hq,pq⟩ := cd_diff w hp.1 (count_one w) (cd_trans w py gcd.2.1) pv he
  exact hp.2.2.1 (factor_one w hp.1 hq pq).1

/-- One gcd with the predecessor of the projector extracts precisely
    the primes in the whole product which exceed the common bound. -/
theorem op_batch_extract (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (prod : OPBatch Q e o a b n u)
    (an' : am_mul Q e o a n r) (br : IntrinsicSum Q b r z) (zm : Within Q e o z m)
    (proj : OPBandProjector Q e o m v) (hl : rc_count Q e o l)
    (le : IntrinsicSum Q l e v) (gcd : CountGCD Q e o l u g) (hp : CountPrime Q e o p) :
    CountDvd Q e o p g ↔ Smaller Q e o m p ∧ CountDvd Q e o p u := by
  constructor
  · intro pg
    exact ⟨op_batch_high w proj le gcd hp pg,cd_trans w pg gcd.2.2.1⟩
  rintro ⟨mp,pu⟩
  obtain ⟨t,k,x,c,s,band,at',bk,xx,ce,ps⟩ := op_batch_hit w ha hb prod hp pu
  have hx := count_add w hb (count_mul w ha band.1 at') bk
  have xm := within_trans w ((op_shift w bk br).mpr (op_within_mul w ha band.2.2 at' an')) zm
  have ve := op_projector_high w proj hx xm xx ce hp mp ps
  exact count_greatest w gcd hp.1 (residue_gap_dvd w hp.1 hl (an_swap w le) (residue_symm ve)) pu

#print axioms op_batch_gcd
#print axioms op_batch_high
#print axioms op_batch_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
