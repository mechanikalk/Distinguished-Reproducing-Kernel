import OPSpacingRead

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


/-- The factors on the two adjacent gaps share a divisor q.
    Subtract their two readings after multiplying by the opposite
    half-gap. The midpoints disappear and q divides hk(h+k). -/
theorem op_spacing_triple (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hk : rc_count Q e o k) (hq : rc_count Q e o q)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (uy : IntrinsicSum Q u h y) (yv : IntrinsicSum Q y k v)
    (ha : am_mul Q e o h u a) (kb : am_mul Q e o k v b)
    (qa : CountDvd Q e o q a) (qb : CountDvd Q e o q b)
    (sum : IntrinsicSum Q h k l) (prod : am_mul Q e o h k j)
    (total : am_mul Q e o j l r) : CountDvd Q e o q r := by
  have hj := count_mul w hh hk prod
  have hr := count_mul w hj (count_add w hh hk sum) total
  obtain ⟨m,_,ka⟩ := cd_mul w hk (count_mul w hh hu ha)
  obtain ⟨n,_,hb⟩ := cd_mul w hh (count_mul w hk hv kb)
  have jm := am_compose w (aq_comm w prod (cd_axis w hk)) ha ka
  have jn := am_compose w prod kb hb
  have mr := ag_distrib w (az_rotate w uy sum yv) jm total jn
  exact cd_diff w hq hr (cd_trans w qa ⟨k,hk,aq_comm w ka (cd_axis w (count_mul w hh hu ha))⟩)
    (cd_trans w qb ⟨h,hh,aq_comm w hb (cd_axis w (count_mul w hk hv kb))⟩) mr

/-- At the last mark, all three positive half-gaps are smaller
    than p. The product therefore recovers q without any surplus. -/
theorem op_spacing_last (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (sum : IntrinsicSum Q h k l) (prod : am_mul Q e o h k j)
    (total : am_mul Q e o j l r) (hp : CountPrime Q e o p)
    (lp : Smaller Q e o l p) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (pq : am_mul Q e o p q s) (qr : CountDvd Q e o q r) : CountGCD Q e o r s q := by
  have hl := count_add w hh hk sum
  have hj := count_mul w hh hk prod
  have nl : ¬ SameRow Q l o := fun lo => nh (ro_proper w (roc_nonnegative w hh)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl lo).mp sum)).1
  refine op_cofactor_gcd w (count_mul w hj hl total) hq nq qr hp.1
    (aq_comm w pq (cd_axis w hq)) ?_
  intro i hi ir ip
  obtain ⟨t,ht,it⟩ := ip
  apply (hp.2.2.2 i t hi ht it).resolve_right
  intro te
  have pr := cd_move w ir (am_rev (am_congr w it (am_one_right w (cd_axis w hi)) am_refl te)) am_refl
  have pj := (count_euclid w hp hj hl total pr).resolve_right
    (fixed_small_nonmultiple w hp.1 hp.2.1 hl nl lp)
  exact (count_euclid w hp hh hk prod pj).elim
    (fixed_small_nonmultiple w hp.1 hp.2.1 hh nh (op_limit_strict w hh hp.1 ⟨k,hk,sum⟩ lp))
    (fixed_small_nonmultiple w hp.1 hp.2.1 hk nk
      (op_limit_strict w hk hp.1 ⟨h,hh,an_swap w sum⟩ lp))

#print axioms op_spacing_triple
#print axioms op_spacing_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
