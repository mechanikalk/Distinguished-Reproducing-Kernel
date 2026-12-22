import OPSilentFar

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

/-- No prime in the selected divisor can enter the product of
    the returns. Hence that divisor can be removed from the
    factorial before we compare divisibility. -/
theorem op_silent_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (dl : am_mul Q e o d l q)
    (hk : rc_count Q e o k)
    (dk : am_mul Q e o d k m) (prod : OPBatch Q e o q o k u)
    (fact : OPFact Q e o m b) (ha : OPSilent Q e o a) (ab : CountDvd Q e o a b)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ya : Smaller Q e o y a)
    (by' : am_mul Q e o b y t) : ¬ CountDvd Q e o u t := by
  have hq := count_mul w (rc_succ (count_one w) two) hl dl
  have hu := (op_batch_live w hq (rc_null am_refl) prod).2.1
  have hb := (op_row_counts w fact).2
  have nb := (op_band_all w fact).1
  have cop : CountCoprime Q e o a u := by
    intro c hc ca cu
    rcases hs_row_cases w c e with ce|ne
    · exact ce
    obtain ⟨p,hp,pc⟩ := count_prime_factor w hc (op_silent_div w ha hc ca).2.1 ne
    obtain ⟨j,r,x,g,n,band,dj,ox,xx,ge,pn⟩ := op_batch_hit w hq (rc_null am_refl)
      prod hp (cd_trans w pc cu)
    have hx := count_add w (rc_null am_refl) (count_mul w hq band.1 dj) ox
    exact (ha.2.2 p hp (cd_trans w pc ca) ⟨x,g,n,hx,xx,ge,pn⟩).elim
  obtain ⟨v,hv,au⟩ := cd_mul w ha.1 hu
  obtain ⟨s,_,ba⟩ := cd_mul w hb ha.1
  obtain ⟨j,_,lj,_⟩ := rpow_total w (cd_axis w hl) hk
  have hj := op_period_power_count w hl lj
  obtain ⟨r,_,jb⟩ := cd_mul w hj hb
  have br := divisor_within w hb (aq_live w jb (op_pow_live w nl lj) nb)
    ⟨j,hj,aq_comm w jb (cd_axis w hb)⟩
  have bu := within_trans w br (op_batch_lower w two hl dl hk prod
    ((ri_double w two).mp dk) fact lj jb)
  have sv := op_within_mul w ha.1 bu (aq_comm w ba (cd_axis w ha.1)) au
  intro ut
  have vt := crt_product_dvd w ha.1 hu au cop (cd_trans w ab
    (show CountDvd Q e o b t from ⟨y,hy,by'⟩)) ut
  exact read_no_back w (op_growth_three_scale w hb nb ya by' ba)
    (within_trans w sv (divisor_within w hv (aq_live w by' nb ny) vt))

/-- Any positive proposed common multiple below a misses an actual
    prime power on at least one return of the scan at any positive even step. -/
theorem op_stride_peak (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (dl : am_mul Q e o d l q)
    (hk : rc_count Q e o k) (dk : am_mul Q e o d k m)
    (fact : OPFact Q e o m b) (ha : OPSilent Q e o a) (ab : CountDvd Q e o a b)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ya : Smaller Q e o y a) :
    ∃ j x g n p i h, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
      am_mul Q e o q j x ∧ am_mul Q e o x x g ∧ IntrinsicSum Q g e n ∧
      CountPrime Q e o p ∧ rpow_at Q e o p i h ∧ CountDvd Q e o h n ∧ ¬ CountDvd Q e o h y := by
  have hq := count_mul w (rc_succ (count_one w) two) hl dl
  have hb := (op_row_counts w fact).2
  obtain ⟨u,prod⟩ := op_batch_exists w hq (rc_null am_refl) hk
  obtain ⟨_,hu,nu⟩ := op_batch_live w hq (rc_null am_refl) prod
  obtain ⟨t,ht,by'⟩ := cd_mul w hb hy
  obtain ⟨p,hp,pu,diff⟩ := op_part_miss w hu nu ht
    (op_silent_miss w two hl nl dl hk dk prod fact ha ab hy ny ya by')
  obtain ⟨j,x,g,n,i,h,_,hj,nj,jk,dx,xx,ge,pi,hn,bh,part⟩ :=
    op_peak_product w hq hk prod ((ri_double w two).mp dk) fact hp pu
  exact ⟨j,x,g,n,p,i,h,hj,nj,jk,dx,xx,ge,hp,pi,hn,fun div =>
    diff (op_part_trans part (op_part_dvd w
      (op_pair_dvd w (op_period_power_count w hp.1 pi) hy (cd_self w hb) div bh by')))⟩

#print axioms op_silent_miss
#print axioms op_stride_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
