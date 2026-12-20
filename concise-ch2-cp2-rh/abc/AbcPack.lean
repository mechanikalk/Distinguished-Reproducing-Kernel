import AbcExtract
import AbcBlockOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d l m n p q r s t u v x y z : X}

theorem abc_dvd_product (w : rw_marked Q e o f M D P)
    (ab : CountDvd Q e o a b) (cd : CountDvd Q e o c d)
    (ac : am_mul Q e o a c x) (bd : am_mul Q e o b d y) :
    CountDvd Q e o x y := by
  obtain ⟨i,hi,ai⟩ := ab
  obtain ⟨j,hj,cj⟩ := cd
  obtain ⟨k,hk,ij⟩ := cd_mul w hi hj
  exact ⟨k,hk,aq_quad w ai cj ac ij bd⟩

theorem abc_dvd_power (w : rw_marked Q e o f M D P)
    (ab : CountDvd Q e o a b) (al : rpow_at Q e o a l x) (bl : rpow_at Q e o b l y) :
    CountDvd Q e o x y := by
  obtain ⟨i,hi,ai⟩ := ab
  obtain ⟨j,_,il,_⟩ := rpow_total w (cd_axis w hi) (rpow_count al)
  exact ⟨j,abc_power_count w hi il,(rpow_product w ai al il).mp bl⟩

/-- The same counting quotient remains after cancelling the common
    nonzero factor from both endpoints of a divisibility test. -/
theorem abc_dvd_cancel (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (ab : am_mul Q e o a b x) (ac : am_mul Q e o a c y)
    (xy : CountDvd Q e o x y) (hb : rc_count Q e o b) : CountDvd Q e o b c := by
  obtain ⟨i,hi,xi⟩ := xy
  obtain ⟨j,_,bi⟩ := cd_mul w hb hi
  obtain ⟨k,aj,_⟩ := am_total w (ad_axis w ab) j
  have cj := (am_cancel w na ac aj).mpr (am_assoc w ab bi xi aj)
  exact ⟨i,hi,am_move w bi am_refl am_refl (am_rev cj)⟩

theorem abc_prime_of_power (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hy : rc_count Q e o y)
    (yl : rpow_at Q e o y l z) (pz : CountDvd Q e o p z) : CountDvd Q e o p y := by
  refine rpow_induct yl (fun _ v => CountDvd Q e o p v → CountDvd Q e o p y) ?_ ?_ pz
  · rintro _ _ _ ve ⟨i,hi,pi⟩
    exact (hp.2.2.1 (factor_one w hp.1 hi (am_move w pi am_refl am_refl ve)).1).elim
  intro _ _ _ _ prev ih _ yv div
  exact (count_euclid w hp hy (abc_power_count w hy prev) yv div).elim (fun h => h) ih

/-- If q^l d divides y^l, first remove q from y. Every prime of d
    must occur in the resulting quotient, so q rad(d) divides y. -/
theorem abc_pack_base (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (ml : IntrinsicSum Q m e l)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (hd : rc_count Q e o d)
    (ql : rpow_at Q e o q l a) (ad : am_mul Q e o a d n)
    (td : AbcRadical Q e o d t) (qt : am_mul Q e o q t s)
    (hy : rc_count Q e o y) (yl : rpow_at Q e o y l z)
    (nz : CountDvd Q e o n z) : CountDvd Q e o s y := by
  rcases hs_row_cases w y o with yo|ny
  · exact cd_zero w (count_mul w hq td.1 qt) yo
  have hz := abc_power_count w hy yl
  have cap : AbcCap Q e o e m := fun _ _ _ tj =>
    ⟨m,hm,an_swap w ((rc_add_zero w (tally_unit w tj am_refl)).mpr am_refl)⟩
  have test := abc_block_order w hz (abc_power_live w hy ny yl) hm ml hy ny
    (count_one w) (am_one_live w) yl (am_one_right w (cd_axis w hz)) cap hq ql
  obtain ⟨i,hi,qi⟩ := test.mp (cd_trans w ⟨d,hd,ad⟩ nz)
  obtain ⟨j,_,il,_⟩ := rpow_total w (cd_axis w hi) (rc_succ hm ml)
  have aj := (rpow_product w qi ql il).mp yl
  have dj := abc_dvd_cancel w (abc_power_live w hq nq ql) ad aj nz hd
  have ti : CountDvd Q e o t i := by
    refine (td.2 i hi).mpr ?_
    intro p hp np cover pd
    exact abc_prime_of_power w ((count_image_prime w hp np).mpr cover) hi il (cd_trans w pd dj)
  exact abc_dvd_product w (cd_self w hq) ti qt qi

/-- The bases whose lth powers are multiples of n form a single
    divisibility image. Its generator s satisfies n ∣ s^l ∣ rad(n)^l n. -/
theorem abc_pack (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (ml : IntrinsicSum Q m e l)
    (rad : AbcRadical Q e o n r) :
    ∃ s u x v, rc_count Q e o s ∧ (¬ SameRow Q s o) ∧
      rpow_at Q e o s l u ∧ rpow_at Q e o r l x ∧ am_mul Q e o x n v ∧
      CountDvd Q e o n u ∧ CountDvd Q e o u v ∧
      ∀ y z, rc_count Q e o y → rpow_at Q e o y l z →
        (CountDvd Q e o n z ↔ CountDvd Q e o s y) := by
  obtain ⟨q,d,a,hq,nq,hd,nd,ql,ad,cap⟩ := abc_extract w hn nn hm ml
  obtain ⟨t,td⟩ := abc_radical_exists w hd nd
  have nt := ((abc_radical_iff w hd nd).mp td).2.1
  obtain ⟨s,hs,qt⟩ := cd_mul w hq td.1
  have hl := rc_succ hm ml
  have ha := abc_power_count w hq ql
  obtain ⟨b,tl,hb,_⟩ := abc_power w td.1 nt hl
  obtain ⟨u,_,ab⟩ := cd_mul w ha hb
  have sl := (rpow_product w qt ql tl).mpr ab
  have db := (abc_cap_iff w hd nd td tl).mp (fun p j hp tj =>
    within_trans w (cap p j hp tj) ⟨e,count_one w,ml⟩)
  have nu := abc_dvd_product w (cd_self w ha) db ad ab
  have dn : CountDvd Q e o d n := ⟨a,ha,aq_comm w ad (cd_axis w hd)⟩
  have tr : CountDvd Q e o t r := (td.2 r rad.1).mpr (fun p hp np cover pd =>
    (rad.2 r rad.1).mp (cd_self w rad.1) p hp np cover (cd_trans w pd dn))
  obtain ⟨x,_,rl,_⟩ := rpow_total w (cd_axis w rad.1) hl
  obtain ⟨v,_,xn⟩ := cd_mul w (abc_power_count w rad.1 rl) hn
  have uv := abc_dvd_product w (abc_dvd_power w tr tl rl) ⟨d,hd,ad⟩
    (aq_comm w ab (cd_axis w hb)) xn
  refine ⟨s,u,x,v,hs,aq_live w qt nq nt,sl,rl,xn,nu,uv,?_⟩
  intro y z hy yl
  exact ⟨abc_pack_base w hm ml hq nq hd ql ad td qt hy yl,
    fun sy => cd_trans w nu (abc_dvd_power w sy sl yl)⟩

#print axioms abc_dvd_product
#print axioms abc_dvd_power
#print axioms abc_dvd_cancel
#print axioms abc_prime_of_power
#print axioms abc_pack_base
#print axioms abc_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
