import BMcReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

theorem bxd_dvd_data (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t) :
    BOData Q e o (BFsKeep Q o (fun i => CountDvd Q e o i t) (BAOnes Q e)) :=
  bfs_keep w (ba_ones w)
    ⟨fun _ hi _ => cd_decide w hi ht,
      fun _ _ _ _ ij => ⟨fun it => cd_move w it ij am_refl,
        fun jt => cd_move w jt (am_rev ij) am_refl⟩⟩

/-- Split a fixed period by the primes dividing the varying period t.
    Both products are exact, even if their prime exponents differ. -/
theorem bxd_split (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (scan : BOScan Q e o (BSpRough Q e o u (BAOnes Q e)) o u v) :
    ∃ a r c d, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      am_mul Q e o a r u ∧ am_mul Q e o c d v ∧
      BOScan Q e o (BSpRough Q e o a (BAOnes Q e)) o a c ∧
      BOScan Q e o (BSpRough Q e o r (BAOnes Q e)) o r d ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p a → CountDvd Q e o p t) ∧
      BSpAvoid Q e o t r := by
  have pick : ∀ p, CountPrime Q e o p →
      (∀ v, BFsKeep Q o (fun i => CountDvd Q e o i t) (BAOnes Q e) p v → ¬ SameRow Q v o) ∨
      (∀ v, BSpRough Q e o t (BAOnes Q e) p v → ¬ SameRow Q v o) := by
    intro p hp
    rcases cd_decide w hp.1 ht with pt|miss
    · refine .inl ?_
      rintro v (⟨_,ve⟩|⟨no,_⟩)
      · exact fun vo => am_one_live w (am_trans (am_rev ve) vo)
      exact (no pt).elim
    have avoid : BSpAvoid Q e o t p :=
      fun _ hq qp qt => miss (cd_move w qt (bhc_prime w hq hp qp) am_refl)
    refine .inr ?_
    rintro v (⟨no,_⟩|⟨_,ve⟩)
    · exact (no avoid).elim
    exact fun vo => am_one_live w (am_trans (am_rev ve) vo)
  obtain ⟨a,r,c,d,ha,na,hr,nr,ar,cd,left,right,L',R'⟩ :=
    bmc_split w (bxd_dvd_data w ht) (bsp_rough_data w (ba_ones w) ht nt) pick hu nu v scan
  refine ⟨a,r,c,d,ha,na,hr,nr,ar,cd,left,right,?_,?_⟩
  · intro p hp pa
    exact (cd_decide w hp.1 ht).resolve_right
      (fun miss => L' p hp pa o (.inr ⟨miss,am_refl⟩) am_refl)
  exact fun p hp pr pt => R' p hp pr o
    (.inl ⟨fun avoid => avoid p hp (cd_self w hp.1) pt,am_refl⟩) am_refl

/-- On the product of the periods the inclusion of allowed rows
    compares the two whole-period counts without rounding. -/
theorem bxd_compare (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (base : BOScan Q e o (BSpRough Q e o a (BAOnes Q e)) o a c)
    (keep : ∀ p, CountPrime Q e o p → CountDvd Q e o p a → CountDvd Q e o p t) :
    ∃ x y, am_mul Q e o a m x ∧ am_mul Q e o t c y ∧ Within Q e o x y := by
  have src := bsp_rough_data w (ba_ones w) ht nt
  have out := bsp_rough_data w (ba_ones w) ha na
  obtain ⟨b,hb,prod⟩ := cd_mul w ha ht
  obtain ⟨x,l⟩ := bo_exists w src (rc_null am_refl) hb
  obtain ⟨y,r⟩ := bo_exists w out (rc_null am_refl) hb
  refine ⟨x,y,bds_period w ht nt ha prod scan l,
    bds_period w ha na ht (aq_comm w prod (cd_axis w ht)) base r,
    bsz_scan_le w src out ?_ l r⟩
  rintro i j k _ _ (⟨_,jo⟩|⟨clean,je⟩) (⟨no,ko⟩|⟨_,ke⟩)
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans jo (am_rev ko))⟩
  · exact ⟨e,count_one w,an_swap w ((rc_add_zero w jo).mpr (am_rev ke))⟩
  · exact (no (fun p hp pi pa => clean p hp pi (keep p hp pa))).elim
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans je (am_rev ke))⟩

/-- Every divisor of t avoids r. Round up only on the r side,
    using at most two copies of n once n reaches r. -/
theorem bxd_bound (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (avoid : BSpAvoid Q e o t r)
    (base : BOScan Q e o (BSpRough Q e o r (BAOnes Q e)) o r d)
    (hn : rc_count Q e o n) (rn : Within Q e o r n)
    (read : BOScan Q e o (BFsKeep Q o (fun i => CountDvd Q e o i t) (BAOnes Q e)) o n s)
    (nn : IntrinsicSum Q n n l) (rs : am_mul Q e o r s x) (dl : am_mul Q e o d l y) :
    Within Q e o x y := by
  have hd := (bge_scan w hr nr base).1
  have grp := an_group w
  obtain ⟨q,a,hq,ha,⟨b,hb,_,ab⟩,z,rq,za⟩ := residue_exists w hn hr nr
  obtain ⟨i,qi⟩ := grp.reversible.toProbeSum.total q e
  have hi := rc_succ hq qi
  obtain ⟨m,hm,ir⟩ := cd_mul w hi hr
  have zr := ad_right w grp qi (aq_comm w rq (cd_axis w hq)) am_one_left ir
  have nm : Within Q e o n m := ⟨b,hb,defect_assoc w za ab zr⟩
  have ml := bds_harmonic_add w ⟨a,ha,za⟩ rn zr nn
  have out := bsp_rough_data w (ba_ones w) hr nr
  obtain ⟨u,part⟩ := bo_exists w out (rc_null am_refl) hn
  obtain ⟨v,full⟩ := bo_exists w out (rc_null am_refl) hm
  have su : Within Q e o s u := by
    refine bsz_scan_le w (bxd_dvd_data w ht) out ?_ read part
    rintro i j k _ _ (⟨it,je⟩|⟨_,jo⟩) (⟨no,ko⟩|⟨_,ke⟩)
    · exact (no (fun p hp pi pr => avoid p hp pr (cd_trans w pi it))).elim
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans je (am_rev ke))⟩
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans jo (am_rev ko))⟩
    exact ⟨e,count_one w,an_swap w ((rc_add_zero w jo).mpr (am_rev ke))⟩
  have uv := (bds_mono w hr nr hn hm nm part full).2
  have iv := bds_period w hr nr hi ir base full
  obtain ⟨h,rv,_⟩ := am_total w (cd_axis w hr) v
  have dm := packet_commute w (aq_comm w ir (cd_axis w hr)) (aq_comm w iv (cd_axis w hd)) rv
  exact within_trans w (be_mono w hr (within_trans w su uv) rs rv) (be_mono w hd ml dm dl)

#print axioms bxd_dvd_data
#print axioms bxd_split
#print axioms bxd_compare
#print axioms bxd_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
