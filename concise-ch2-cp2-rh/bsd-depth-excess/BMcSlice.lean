import BMcSlice1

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

/-- Retain both p and its square q. In the column removed by p,
    the images pi with p absent from i miss q, while all qi meet q.
    Their two contributions therefore add to the surviving prefix. -/
theorem bmc_slice (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t g) (miss : ¬ CountDvd Q e o p t)
    (hl : rc_count Q e o l) (hy : rc_count Q e o y) (cover : BACovers Q e o x l)
    (pp : am_mul Q e o p p q) (qy : am_mul Q e o q y x)
    (prime : BSmSize Q e o G p b) (square : BSmSize Q e o G q v)
    (pb : am_mul Q e o p b a) (av : IntrinsicSum Q a v j) (qj : IntrinsicSum Q q j k)
    (before : BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BSmSize Q e o G)) l) o x u)
    (after : BOScan Q e o (BNpPart Q e o (BSpRough Q e o g (BSmSize Q e o G)) l) o y z)
    (kz : am_mul Q e o k z m) (qu : am_mul Q e o q u n) : Within Q e o m n := by
  have hq := count_mul w hp.1 hp.1 pp
  have hx := count_mul w hq hy qy
  have ha := count_mul w hp.1 prime.1 pb
  have size := bmag_size_data w data
  have src := bnp_part w (bsp_rough_data w size ht nt) hl
  have out := bnp_part w (bsp_rough_data w size (count_mul w hp.1 ht pt)
    (aq_live w pt hp.2.1 nt)) hl
  have div : ∀ d, rc_count Q e o d → BFsTest Q e o (CountDvd Q e o d) :=
    fun _ hd => ⟨fun _ hi _ => cd_decide w hd hi,fun _ _ _ _ ij =>
      ⟨fun hit => cd_move w hit am_refl ij,fun hit => cd_move w hit am_refl (am_rev ij)⟩⟩
  have kept := bfs_keep w src (div p hp.1)
  have test := div q hq
  have low := bfs_keep w kept (bfs_neg test)
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨r,rest⟩ := bo_exists w out ho hx
  obtain ⟨s,line⟩ := bo_exists w kept ho hx
  obtain ⟨c,first⟩ := bo_exists w low ho hx
  obtain ⟨d,second⟩ := bo_exists w (bfs_keep w kept test) ho hx
  have rs := bk_sum w kept src (bmd_slice_split w size ht nt hp pt hl) rest line before
  have cd := an_swap w (bk_sum w low kept (bfs_add w kept test) second first line)
  have yx := be_mono w hy (be_pos w hq (aq_live w pp hp.2.1 hp.2.1))
    (am_one_right w (cd_axis w hy)) (aq_comm w qy (cd_axis w hy))
  have zr := (bsz_flat_mono w out (fun _ _ _ _ => bnp_count w) hy hx yx after rest).2
  have avoid : ∀ i j, rc_count Q e o i → am_mul Q e o p i j →
      ¬ CountDvd Q e o p i → ¬ CountDvd Q e o q j := by
    rintro i j _ pi no ⟨h,hh,qh⟩
    obtain ⟨b',_,ph⟩ := cd_mul w hp.1 hh
    have bi := (am_cancel w hp.2.1 (bhc_assoc w pp ph qh) pi).mpr am_refl
    exact no ⟨h,hh,am_move w ph am_refl am_refl bi⟩
  have grp := an_group w
  have pow := rpow_one w (cd_axis w hp.1)
  obtain ⟨_,two⟩ := grp.reversible.toProbeSum.total e e
  obtain ⟨_,_,qb⟩ := cd_mul w hq prime.1
  obtain ⟨_,_,qv⟩ := cd_mul w hq square.1
  obtain ⟨_,_,az,qc,left⟩ := bmc_slice_hit w data fac ht nt hp pt miss hl hy cover hq qy
    ha pow (cd_self w hp.1) (count_square_bound w hp.1 pp) prime
    (aq_comm w (bhc_assoc w pp pb qb) (cd_axis w ha)) qb (bfs_neg test) avoid first after
  obtain ⟨_,_,vz,qd,right⟩ := bmc_slice_hit w data fac ht nt hp pt miss hl hy cover hq qy
    square.1 (rpow_succ pow two pp) ⟨p,hp.1,pp⟩ (bo_inside w) square
    (aq_comm w qv (cd_axis w square.1)) qv test (fun i _ hi qi _ => ⟨i,hi,qi⟩) second after
  obtain ⟨_,jz,_⟩ := am_total w (cd_axis w (count_add w ha square.1 av)) z
  have rq := cd_axis w hq
  obtain ⟨_,qs,_⟩ := am_total w rq s
  obtain ⟨_,qr,_⟩ := am_total w rq r
  obtain ⟨_,qz,_⟩ := am_total w rq z
  have extra := bds_harmonic_add w left right (ad_right w grp av az vz jz) (ag_distrib w cd qc qd qs)
  exact bds_harmonic_add w (be_mono w hq zr qz qr) extra
    (ad_right w grp qj qz jz kz) (ag_distrib w rs qr qs qu)

#print axioms bmc_slice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
