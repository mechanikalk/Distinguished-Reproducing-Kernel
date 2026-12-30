import BMdSlice1
import BMdSlice2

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

/-- A single omitted prime releases its full column. Within that
    column use only the positions di for i up to the smaller cutoff.
    The same clearing and the same magnitude row occur in all three scans. -/
theorem bmd_slice (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t g) (miss : ¬ CountDvd Q e o p t)
    (hl : rc_count Q e o l) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (cover : BACovers Q e o x l)
    (pp : am_mul Q e o p p q) (qy : am_mul Q e o q y a) (ax : Within Q e o a x)
    (hc : rc_count Q e o c) (power : rpow_at Q e o p k d) (pd : CountDvd Q e o p d)
    (dq : Within Q e o d q) (dw : BSmSize Q e o G d b)
    (cd : am_mul Q e o c d m) (qb : am_mul Q e o q b n) (mn : Within Q e o m n)
    (before : BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BSmSize Q e o G)) l) o x u)
    (after : BOScan Q e o (BNpPart Q e o (BSpRough Q e o g (BSmSize Q e o G)) l) o x v)
    (small : BOScan Q e o (BNpPart Q e o (BSpRough Q e o g (BSmSize Q e o G)) l) o y z) :
    ∃ i j r s, am_mul Q e o q v i ∧ am_mul Q e o c z j ∧ IntrinsicSum Q i j r ∧
      am_mul Q e o q u s ∧ Within Q e o r s := by
  have hq := count_mul w hp.1 hp.1 pp
  have hd := bmo_count w hp.1 power
  have nd := bmo_live w hp.2.1 power
  have size := bmag_size_data w data
  have src := bnp_part w (bsp_rough_data w size ht nt) hl
  have out := bnp_part w (bsp_rough_data w size (count_mul w hp.1 ht pt)
    (aq_live w pt hp.2.1 nt)) hl
  have test : BFsTest Q e o (CountDvd Q e o p) :=
    ⟨fun _ hi _ => cd_decide w hp.1 hi,fun _ _ _ _ ij =>
      ⟨fun hit => cd_move w hit am_refl ij,fun hit => cd_move w hit am_refl (am_rev ij)⟩⟩
  have kept := bfs_keep w src test
  obtain ⟨h,line⟩ := bo_exists w kept (rc_null am_refl) hx
  have add := bk_sum w kept src (bmd_slice_split w size ht nt hp pt hl) after line before
  obtain ⟨j,cz,left⟩ := bmd_slice_scan w hc small
  obtain ⟨a',qh,right⟩ := bmd_slice_scan w hq line
  obtain ⟨i,qv,_⟩ := am_total w (cd_axis w hq) v
  obtain ⟨s,qu,_⟩ := am_total w (cd_axis w hq) u
  obtain ⟨r,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  refine ⟨i,j,r,s,qv,cz,ij,qu,bds_harmonic_add w (bo_inside w) ?_ ij (ag_distrib w add qv qh qu)⟩
  refine bmag_pack w (R := am_mul Q e o d) (bmd_slice_data w out hc) (bmd_slice_data w kept hq)
    ?_ left right ?_ (fun _ _ _ _ first second => (am_cancel w nd first second).mpr)
  · rintro _ _ _ _ ⟨_,hit,qb⟩
    rcases hit with ⟨_,read⟩|⟨_,zero⟩
    · exact count_mul w hq (bnp_count w read) qb
    exact count_mul w hq (rc_null zero) qb
  rintro i u hi ni iy ⟨v,iv,cv⟩
  obtain ⟨j,hj,di⟩ := cd_mul w hd hi
  have nj := aq_live w di nd ni
  obtain ⟨s',_,dy⟩ := cd_mul w hd hy
  have sa := be_mono w hy dq (aq_comm w dy (cd_axis w hy)) (aq_comm w qy (cd_axis w hy))
  have jx := within_trans w (be_mono w hd iy di dy) (within_trans w sa ax)
  refine ⟨j,hj,nj,jx,di,?_⟩
  rintro _ ⟨_,hit,qw⟩
  have pj := cd_trans w pd ⟨i,hi,di⟩
  have jw := (hit.resolve_right (fun no => no.1 pj)).2
  exact bmd_slice_pay w data fac ht nt hp pt miss hl hq power dw cd qb mn hi ni di
    (cover j hj nj jx) iv jw cv qw

#print axioms bmd_slice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
