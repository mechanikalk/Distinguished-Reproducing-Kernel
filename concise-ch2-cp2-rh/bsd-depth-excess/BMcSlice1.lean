import BPzReturn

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

/-- In the column removed by p, a test may retain just the images
    di of indices avoiding p. All other source terms already vanish. -/
theorem bmc_slice_hit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t g) (miss : ¬ CountDvd Q e o p t)
    (hl : rc_count Q e o l) (hy : rc_count Q e o y) (cover : BACovers Q e o x l)
    (hq : rc_count Q e o q) (qy : am_mul Q e o q y x)
    (hc : rc_count Q e o c) (power : rpow_at Q e o p k d) (pd : CountDvd Q e o p d)
    (dq : Within Q e o d q) (dw : BSmSize Q e o G d b)
    (cd : am_mul Q e o c d m) (qb : am_mul Q e o q b m)
    (test : BFsTest Q e o C)
    (accept : ∀ i j, rc_count Q e o i → am_mul Q e o d i j → ¬ CountDvd Q e o p i → C j)
    (line : BOScan Q e o (BFsKeep Q o C (BFsKeep Q o (CountDvd Q e o p)
      (BNpPart Q e o (BSpRough Q e o t (BSmSize Q e o G)) l))) o x u)
    (after : BOScan Q e o (BNpPart Q e o (BSpRough Q e o g (BSmSize Q e o G)) l) o y z) :
    ∃ i j, am_mul Q e o c z i ∧ am_mul Q e o q u j ∧ Within Q e o i j := by
  have hd := bmo_count w hp.1 power
  have nd := bmo_live w hp.2.1 power
  have size := bmag_size_data w data
  have src := bnp_part w (bsp_rough_data w size ht nt) hl
  have out := bnp_part w (bsp_rough_data w size (count_mul w hp.1 ht pt)
    (aq_live w pt hp.2.1 nt)) hl
  have div : BFsTest Q e o (CountDvd Q e o p) :=
    ⟨fun _ hi _ => cd_decide w hp.1 hi,fun _ _ _ _ ij =>
      ⟨fun hit => cd_move w hit am_refl ij,fun hit => cd_move w hit am_refl (am_rev ij)⟩⟩
  have kept := bfs_keep w (bfs_keep w src div) test
  have pos : ∀ j v, BFsKeep Q o C (BFsKeep Q o (CountDvd Q e o p)
      (BNpPart Q e o (BSpRough Q e o t (BSmSize Q e o G)) l)) j v → rc_count Q e o v := by
    rintro j v (⟨_,hit⟩|⟨_,zero⟩)
    · rcases hit with ⟨_,read⟩|⟨_,zero⟩
      · exact bnp_count w read
      exact rc_null zero
    exact rc_null zero
  obtain ⟨a,cz,left⟩ := bmd_slice_scan w hc after
  obtain ⟨b',qu,right⟩ := bmd_slice_scan w hq line
  refine ⟨a,b',cz,qu,bmag_pack w (R := am_mul Q e o d) (bmd_slice_data w out hc)
    (bmd_slice_data w kept hq) ?_ left right ?_ (fun _ _ _ _ f₁ f₂ => (am_cancel w nd f₁ f₂).mpr)⟩
  · rintro j _ _ _ ⟨v,hit,qv⟩
    exact count_mul w hq (pos j v hit) qv
  rintro i _ hi ni iy ⟨v,iv,cv⟩
  obtain ⟨j,hj,di⟩ := cd_mul w hd hi
  have nj := aq_live w di nd ni
  have jx := bmo_mul w hd hy dq iy di qy
  refine ⟨j,hj,nj,jx,di,?_⟩
  rintro r ⟨s,hit,qs⟩
  rcases cd_decide w hp.1 hi with pi|skip
  · have vo : SameRow Q v o := by
      rcases iv with ⟨_,vo⟩|⟨_,_,_,_,read,sign⟩
      · exact vo
      have ao := (read.resolve_right (fun bad => ((bsp_avoid_more w hp ht pt i).mp bad.1).2 pi)).2
      rcases sign with ⟨_,mul⟩|⟨_,vo⟩
      · exact (am_zero w mul).mpr (.inr ao)
      exact vo
    have zo := (am_zero w cv).mpr (.inr vo)
    exact ⟨r,count_mul w hq (pos j s hit) qs,an_swap w ((rc_add_zero w zo).mpr am_refl)⟩
  have keep := (hit.resolve_right (fun no => no.1 (accept i j hi di skip))).2
  have pj := cd_trans w pd ⟨i,hi,di⟩
  have read := (keep.resolve_right (fun no => no.1 pj)).2
  exact bmd_slice_pay w data fac ht nt hp pt miss hl hq power dw cd qb (bo_inside w)
    hi ni di (cover j hj nj jx) iv read cv qs

#print axioms bmc_slice_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
