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
variable {G : X → X → Prop} {A B h J : X}

/-- At a nonzero prime entry, the two magnitudes together give
    p |G(p)| + |G(p²)| ≥ p + c whenever c + i + i² + 1 = p.
    For a unit magnitude the omitted column bounds the square deficit. -/
theorem bmc_size (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p q) (ii : am_mul Q e o i i J)
    (ij : IntrinsicSum Q i J a) (ad : IntrinsicSum Q a e d)
    (_hc : rc_count Q e o c) (cd : IntrinsicSum Q c d p)
    (prime : BSmSize Q e o G p b) (nb : ¬ SameRow Q b o)
    (square : BSmSize Q e o G q v) (pb : am_mul Q e o p b x)
    (xv : IntrinsicSum Q x v y) (pc : IntrinsicSum Q p c z) : Within Q e o z y := by
  have src := bu_reading w hA hB mask
  obtain ⟨hi,data⟩ := bo_layer w src.1 path
  obtain ⟨hb,U,pU,sU⟩ := prime
  obtain ⟨hv,Y,qY,sY⟩ := square
  have ep := am_one_right w (cd_axis w hp.1)
  obtain ⟨j,hj,je⟩ := (rc_cases hb).resolve_left nb
  rcases hs_row_cases w j o with jo|nj
  · have eb := (rc_add_zero w jo).mp (an_swap w je)
    have small : Box Q e o U e :=
      ⟨b,hb,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eb)⟩,sU⟩
    have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
    obtain ⟨_,⟨r,_,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
    obtain ⟨l,hl,rr⟩ := cd_mul w hr.1 hr.1
    obtain ⟨g,pg⟩ := src.1.1 p hp.1 hp.2.1
    obtain ⟨f₀,rf⟩ := src.1.1 r hr.1 hr.2.1
    obtain ⟨u,ru⟩ := data.1 r hr.1 hr.2.1
    obtain ⟨Z,lZ⟩ := data.1 l hl (aq_live w rr hr.2.1 hr.2.1)
    have fo := (src.2.1 r hr).2 cut r f₀ (cd_self w hr.1) rf
    have iu := (rc_add_zero w fo).mp (an_swap w (bo_prime w src.1 unit path hr rf ru))
    obtain ⟨_,hZ,_,V,iV,s,hs,Zs⟩ :=
      bpy_column w hA hB mask hr cut path (rpow_one w (cd_axis w hr.1)) rr ru lZ
    have ZJ := (ag_rows w am_refl am_refl (am_congr w iV ii am_refl (am_rev iu))).mp Zs
    have col : Box Q e o Z J := ⟨Z,hZ,⟨s,hs,ZJ⟩,.inl am_refl⟩
    obtain ⟨t,m,n,pe,gU,Yt,Zm⟩ := bpy_full w hA hB mask hp keep pg hr cut pp rr path
      (rpow_zero (cd_axis w hp.1)) (rpow_zero (cd_axis w hr.1))
      (am_one_right w (cd_axis w (count_mul w hp.1 hp.1 pp)))
      (am_one_right w (cd_axis w hl)) ep (bk_unit w unit path) pU qY lZ
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨I,ei⟩ := plus e i
    have old := bq_box_diff w small (be_self w hi) (bo_prime w src.1 unit path hp pg pU) ei
    have prod := bq_box_mul w old small gU
      (am_one_right w (cd_axis w (count_add w (count_one w) hi ei)))
    have bound := be_plus w col prod Zm (az_rotate w (an_swap w ij) (an_swap w ei) ad)
    have pY := (ag_rows w (am_congr w pe ep am_refl am_refl) am_refl am_refl).mp (an_swap w Yt)
    obtain ⟨W,dv⟩ := plus d v
    have le := bk_upper w (bq_box_diff w bound ⟨v,hv,bo_inside w,sY⟩ pY dv)
    exact bds_harmonic_add w (be_mono w hp.1 (be_pos w hb nb) ep pb)
      (bpg_cancel w (an_swap w cd) dv le) pc xv
  have hd := rc_succ (count_add w hi (count_mul w hi hi ii) ij) ad
  obtain ⟨u,_,pj⟩ := cd_mul w hp.1 hj
  have pu := be_mono w hp.1 (be_pos w hj nj) ep pj
  have zx := bds_harmonic_add w (bo_inside w) (within_trans w ⟨d,hd,cd⟩ pu) pc
    (an_swap w (ag_distrib w je pj ep pb))
  exact within_trans w zx ⟨v,hv,xv⟩

#print axioms bmc_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
