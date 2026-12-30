import BUlImage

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

/-- Each of the x inputs i gives a distinct live image of hd*i+1.
    The argument controls every prefix through a returned power, even
    after excluding all the prime factors of a prescribed d. -/
theorem bul_pack (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hq : rc_count Q e o q) (slots : BUlSlots Q e o h q G)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (prod : am_mul Q e o h d t) (ts : IntrinsicSum Q t e s)
    (hx : rc_count Q e o x) (sx : am_mul Q e o s x z) (pow : rpow_at Q e o z q m)
    (dst : BOScan Q e o (BSmSize Q e o (BSpRough Q e o d G)) o m u) :
    Within Q e o x u := by
  have ht := count_mul w hh hd prod
  have nt := aq_live w prod nh nd
  have hs := rc_succ ht ts
  have hz := count_mul w hs hx sx
  have rough := bsp_rough_data w data hd nd
  obtain ⟨_,src⟩ := bo_exists w (ba_ones w) (rc_null am_refl) hx
  let R := fun i j => ∃ b n, am_mul Q e o t i b ∧ IntrinsicSum Q b e n ∧
    BUlRoot Q e o q n j
  refine bmag_pack w (R := R) (ba_ones w) (bmag_size_data w rough) (fun _ _ _ _ hit => hit.1)
    (ba_fold_move w src (ba_triangle_scan w src)) dst ?_ ?_
  · intro i a hi ni ix ae
    obtain ⟨b,hb,ti⟩ := cd_mul w ht hi
    obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total b e
    have hn := rc_succ hb bn
    have nn := roc_live w hb bn
    have avoid : BSpAvoid Q e o t n := fun p hp pn pt => bp_odd_one w hp (bhc_signed
      (cd_diff w hp.1 (count_one w) (cd_trans w pt ⟨i,hi,ti⟩) pn bn))
    obtain ⟨j,y,root,jy,ny⟩ := bul_image w data one fac hq slots hn nn
      (fun p hp pn ph => avoid p hp pn (cd_trans w ph ⟨d,hd,prod⟩))
    obtain ⟨_,_,hj,nj,⟨v,nv,jv⟩,_⟩ := id root
    have keep : BSpAvoid Q e o d j := fun p hp pj pd =>
      avoid p hp (bul_factor w hn nv hp (cd_trans w pj jv))
        (cd_trans w pd ⟨h,hh,aq_comm w prod (cd_axis w hd)⟩)
    obtain ⟨r,_,si⟩ := cd_mul w hs hi
    have bi := ag_distrib w ts (aq_comm w ti (cd_axis w hi))
      (am_one_right w (cd_axis w hi)) (aq_comm w si (cd_axis w hi))
    have nz := within_trans w (bds_harmonic_add w (bo_inside w) (be_pos w hi ni) bn bi)
      (be_mono w hs ix si sx)
    have jm := within_trans w (divisor_within w hj (bmo_live w nn nv) jv)
      (bmo_mono w hn hz nz nv pow)
    refine ⟨j,hj,nj,jm,⟨b,n,ti,bn,root⟩,?_⟩
    intro v' hit
    obtain ⟨r',hr,er⟩ := bmag_lower w rough hj nj (count_one w) (.inr ⟨keep,jy⟩)
      ny ⟨y,data.2.1 j y hj nj jy,am_one_left⟩ hit
    exact ⟨r',hr,(ag_rows w (am_rev ae) am_refl am_refl).mp er⟩
  rintro i j a b ⟨_,_,ti,ca,left⟩ ⟨_,_,tj,db,right⟩ ab
  exact (am_cancel w nt ti tj).mpr (rc_injective w ca db (bul_unique w left right ab))

#print axioms bul_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
