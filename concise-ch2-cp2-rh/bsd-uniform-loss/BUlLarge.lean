import BUlSquare
import BUlRate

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

/-- For 1 ≤ i ≤ x the positions h(x+i)+1 are distinct, avoid h and
    lie strictly above l². If the original row has no negative entry
    through m², every one pays at least l to its first magnitude scan.
    The next n positions in the second scan each contain that prefix. -/
theorem bul_large (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hs : IntrinsicSum Q h e s)
    (hl : rc_count Q e o l) (hx : rc_count Q e o x)
    (ll : am_mul Q e o l l a) (ax : Within Q e o a x)
    (xx : IntrinsicSum Q x x b) (sb : am_mul Q e o s b n)
    (nn : IntrinsicSum Q n n m) (mm : am_mul Q e o m m t)
    (lx : am_mul Q e o l x c) (nc : am_mul Q e o n c d)
    (positive : ∀ j z, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j t →
      BUCoeff Q e o A B h j z → rc_count Q e o z)
    (first : BOScan Q e o (BSmSize Q e o (BUCoeff Q e o A B h)) o n u)
    (total : BOTotal Q e o (BSmSize Q e o (BUCoeff Q e o A B h)) m y) :
    Within Q e o c u ∧ Within Q e o d y := by
  have data := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  have hn := count_mul w (rc_succ hh hs) (count_add w hx hx xx) sb
  have hm := count_add w hn hn nn
  obtain ⟨_,ones⟩ := bo_exists w (ba_ones w) (rc_null am_refl) hx
  obtain ⟨_,la,scaled⟩ := bmd_slice_scan w hl (ba_fold_move w ones (ba_triangle_scan w ones))
  have src := ba_fold_move w scaled (am_congr w la lx am_refl am_refl)
  let R := fun i j => ∃ k r, IntrinsicSum Q x i k ∧ am_mul Q e o h k r ∧ IntrinsicSum Q r e j
  have bound : Within Q e o c u := by
    refine bmag_pack w (R := R) (bmd_slice_data w (ba_ones w) hl)
      (bmag_size_data w data) (fun _ _ _ _ hit => hit.1) src first ?_ ?_
    · rintro i z hi ni ix ⟨_,ve,lv⟩
      obtain ⟨k,xi⟩ := (an_group w).reversible.toProbeSum.total x i
      have hk := count_add w hx hi xi
      have kb := bds_harmonic_add w (bo_inside w) ix xi xx
      have ek := within_trans w (be_pos w hi ni) ⟨x,hx,an_swap w xi⟩
      obtain ⟨r,hr,hk'⟩ := cd_mul w hh hk
      obtain ⟨j,rj⟩ := (an_group w).reversible.toProbeSum.total r e
      have hj := rc_succ hr rj
      have nj := roc_live w hr rj
      have avoid : BSpAvoid Q e o h j := fun p hp pj ph => bp_odd_one w hp (bhc_signed
        (cd_diff w hp.1 (count_one w) (cd_trans w ph ⟨k,hk,hk'⟩) pj rj))
      obtain ⟨q,_,sk⟩ := cd_mul w (rc_succ hh hs) hk
      have kh := aq_comm w hk' (cd_axis w hk)
      have ke := am_one_right w (cd_axis w hk)
      have rk := ag_distrib w hs kh ke (aq_comm w sk (cd_axis w hk))
      have jn := within_trans w (bds_harmonic_add w (bo_inside w) ek rj rk)
        (be_mono w (rc_succ hh hs) kb sk sb)
      refine ⟨j,hj,nj,jn,⟨k,r,xi,hk',rj⟩,?_⟩
      rintro v ⟨hv,g,jg,sign⟩
      obtain ⟨f₁,_,vv⟩ := cd_mul w hv hv
      have gg : am_mul Q e o g g f₁ := by
        rcases sign with gv|vg
        · exact am_move w vv (am_rev gv) (am_rev gv) am_refl
        exact bs_neg_sq w vv vg
      obtain ⟨_,_,jj⟩ := cd_mul w hj hj
      have jm := within_trans w jn ⟨n,hn,nn⟩
      have jf := bul_square w hA hB mask hj nj avoid jg gg jj
        (fun _ _ hi' ni' le => positive _ _ hi' ni'
          (within_trans w le (be_both w hj hm jm jj mm)))
      have kr := be_mono w hk (be_pos w hh nh) ke kh
      have kf := within_trans w kr (within_trans w ⟨e,count_one w,rj⟩ jf)
      have af := bh_up w (bh_then w ax ⟨i,hi,ni,xi⟩) kf
      obtain ⟨p,hp,_,lp⟩ := bh_square_lt w hl hv ll vv af
      have zl := am_congr w lv (am_one_right w (cd_axis w hl)) am_refl ve
      exact ⟨p,hp,(ag_rows w (am_rev zl) am_refl am_refl).mp lp⟩
    rintro i j v z ⟨_,_,xi,ha,av⟩ ⟨_,_,xj,hb,bz⟩ vz
    exact (an_group w).cancel xi xj ((am_cancel w nh ha hb).mpr (rc_injective w av bz vz))
  obtain ⟨_,nu,_⟩ := am_total w (cd_axis w hn) u
  exact ⟨bound,within_trans w (be_mono w hn bound nc nu) (bul_mass w data hn first nn total nu)⟩

#print axioms bul_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
