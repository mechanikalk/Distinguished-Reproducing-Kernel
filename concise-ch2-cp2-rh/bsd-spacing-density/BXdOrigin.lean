import BXdFixed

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

/-- Subtracting the same spaced copy from agreeing inputs forces the
    same output. No sign or limiting hypothesis is involved. -/
theorem bxd_same (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (eq : BOAgree Q e o F G) (a : BSpDiff Q e o p F H)
    (b : BSpDiff Q e o p G I) : BOAgree Q e o H I := by
  intro n x y hn nn hx iy
  obtain ⟨u,fu⟩ := src.1 n hn nn
  obtain ⟨v,gv⟩ := out.1 n hn nn
  obtain ⟨s,fs⟩ := (bk_stride w src hp.1 hp.2.1).1 n hn nn
  obtain ⟨t,gt⟩ := (bk_stride w out hp.1 hp.2.1).1 n hn nn
  have st := be_scan_outer w out hp.1 hp.2.1 eq n s t hn nn fs gt
  have xt := (ag_rows w am_refl st am_refl).mp (a n u s x hn nn fu fs hx)
  exact (an_group w).cancel (an_swap w xt) (an_swap w (b n v t y hn nn gv gt iy))
    (eq n u v hn nn fu gv)

/-- For a prime already omitted on the input, restricting the spacings of
    the first pass is precisely deletion of its multiples on the output. -/
theorem bxd_origin (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ph : CountDvd Q e o p h) :
    BOAgree Q e o
      (BDsPass Q e o (BSpRough Q e o p (BAOnes Q e)) (BUCoeff Q e o A B h))
      (BSpCut Q e o p (BODiv Q e o (BUCoeff Q e o A B h))) := by
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w law
  have cut := bsp_cut_data w src hp
  have he := count_one w
  have one := ba_ones w
  have full := bsp_rough_data w one he (am_one_live w)
  have miss := bsp_avoid_unit w p p hp (cd_self w hp.1)
  have diff := bds_diff w full (bsp_rough_data w one hp.1 hp.2.1) src hp
    (bds_cut w hp he (am_one_right w (cd_axis w hp.1)) miss)
  refine bxd_same w (bds_data w full src) (bo_repeat_data w cut) hp ?_ diff (bsp_cut_div w src hp)
  have eq : BOAgree Q e o (BUCoeff Q e o A B h) (BSpCut Q e o p (BUCoeff Q e o A B h)) := by
    rintro n x y hn nn nx (⟨pn,yo⟩|⟨_,ny⟩)
    · exact am_trans (bu_omit w law hp ph pn nx) (am_rev yo)
    exact src.2.2 n n x y hn nn am_refl nx ny
  intro n u v hn nn fullU cutV
  obtain ⟨a,na⟩ := (bds_data w one src).1 n hn nn
  obtain ⟨b,nb⟩ := (bo_repeat_data w src).1 n hn nn
  have ua := bds_change w one src (bsp_rough_unit w one) n u a hn nn fullU na
  exact am_trans ua (am_trans (ba_fold_column w src hn nn (bo_inside w) na nb)
    ((bo_div_iff w src cut).mpr eq n b v hn nn nb cutV))

#print axioms bxd_same
#print axioms bxd_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
