import BRcScale
import BRcWindow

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

/-- Even one factor suffices for a strict saving. -/
theorem brc_ratio (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (sx : rpow_at Q e o s j x) (dy : rpow_at Q e o d j y)
    (sy : am_mul Q e o s y a) (dx : am_mul Q e o d x b) : Within Q e o a b := by
  have hs := rc_succ hd ds
  obtain ⟨i,hi,ij⟩ := (rc_cases hj).resolve_left nj
  obtain ⟨x',sx',_⟩ := bmo_pow w hs hi
  obtain ⟨y',dy',_⟩ := bmo_pow w hd hi
  obtain ⟨g,hg,sd⟩ := cd_mul w hs hd
  exact be_mono w hg (bmo_mono w hd hs ⟨e,count_one w,ds⟩ dy' sx')
    (am_compose w sd ((rpow_step w dy' ij).mp dy) sy)
    (am_compose w (aq_comm w sd (cd_axis w hd)) ((rpow_step w sx' ij).mp sx) dx)

/-- On a late interval one may discard all but the first saving.
    The lower cutoff propagates through the same strides as the signs. -/
theorem brc_shrink (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hm : rc_count Q e o m)
    (sk : am_mul Q e o s k l) (dr : am_mul Q e o d r a)
    (hb : rc_count Q e o b)
    (early : ∀ n z, rc_count Q e o n → Within Q e o n m → BRcWindow Q e o b e n →
      BOTotal Q e o G n z → BEBox Q e o k r n z)
    (prod : BRcProduct Q e o t j u) (nj : ¬ SameRow Q j o)
    (um : am_mul Q e o u m c)
    (part : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H)
    (hn : rc_count Q e o n) (nc : Within Q e o n c) (late : BRcWindow Q e o b u n)
    (read : BOTotal Q e o H n z) : BEBox Q e o l a n z := by
  have hs := rc_succ hd ds
  obtain ⟨hj,hu,_⟩ := brc_data w prod
  obtain ⟨x,sx,hx⟩ := bmo_pow w hs hj
  obtain ⟨y,dy,hy⟩ := bmo_pow w hd hj
  obtain ⟨K',hK,xk⟩ := cd_mul w hx hk
  obtain ⟨R',hR,yr⟩ := cd_mul w hy hr
  obtain ⟨U',_,sK⟩ := cd_mul w hs hK
  obtain ⟨V',_,sR⟩ := cd_mul w hs hR
  obtain ⟨Y',_,sy⟩ := cd_mul w hs hy
  obtain ⟨X',_,dx⟩ := cd_mul w hd hx
  obtain ⟨W',_,xa⟩ := cd_mul w hx (count_mul w hd hr dr)
  have le := brc_ratio w hd ds hj nj sx dy sy dx
  have limit := be_mono w hr le (aq_comm w (am_compose w sy yr sR) (cd_axis w hr))
    (aq_comm w (am_compose w (aq_comm w dx (cd_axis w hx)) dr xa) (cd_axis w hr))
  have bound := brc_local w hA hB hh hd nd ds gap path hk hr hm (brc_back w hb) early prod
    x y K' R' c H n z sx dy xk yr um part hn nc late read
  have out := (bo_layer w (bfs_keep w (bu_data w (bu_law w hA hB hh)) (bic_test w hu)) part).2
  exact be_reduce w hx (bmo_live w (roc_live w hd ds) sx)
    (count_mul w hs hk sk) (count_mul w hd hr dr) hn
    (bo_signed w (bo_sum_data w out) read) (packet_commute w sk xk sK) xa
    (be_more w hn limit (be_extend w hs sK sR bound))

#print axioms brc_ratio
#print axioms brc_shrink
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
