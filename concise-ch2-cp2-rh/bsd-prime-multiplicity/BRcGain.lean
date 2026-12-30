import BRcScale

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

/-- The gain uses the full length with multiplicity. -/
theorem brc_gain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hm : rc_count Q e o m)
    (early : ∀ n z, rc_count Q e o n → Within Q e o n m →
      BOTotal Q e o G n z → BEBox Q e o k r n z)
    (prod : BRcProduct Q e o t j u)
    (ha : rc_count Q e o a) (ak : am_mul Q e o a k l)
    (dx : rpow_at Q e o d j x) (sy : rpow_at Q e o s j y)
    (ax : am_mul Q e o a x b) (by' : Within Q e o b y)
    (um : am_mul Q e o u m c)
    (part : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H)
    (hn : rc_count Q e o n) (nc : Within Q e o n c)
    (read : BOTotal Q e o H n z) : BEBox Q e o l r n z := by
  have hx := bmo_count w hd dx
  have hy := bmo_count w (rc_succ hd ds) sy
  have ny := bmo_live w (roc_live w hd ds) sy
  have out := (bo_layer w (bfs_keep w (bu_data w (bu_law w hA hB hh))
    (bic_test w (brc_data w prod).2.1)) part).2
  obtain ⟨K',hK,yk⟩ := cd_mul w hy hk
  obtain ⟨R',hR,xr⟩ := cd_mul w hx hr
  obtain ⟨U',_,aK⟩ := cd_mul w ha hK
  obtain ⟨V',_,aR⟩ := cd_mul w ha hR
  obtain ⟨W',_,yr⟩ := cd_mul w hy hr
  have limit := be_mono w hr by' (aq_comm w (am_compose w ax xr aR) (cd_axis w hr))
    (aq_comm w yr (cd_axis w hr))
  have bound := brc_scale w hA hB hh hd nd ds gap path hk hr hm early prod
    y x K' R' c H n z sy dx yk xr um part hn nc read
  exact be_reduce w hy ny (count_mul w ha hk ak) hr hn
    (bo_signed w (bo_sum_data w out) read) (packet_commute w ak yk aK) yr
    (be_more w hn limit (be_extend w ha aK aR bound))

/-- A length of at least d a suffices for a saving of a. -/
theorem brc_length (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hm : rc_count Q e o m)
    (early : ∀ n z, rc_count Q e o n → Within Q e o n m →
      BOTotal Q e o G n z → BEBox Q e o k r n z)
    (prod : BRcProduct Q e o t j u)
    (ha : rc_count Q e o a) (ak : am_mul Q e o a k l)
    (da : am_mul Q e o d a b) (bj : Within Q e o b j)
    (um : am_mul Q e o u m c)
    (part : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H)
    (hn : rc_count Q e o n) (nc : Within Q e o n c)
    (read : BOTotal Q e o H n z) : BEBox Q e o l r n z := by
  have hj := (brc_data w prod).1
  obtain ⟨x,dx,hx⟩ := bmo_pow w hd hj
  obtain ⟨y,sy,_⟩ := bmo_pow w (rc_succ hd ds) hj
  obtain ⟨v,_,ax⟩ := cd_mul w ha hx
  exact brc_gain w hA hB hh hd nd ds gap path hk hr hm early prod ha ak dx sy ax
    (bic_ratio w hd nd ds ha hj da bj dx sy ax) um part hn nc read

#print axioms brc_gain
#print axioms brc_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
