import BIvReturn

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

/-- A scan with entries differing from a by at most h after scaling
    gains at most j copies of that error in j steps. -/
theorem bop_window (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hz : rc_count Q e o z) (hh : rc_count Q e o h) (rl : Aligned Q e l)
    (step : ∀ t r s v x, rc_count Q e o t → Within Q e o t n → IntrinsicSum Q z t r →
      G r s → IntrinsicSum Q a v s → am_mul Q e o l v x → Box Q e o x h)
    (hj : rc_count Q e o j) (jn : Within Q e o j n) (zj : IntrinsicSum Q z j i)
    (left : BOScan Q e o G o z b) (right : BOScan Q e o G o i c)
    (ja : am_mul Q e o j a d) (bd : IntrinsicSum Q b d u) (err : IntrinsicSum Q u v c)
    (lv : am_mul Q e o l v x) (hq : am_mul Q e o h j q) : Box Q e o x q := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine rc_induct hj (fun j => ∀ i c d u v x q, Within Q e o j n →
    IntrinsicSum Q z j i → BOScan Q e o G o i c → am_mul Q e o j a d →
    IntrinsicSum Q b d u → IntrinsicSum Q u v c → am_mul Q e o l v x →
    am_mul Q e o h j q → Box Q e o x q) ?_ ?_ i c d u v x q jn zj right ja bd err lv hq
  · intro t to' i c d u v x q _ zt read ta bd err lv ht
    have bc := bo_prefix w am_refl (fun r s y z hr nr _ => data.2.2 r s y z hr nr)
      left read ((rc_add_zero w to').mp zt)
    have bu := (rc_add_zero w ((am_zero w ta).mpr (.inl to'))).mp bd
    have vo := grp.cancel err ((rc_add_zero w am_refl).mpr (am_trans (am_rev bu) bc)) am_refl
    have qo := (am_zero w ht).mpr (.inr to')
    exact ⟨q,rc_null qo,bo_inside w,.inl (am_trans ((am_zero w lv).mpr (.inr vo)) (am_rev qo))⟩
  intro t r ht ih tr i c d u v x q rn zr read ra bd err lv hq
  obtain ⟨p,zt⟩ := plus z t
  have hp := count_add w hz ht zt
  have pi := defect_assoc w zt tr zr
  obtain ⟨s,prev⟩ := bo_exists w data (rc_null am_refl) hp
  obtain ⟨y,iy⟩ := data.1 i (rc_succ hp pi) (roc_live w hp pi)
  obtain ⟨D,ta,_⟩ := am_total w (cd_axis w ht) a
  obtain ⟨U,bD⟩ := plus b D
  obtain ⟨V,UV⟩ := grp.reversible.onto U s
  obtain ⟨X',lV,_⟩ := am_total w rl V
  obtain ⟨Q',_,hT⟩ := cd_mul w hh ht
  have old := ih p s D U V X' Q' (within_trans w ⟨e,count_one w,tr⟩ rn) zt prev ta bD UV lV hT
  obtain ⟨R,aR⟩ := grp.reversible.onto a y
  obtain ⟨Y,lR,_⟩ := am_total w rl R
  have last := step r i y R Y (rc_succ ht tr) rn zr iy aR lR
  have Ua := defect_assoc w bD (ad_right w grp tr ta am_one_left ra) bd
  obtain ⟨W,VR⟩ := plus V R
  have Wv := grp.cancel (bp_grid w UV aR (bk_next w data hp pi prev iy read) Ua VR) err am_refl
  exact be_plus w old last (ag_distrib w ((ag_rows w am_refl am_refl Wv).mp VR) lV lR lv)
    (ag_distrib w tr hT (am_one_right w (cd_axis w hh)) hq)

/-- On a block of length n the two scans each cost at most n times
    the entry bound. The slope is the first scan at the left endpoint. -/
theorem bop_line (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (nk : am_mul Q e o n n k) (mk : am_mul Q e o m k l)
    (hz : rc_count Q e o z)
    (step : ∀ j i x y, rc_count Q e o j → Within Q e o j n → IntrinsicSum Q z j i →
      G i x → am_mul Q e o l x y → Box Q e o y i)
    (hj : rc_count Q e o j) (jn : Within Q e o j n) (zj : IntrinsicSum Q z j i)
    (slope : BOScan Q e o G o z a) (left : BOTotal Q e o G z b)
    (right : BOTotal Q e o G i c) (ja : am_mul Q e o j a d) (bd : IntrinsicSum Q b d u)
    (err : IntrinsicSum Q u v c) (mv : am_mul Q e o m v x) : Box Q e o x i := by
  have hi := count_add w hz hj zj
  have hk := count_mul w hn hn nk
  have rl := cd_axis w (count_mul w hm hk mk)
  have sums := bo_sum_data w data
  have hu := whole_add w (bo_signed w sums left) (whole_mul w (.inl hj) (bo_signed w data slope) ja) bd
  have hv := bpo_diff w (bo_signed w sums right) hu (an_swap w err)
  obtain ⟨s,hs,is'⟩ := cd_mul w hi hn
  obtain ⟨p,_,sn⟩ := cd_mul w hs hn
  obtain ⟨q,_,sj⟩ := cd_mul w hs hj
  obtain ⟨y,kx,_⟩ := am_total w (cd_axis w hk) x
  have lv := am_compose w (aq_comm w mk (cd_axis w hk)) mv kx
  refine be_drop w hk (aq_live w nk nn nn) hi (whole_mul w (.inl hm) hv mv) kx
    (aq_comm w (bhc_assoc w is' nk sn) (cd_axis w hk))
    (be_extent w (be_mono w hs jn sj sn) ?_)
  refine bop_window (n:=j) w sums hz hs rl ?_ hj (bo_inside w) zj left right ja bd err lv sj
  intro t r c v x ht tj zt read av lv
  obtain ⟨d,_,it⟩ := cd_mul w hi ht
  refine be_extent w (be_mono w hi (within_trans w tj jn) it is') ?_
  refine bop_window (n:=j) w data hz hi rl ?_ ht tj zt slope read
    (am_zero_right w (cd_axis w ht)) ((rc_add_zero w am_refl).mpr am_refl) av lv it
  intro g r s v y hg gj zg hit ov vy
  have vs := (rc_add_zero w am_refl).mp (an_swap w ov)
  exact be_extent w (bds_harmonic_add w (bo_inside w) gj zg zj)
    (step g r s y hg (within_trans w gj jn) zg hit (am_move w vy am_refl vs am_refl))

#print axioms bop_window
#print axioms bop_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
