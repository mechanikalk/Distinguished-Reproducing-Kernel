import BKrMap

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Add with the actual endpoint weights. After summing, cancel the
    very same nonnegative auxiliary scan from both sides. -/
theorem bkr_pack (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ij : IntrinsicSum Q i e j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ha : rc_count Q e o a) (as' : IntrinsicSum Q a e s)
    (good : BKrGood Q e o h G j a s t)
    (ss : IntrinsicSum Q s s μ) (Ss : IntrinsicSum Q μ s ν) (Te : IntrinsicSum Q ν e k)
    (hl : rc_count Q e o l) (lk : am_mul Q e o l k g)
    (hn : rc_count Q e o n)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p n →
      ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l)
    (first : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x)
    (last : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) n y)
    (unit : BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n p)
    (lx : am_mul Q e o l x u) (ly : am_mul Q e o l y v)
    (gp : am_mul Q e o g p b) (ub : IntrinsicSum Q u b z) : Within Q e o v z := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w data) ht nt)
  have ones := bpg_unit w ht
  have hs := rc_succ ha as'
  have hk := rc_succ (count_add w (count_add w hs hs ss) hs Ss) Te
  have hg := count_mul w hl hk lk
  obtain ⟨cost,pos⟩ := bkr_credit w hA hB mask path hr cut ht nt ha as' good hl
  have old := bl_at_data w (ba_ones w) src hn
  have new := bl_at_data w (ba_ones w) dst hn
  have extra := bl_at_data w (ba_ones w) ones hn
  have hold := bl_at_data w (ba_ones w) cost hn
  have prev := bcd_scale w old hl
  have add := bcd_scale w extra hg
  have next := bcd_scale w new hl
  have pair := bwy_sum w prev add
  have right := bcd_scale_scan w new hl (ba_fold w dst hn last) ly
  have left := bcd_scale_scan w old hl (ba_fold w src hn first) lx
  have more := bcd_scale_scan w extra hg (ba_fold w ones hn unit) gp
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨c,mix⟩ := bo_exists w pair ho hn
  obtain ⟨d,pay⟩ := bo_exists w hold ho hn
  obtain ⟨q,all⟩ := bo_exists w (bwy_sum w next hold) ho hn
  have cz := (an_group w).single (bwy_scan w prev add left more mix) ub
  have vd := bwy_scan w next hold right pay all
  obtain ⟨b₁,cd⟩ := (an_group w).reversible.toProbeSum.total c d
  refine be_skip w vd ((ag_rows w cz am_refl am_refl).mp cd)
    (bws_pack w (R := BWsNext Q e o) pair (bwy_sum w next hold) hold ?_ (count_one w)
      mix all pay (fun _ _ _ => bkr_map w hA hB mask path hr cut ij ht nt ha as' good ss Ss Te hl lk hn cover)
      (fun _ _ _ _ => bws_inj w) am_one_left am_one_left cd)
  rintro m y' hm nm ⟨a',b',read,wt,ab⟩
  exact count_mul w (pos m a' hm nm read) (bcd_spacing_count w hn hm nm wt) ab

theorem bkr_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ij : IntrinsicSum Q i e j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ha : rc_count Q e o a) (as' : IntrinsicSum Q a e s)
    (good : BKrGood Q e o h G j a s t)
    (ss : IntrinsicSum Q s s μ) (Ss : IntrinsicSum Q μ s ν) (Te : IntrinsicSum Q ν e k) (hn : rc_count Q e o n)
    (first : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x)
    (last : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) n y)
    (unit : BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n p)
    (kp : am_mul Q e o k p v) (xv : IntrinsicSum Q x v z) : Within Q e o y z := by
  obtain ⟨l,hl,nl,cover⟩ := bcd_cover w hA hB hn
  have hs := rc_succ ha as'
  have hk := rc_succ (count_add w (count_add w hs hs ss) hs Ss) Te
  obtain ⟨g,_,lk⟩ := cd_mul w hl hk
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w data) ht nt)
  have hx := bo_signed w (bo_sum_data w (bo_repeat_data w src)) first
  have hy := bo_signed w (bo_sum_data w (bo_repeat_data w dst)) last
  have hp := bo_signed w (bo_sum_data w (bo_repeat_data w (bpg_unit w ht))) unit
  have hz := whole_add w hx (whole_mul w (.inl hk) hp kp) xv
  obtain ⟨u,lx,_⟩ := am_total w (cd_axis w hl) x
  obtain ⟨q,ly,_⟩ := am_total w (cd_axis w hl) y
  obtain ⟨b,lv,_⟩ := am_total w (cd_axis w hl) v
  obtain ⟨c,lz,_⟩ := am_total w (cd_axis w hl) z
  exact bcd_order w hl nl hy hz ly lz (bkr_pack w hA hB mask path hr cut ij ht nt ha as' good ss Ss Te hl lk hn cover
    first last unit lx ly (am_compose w lk kp lv) (ag_distrib w xv lx lv lz))

#print axioms bkr_pack
#print axioms bkr_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
