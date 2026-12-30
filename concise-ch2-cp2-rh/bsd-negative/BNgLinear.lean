import BMvReturn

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

/-- For either sign, a lower bound for the mean of the double scan
    persists. Every new summand is at least the old first scan. -/
theorem bng_sign_rate (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → F i a → rc_count Q e o a)
    (hl : rc_count Q e o l) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (nm : Within Q e o n m)
    (first : BOTotal Q e o F n a) (last : BOTotal Q e o F m b)
    (ua : Within Q e o u a) (uu : IntrinsicSum Q u u t) (bb : IntrinsicSum Q b b c)
    (ln : am_mul Q e o l n x) (lm : am_mul Q e o l m y)
    (xt : Within Q e o x t) : Within Q e o y c := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,hd,nd⟩ := nm
  obtain ⟨v,scan⟩ := bo_exists w data (rc_null am_refl) hn
  obtain ⟨r,more⟩ := bo_exists w data (rc_null am_refl) hm
  have hv := (biv_seen w scan (fun _ _ hi ni _ => pos _ _ hi ni)).1
  have hr := (biv_seen w more (fun _ _ hi ni _ => pos _ _ hi ni)).1
  obtain ⟨p,vv⟩ := plus v v
  have hp := count_add w hv hv vv
  obtain ⟨q,_,nv⟩ := cd_mul w hn hv
  obtain ⟨j,_,nj⟩ := cd_mul w hn hp
  have uq := within_trans w ua (bcl_ceiling w data pos hn scan first nv)
  have lp := be_order w hn nn hl hp (aq_comm w ln (cd_axis w hn)) nj
    (within_trans w xt (bds_harmonic_add w uq uq uu (ag_distrib w vv nv nv nj)))
  obtain ⟨g,_,dv⟩ := cd_mul w hd hv
  obtain ⟨h,_,dr⟩ := cd_mul w hd hr
  obtain ⟨z,_,az,gz,_⟩ := bcn_range w (bo_sum_data w data) hn hd nd first last hv hr dv dr
    (fun _ _ hi _ ni im read =>
      ⟨(bsz_flat_mono w data pos hn hi ni scan read).2,
        (bsz_flat_mono w data pos hi hm im read more).2⟩)
  obtain ⟨f₁,_,ld⟩ := cd_mul w hl hd
  obtain ⟨k,_,dp⟩ := cd_mul w hd hp
  obtain ⟨i,zz⟩ := plus z z
  have fi := within_trans w (be_mono w hd lp (aq_comm w ld (cd_axis w hd)) dp)
    (bds_harmonic_add w gz gz (ag_distrib w vv dv dv dp) zz)
  obtain ⟨s,aa⟩ := plus a a
  exact bds_harmonic_add w (within_trans w xt (bds_harmonic_add w ua ua uu aa)) fi
    (ag_distrib w nd ln ld lm) (bp_grid w az az bb aa zz)

/-- At any cut the smaller sign total gives exactly half the loss,
    including when the two totals agree. -/
theorem bng_lesser (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (loss : BClLoss Q e o G m a x c) :
    ∃ u v, BOTotal Q e o (fun j z => BNpPart Q e o G j j z) m u ∧
      BOTotal Q e o (fun j z => BNpPart Q e o (BNpFlip Q o G) j j z) m v ∧
      ((Within Q e o u v ∧ IntrinsicSum Q u u c) ∨
       (Within Q e o v u ∧ IntrinsicSum Q v v c)) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨_,_,_,_,split,same⟩ := bcl_forced w hA hB mask path m hm nm
  have eq := (same h i G a x c mask am_refl path loss).2.2
  obtain ⟨u,left⟩ := (bo_sum_data w (bo_sum_data w (bmag_part_data w data))).1 m hm nm
  obtain ⟨v,right⟩ :=
    (bo_sum_data w (bo_sum_data w (bmag_part_data w (bnp_flip w data)))).1 m hm nm
  refine ⟨u,v,left,right,?_⟩
  rcases split u v left right with ⟨uv,uu⟩|⟨vu,vv⟩
  · exact .inl ⟨uv,(ag_rows w am_refl am_refl eq).mp uu⟩
  exact .inr ⟨vu,(ag_rows w am_refl am_refl eq).mp vv⟩

/-- The cancelled amount per endpoint cannot decrease. The lesser
    sign can switch between the two endpoints. -/
theorem bng_rate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hl : rc_count Q e o l) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (le : Within Q e o n m)
    (old : BClLoss Q e o G n a p t) (loss : BClLoss Q e o G m b q c)
    (ln : am_mul Q e o l n x) (lm : am_mul Q e o l m y)
    (xt : Within Q e o x t) : Within Q e o y c := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨u,v,left,right,first⟩ := bng_lesser w hA hB mask path hn nn old
  obtain ⟨r,s,more,last,final⟩ := bng_lesser w hA hB mask path hm nm loss
  have half : ∃ j, Within Q e o j u ∧ Within Q e o j v ∧ IntrinsicSum Q j j t := by
    rcases first with ⟨uv,uu⟩|⟨vu,vv⟩
    · exact ⟨u,bo_inside w,uv,uu⟩
    exact ⟨v,vu,bo_inside w,vv⟩
  obtain ⟨j,ju,jv,jj⟩ := half
  rcases final with ⟨_,rr⟩|⟨_,ss⟩
  · exact bng_sign_rate w (bmag_part_data w data) (fun _ _ _ _ => bnp_count w)
      hl hn nn hm le left more ju jj rr ln lm xt
  exact bng_sign_rate w (bmag_part_data w (bnp_flip w data)) (fun _ _ _ _ => bnp_count w)
    hl hn nn hm le right last jv jj ss ln lm xt

/-- One quadratic peak after k l supplies the linear bound of slope
    l at that endpoint and every later one. -/
theorem bng_linear (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (peaks : ∀ b, rc_count Q e o b → ∃ m c a v r s, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      Within Q e o b m ∧ BClLoss Q e o G m r s c ∧ am_mul Q e o m m a ∧
      am_mul Q e o k c v ∧ Within Q e o a v) :
    ∀ l, rc_count Q e o l → ∃ b, rc_count Q e o b ∧
      ∀ m r s c y, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
        BClLoss Q e o G m r s c → am_mul Q e o l m y → Within Q e o y c := by
  intro l hl
  obtain ⟨j,hj,kl⟩ := cd_mul w hk hl
  obtain ⟨n,t,a,v,p,q,hn,nn,jn,old,sq,kt,av⟩ := peaks j hj
  obtain ⟨x,hx,ln⟩ := cd_mul w hl hn
  obtain ⟨z,_,jn'⟩ := cd_mul w hj hn
  have za := be_mono w hn jn (aq_comm w jn' (cd_axis w hn)) sq
  have xt := be_order w hk nk hx old.2.2.1 (bhc_assoc w kl ln jn') kt (within_trans w za av)
  refine ⟨n,hn,?_⟩
  intro m r s c y hm nm le loss lm
  exact bng_rate w hA hB mask path hl hn nn hm nm le old loss ln lm xt

#print axioms bng_sign_rate
#print axioms bng_lesser
#print axioms bng_rate
#print axioms bng_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
