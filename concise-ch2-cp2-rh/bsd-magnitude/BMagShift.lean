import BLfReturn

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

/-- The two possible signs give a unique count magnitude up to
    row agreement. If both signs work, the count is zero. -/
theorem bmag_size_data (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) : BOData Q e o (BSmSize Q e o F) := by
  refine ⟨?_,fun _ _ _ _ hit => .inl hit.1,?_⟩
  · intro i hi ni
    obtain ⟨x,ix⟩ := data.1 i hi ni
    rcases data.2.1 i x hi ni ix with hx|⟨a,ha,ax⟩
    · exact ⟨x,hx,x,ix,.inl am_refl⟩
    exact ⟨a,ha,x,ix,.inr ax⟩
  rintro i j a b hi ni ij ⟨ha,x,ix,sx⟩ ⟨hb,y,jy,sy⟩
  have xy := data.2.2 i j x y hi ni ij ix jy
  rcases sx with xa|ax
  · rcases sy with yb|by'
    · exact am_trans (am_rev xa) (am_trans xy yb)
    obtain ⟨bo,ao⟩ := ro_proper w (roc_nonnegative w hb) (roc_nonnegative w ha)
      ((ag_rows w am_refl (am_trans (am_rev xy) xa) am_refl).mp by')
    exact am_trans ao (am_rev bo)
  rcases sy with yb|by'
  · obtain ⟨ao,bo⟩ := ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
      ((ag_rows w am_refl (am_trans xy yb) am_refl).mp ax)
    exact am_trans ao (am_rev bo)
  exact an_unique w (an_swap w ((ag_rows w am_refl xy am_refl).mp ax)) (an_swap w by')

/-- Each signed charge in the shifted scan is a two-sided bound.
    It therefore controls the count magnitude before summation,
    with one threshold independent of the starting position. -/
theorem bmag_shift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BWnShift Q e o (BSmSize Q e o G) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := bmag_size_data w (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  obtain ⟨c,hc,nc,linear⟩ := bcv_linear w hA hB mask nh path
  have plus := (an_group w).reversible.toProbeSum.total
  intro m hm nm
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨u,hu,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  obtain ⟨k,hk,uc⟩ := cd_mul w hu hc
  obtain ⟨d,kd⟩ := plus k k
  obtain ⟨t,R,ht,nt,⟨out,pos,b,hb,rare⟩,save⟩ :=
    bwn_shift_rare w hA hB mask nh path hc nc linear hu (aq_live w pm (ri_two_live w two) nm)
      (count_add w hk hk kd)
  obtain ⟨v,hv,after⟩ := bb_middle_after w hb ht
  refine ⟨v,hv,?_⟩
  intro z l n j i a B' V x y hz hl vl zl hj jl zj left right aV mV ln
  obtain ⟨bl,tl,_⟩ := after l vl
  have hn := count_add w hz hl zl
  have in' := bds_harmonic_add w (bo_inside w) jl zj zl
  obtain ⟨q,r,hq,hr,⟨d',hd',_,rd⟩,H,tq,Hr⟩ := residue_exists w hz ht nt
  have rl := within_trans w ⟨d',hd',rd⟩ tl
  obtain ⟨I,rj⟩ := plus r j
  have hI := count_add w hr hj rj
  obtain ⟨C,cnt⟩ := bo_exists w out (rc_null am_refl) hI
  obtain ⟨K,kC,_⟩ := am_total w (cd_axis w hk) C
  have Kl := bwn_shift_price w out pos hk kd rare hl bl hI rl jl rj cnt kC
  obtain ⟨s,hs,kn⟩ := cd_mul w hk hn
  obtain ⟨J,_,nj⟩ := cd_mul w hn hj
  obtain ⟨S,sC,_⟩ := am_total w (cd_axis w hs) C
  obtain ⟨L,JS⟩ := plus J S
  obtain ⟨X',uV,_⟩ := am_total w (cd_axis w hu) V
  have box : Box Q e o X' L := by
    refine bwn_shift_scan w data out pos hu hn hs hz hr Hr ?_ left hj zj rj in' right cnt
      aV uV nj sC JS
    intro b p a u' x y d hb nb bn hp np Hp hit chg ua sy ny
    refine bsm_charge w hu hit ua ?_
    intro g q' bg ug
    refine bwn_shift_term w linear hc hu hn uc kn hb nb bn bg (pos p u' hp np chg)
      ug sy ny ?_
    intro uo
    exact save p u' b g q' hp np chg uo hb nb
      (fun _ _ pp pt => cd_add w (cd_trans w pt ⟨q,hq,tq⟩) pp Hp) bg ug
  have nl := aq_comm w ln (cd_axis w hn)
  have nK := bhc_assoc w (aq_comm w kn (cd_axis w hn)) kC sC
  have whole := bpo_diff w (bo_signed w data right) (bo_signed w data left) (an_swap w aV)
  refine bb_middle_half w two hm pm whole (count_mul w hl hn ln) mV uV ?_
  intro Y yy
  exact be_extent w (bds_harmonic_add w (be_mono w hn jl nj nl)
    (be_mono w hn Kl nK nl) JS yy) box

/-- Starting at zero gives the first sum square estimate for
    the magnitudes of the actual coefficients at any depth. -/
theorem bmag_small (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BCrSmall Q e o (BSmSize Q e o G) := by
  intro m hm nm
  obtain ⟨c,hc,late⟩ := bmag_shift w hA hB mask nh path m hm nm
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine ⟨c,hc,?_⟩
  intro n u x y hn _ cn scan mu nn
  exact late o n n n n o u u x y (rc_null am_refl) hn cn (zero n).1 hn
    (bo_inside w) (zero n).1 (bo_start am_refl am_refl) scan (zero u).1 mu nn

#print axioms bmag_size_data
#print axioms bmag_shift
#print axioms bmag_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
