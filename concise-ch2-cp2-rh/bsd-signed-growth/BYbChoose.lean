import BYaReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h b i k K₀ n t x y : X} {F G : X → X → Prop}

/-- Split the period on this very layer. Zero prime entries give the
    requested saving outside b. Nonzero entries give the same excess
    test for the original layer and every cut dividing b. -/
theorem byb_choose (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hK : rc_count Q e o K₀) (hk : rc_count Q e o k) :
    (∃ t m z, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BSpAvoid Q e o b t ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p t → ∀ y, G p y → SameRow Q y o) ∧
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m ∧
      am_mul Q e o K₀ m z ∧ Within Q e o z t) ∨ BMcJoint Q e o G b k := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨x,hx,nx,ready⟩ := bmc_ready w hA hB mask nh path
  obtain ⟨s,hs,bx⟩ := cd_mul w hb hx
  have ns := aq_live w bx nb nx
  have bs : CountDvd Q e o b s := ⟨x,hx,bx⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  obtain ⟨l,ke⟩ := plus k e
  obtain ⟨d,hd,ql⟩ := cd_mul w hq (rc_succ hk ke)
  obtain ⟨u,su⟩ := plus s e
  have hu := rc_succ hs su
  have nu := roc_live w hs su
  obtain ⟨v,uu⟩ := plus u u
  have hv := count_add w hu hu uu
  have nv := aq_live w ((ri_double w two).mpr uu) (ri_two_live w two) nu
  obtain ⟨g,hg,qv⟩ := cd_mul w hq hv
  obtain ⟨z,hz,qg⟩ := cd_mul w hq hg
  obtain ⟨a,ha,zd⟩ := cd_mul w hz hd
  obtain ⟨c,hc,aa⟩ := cd_mul w ha ha
  obtain ⟨r,cK⟩ := plus c K₀
  obtain ⟨t,m,j,ht,nt,hm,nm,scan,rm,jt,clean,either⟩ :=
    bxy_period w data hs ns (count_add w hc hK cK)
  rcases either with live|zero
  · obtain ⟨i₀,_,cm⟩ := cd_mul w hc hm
    have it := within_trans w (be_mono w hm ⟨K₀,hK,cK⟩
      (aq_comm w cm (cd_axis w hm)) (aq_comm w rm (cd_axis w hm))) jt
    have at' := ready s hs ns ⟨b,hb,aq_comm w bx (cd_axis w hx)⟩ t m ht nt clean live scan
    obtain ⟨w₀,hw,tu⟩ := cd_mul w ht hu
    have nw := aq_live w tu nt nu
    have applyTo : ∀ I, BOData Q e o I →
        (∀ n a, BSpAvoid Q e o s n → G n a → I n a) → BMcPeaks Q e o I k := by
      intro I out retain
      exact bmc_peaks w out hw nw hv nv hk ke two four ql qv qg zd
        (bmc_cover w data out retain hs ns ht nt hm nm ha aa cm it at' su uu tu)
    refine .inr ⟨applyTo G data (fun _ _ _ hit => hit),?_⟩
    intro D₀ hD nD db
    refine applyTo _ (bsp_rough_data w data hD nD) ?_
    intro n a avoid hit
    exact .inr ⟨fun p hp pn pd => avoid p hp pn (cd_trans w pd (cd_trans w db bs)),hit⟩
  obtain ⟨y,_,Km⟩ := cd_mul w hK hm
  have yt := within_trans w (be_mono w hm ⟨c,hc,an_swap w cK⟩
    (aq_comm w Km (cd_axis w hm)) (aq_comm w rm (cd_axis w hm))) jt
  exact .inl ⟨t,m,y,ht,nt,fun p hp pt pb => clean p hp pt (cd_trans w pb bs),zero,scan,Km,yt⟩

/-- Every removed entry contributes zero. Every retained entry is
    bounded by its own magnitude. Use both scans at the same endpoint. -/
theorem byb_rough_box (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (_ht : rc_count Q e o t) (_nt : ¬ SameRow Q t o)
    (left : BOTotal Q e o (BSpRough Q e o t F) n x)
    (right : BOTotal Q e o (BSmSize Q e o F) n y) : Box Q e o x y := by
  have mag := bmag_size_data w data
  have bound : ∀ j u, rc_count Q e o j → ¬ SameRow Q j o → BSpRough Q e o t F j u →
      ∃ v, BSmSize Q e o F j v ∧ Box Q e o u v := by
    intro j u hj nj entry
    obtain ⟨v,hv,a,ja,sign⟩ := mag.1 j hj nj
    refine ⟨v,⟨hv,a,ja,sign⟩,?_⟩
    rcases entry with ⟨_,uo⟩|⟨_,ju⟩
    · exact ⟨o,rc_null am_refl,⟨v,hv,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩,.inl uo⟩
    exact bo_box w (data.2.2 j j a u hj nj am_refl ja ju) ⟨v,hv,bo_inside w,sign⟩
  obtain ⟨z,read,box⟩ := ben_scan_bound
    (F:=BOScan Q e o (BSpRough Q e o t F) o)
    (H:=BOScan Q e o (BSmSize Q e o F) o)
    w (fun _ _ _ _ => ben_scan_bound w bound) left
  have out := bo_sum_data w mag
  have zy := bo_prefix w am_refl (fun i j u v hi ni _ => out.2.2 i j u v hi ni)
    read right am_refl
  exact be_extent w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr zy⟩ box

#print axioms byb_choose
#print axioms byb_rough_box
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
