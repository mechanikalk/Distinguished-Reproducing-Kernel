import BYbSignWindow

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- An arbitrarily late peak of the first sum supplies a fixed
    threshold for every following endpoint. No bound on the signed
    double total enters this comparison. -/
theorem byb_sign_slope (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hc : rc_count Q e o c) (linear : BGrLinear Q e o c G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (peaks : BMdPeaks Q e o G k)
    (hm : rc_count Q e o m) :
    ∃ l, rc_count Q e o l ∧ ∀ n y v a, rc_count Q e o n → Within Q e o l n →
      BOScan Q e o (BSmSize Q e o G) o n y → am_mul Q e o m y v →
      BOTotal Q e o (BSmSize Q e o G) n a → Within Q e o v a := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,hr,mc⟩ := cd_mul w hm hc
  obtain ⟨t,ht,mr⟩ := cd_mul w hm hr
  obtain ⟨u,tt⟩ := plus t t
  have hu := count_add w ht ht tt
  obtain ⟨_,hku,ku⟩ := cd_mul w hk hu
  obtain ⟨b,x,_,hb,_,kb,first,kx,high⟩ := peaks _ hku
  have hx := (biv_seen w first (fun _ _ _ _ _ hit => hit.1)).1
  have ux := be_order w hk nk hu hx ku kx (within_trans w kb high)
  obtain ⟨q,bm⟩ := plus b m
  have hq := count_add w hb hm bm
  obtain ⟨l,qq⟩ := plus q q
  have sums := bo_sum_data w (bmag_size_data w data)
  obtain ⟨a,early⟩ := bo_exists w sums (rc_null am_refl) hb
  refine ⟨l,count_add w hq hq qq,?_⟩
  rintro n y v z hn ⟨s,hs,ls⟩ last my final
  obtain ⟨d,qs⟩ := plus q s
  have hd := count_add w hq hs qs
  have qd := az_rotate w qq qs ls
  obtain ⟨j,bd⟩ := plus b d
  have hj := count_add w hb hd bd
  have jm := bp_swap w bm qd bd
  obtain ⟨p,mid⟩ := bo_exists w sums (rc_null am_refl) hj
  obtain ⟨_,_,dx⟩ := cd_mul w hd hx
  obtain ⟨_,az,more⟩ := byb_sign_range w data hb hd bd first early mid dx
  obtain ⟨_,_,tn⟩ := cd_mul w ht hn
  obtain ⟨_,_,tq⟩ := cd_mul w ht hq
  obtain ⟨_,_,td⟩ := cd_mul w ht hd
  obtain ⟨_,_,ud⟩ := cd_mul w hu hd
  have price := bds_harmonic_add w (be_mono w ht ⟨s,hs,qs⟩ tq td) (bo_inside w)
    (ag_distrib w qd tq td tn) (ad_right w (an_group w) tt td td ud)
  have paid := within_trans w price (within_trans w
    (be_mono w hd ux (aq_comm w ud (cd_axis w hd)) dx)
    (within_trans w more ⟨a,byb_sign_count w early,an_swap w az⟩))
  exact byb_sign_window w data hc linear hm mc mr hj jm tn paid mid final last my

/-- Every fixed multiple of the signed first sum fits inside the
    absolute double total at the same endpoint throughout the tail. -/
theorem byb_sign_jump (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) :
    ∃ l, rc_count Q e o l ∧ ∀ n s a z d, rc_count Q e o n → Within Q e o l n →
      BOScan Q e o G o n s → BOTotal Q e o (BSmSize Q e o G) n a →
      Box Q e o z m → am_mul Q e o z s d → Box Q e o d a := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨c,hc,_,linear⟩ := bcv_linear w hA hB mask nh path
  obtain ⟨s,hs,ns,all⟩ := bmd_family w hA hB mask nh (count_one w) (am_one_live w) hi
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  obtain ⟨g,hg,qs⟩ := cd_mul w hq hs
  obtain ⟨k,hk,qg⟩ := cd_mul w hq hg
  have nq := aq_live w four np np
  have nk := aq_live w qg nq (aq_live w qs nq ns)
  have peaks : BMdPeaks Q e o G k := fun _ hb =>
    bcl_witness w (bmag_size_data w data) (fun _ _ _ _ hit => hit.1) hs ns
      (all i G path (bo_inside w)).1 two four qs qg hb
  obtain ⟨l,hl,late⟩ := byb_sign_slope w data hc linear hk nk peaks hm
  refine ⟨l,hl,?_⟩
  intro n s a z d hn lim scan total sign zs
  obtain ⟨y,read,box⟩ := bsm_size w data scan
  have hy := (biv_seen w read (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨v,_,my⟩ := cd_mul w hm hy
  exact be_extent w (late n y v a hn lim read my total) (bq_box_mul w sign box zs my)

#print axioms byb_sign_slope
#print axioms byb_sign_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
