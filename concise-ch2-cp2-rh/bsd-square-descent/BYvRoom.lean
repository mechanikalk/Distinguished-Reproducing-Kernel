import BYvBlocks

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

/-- A single clearing works simultaneously for the harmonic sum and
    for the signed sum of double totals. -/
theorem byv_read (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    ∃ l h, BCnCovers Q e o n l ∧ BIvHarmonic Q e o n l h := by
  obtain ⟨l,hl,nl,cover⟩ := bcn_mass_cover w hn
  let F := fun i y => BOScan Q e o (BKStride Q e o (BAOnes Q e) i) o l y
  have data : BOData Q e o F := bk_scan_data (R':=BKStride Q e o (BAOnes Q e)) w
    (fun _ => bk_stride w (ba_ones w)) (fun _ => bk_column w (ba_ones w)) hl
  obtain ⟨h,scan⟩ := bo_exists w data (rc_null am_refl) hn
  have rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l := by
    intro i y hi ni lim read
    obtain ⟨q,hq,iq⟩ := brv_mean_cover w cover i hi ni lim
    have yq := ba_triangle_scan w (bds_stride w (ba_ones w) hi ni hq iq read)
    exact ⟨count_move w hq (am_rev yq),am_move w iq am_refl (am_rev yq) am_refl⟩
  exact ⟨l,h,cover,hl,nl,(biv_seen w scan
    (fun i y hi ni lim iy => (rule i y hi ni lim iy).1)).1,F,data,rule,scan⟩

/-- On (c,c(c+1)] the increment t is positive and the entire harmonic
    sum h is at most 3t. In particular 2h is strictly below 8t. -/
theorem byv_room (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cs : IntrinsicSum Q c e s) (csN : am_mul Q e o c s N) (nl : ¬ SameRow Q l o)
    (rows : BOData Q e o F)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i N →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l)
    (old : BOScan Q e o F o c u) (scan : BOScan Q e o F o N h)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q) (eight : IntrinsicSum Q q q k) :
    ∃ t r b, IntrinsicSum Q u t h ∧ am_mul Q e o k t r ∧ IntrinsicSum Q h h b ∧
      Smaller Q e o b r := by
  have plus := (an_group w).reversible.toProbeSum.total
  have cN := be_mono w hc (be_pos w (rc_succ hc cs) (roc_live w hc cs))
    (am_one_right w (cd_axis w hc)) csN
  obtain ⟨t,d,ht,ut,tt,ud⟩ := byv_blocks w hc nc cs csN rows rule old scan
  obtain ⟨_,iSeen⟩ := biv_seen w old
    (fun i y hi ni lim iy => (rule i y hi ni (within_trans w lim cN) iy).1)
  obtain ⟨i,y,hi,ni,ci,iy,yu⟩ := iSeen c hc nc (bo_inside w)
  have iN : Within Q e o i N := within_trans w
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ci)⟩ cN
  have ⟨hy,iyl⟩ := rule i y hi ni iN iy
  have nt : ¬ SameRow Q t o := by
    intro tz
    have dz := am_trans (am_rev ((rc_add_zero w tz).mp tt)) tz
    have oy : Smaller Q e o o y := ⟨y,hy,fun yo => nl ((am_zero w iyl).mpr (.inr yo)),
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩
    exact read_no_back w oy (within_trans w (within_trans w yu ud)
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr dz⟩)
  obtain ⟨g,dd⟩ := plus d d
  obtain ⟨r,gg⟩ := plus g g
  obtain ⟨b,hh⟩ := plus h h
  obtain ⟨v,dt⟩ := plus d t
  have pt := (ri_double w two).mpr tt
  have qt := am_compose w ((ri_double w two).mpr four) pt ((ri_double w two).mpr dd)
  have kt := am_compose w ((ri_double w two).mpr eight) qt ((ri_double w two).mpr gg)
  have hg := bh_then w (bds_harmonic_add w ud (bo_inside w) ut dt)
    ⟨t,ht,nt,defect_assoc w dt tt dd⟩
  obtain ⟨j,hj,nj,hj'⟩ := hg
  obtain ⟨m,jj⟩ := plus j j
  exact ⟨t,r,b,ut,kt,
    hh,m,count_add w hj hj jj,(ro_rise w (roc_nonnegative w hj)
      ⟨roc_nonnegative w hj,nj⟩ jj).2,bp_grid w hj' hj' gg hh jj⟩

#print axioms byv_read
#print axioms byv_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
