import BYiExtend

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

/-- Alternating halves give two lists. One last spacing is at most
    i, the other at most half of i, ready for the next extension. -/
theorem byi_pair (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hn : rc_count Q e o n) (hc : rc_count Q e o c)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (cut : BACovers Q e o t h)
    (sparse : ∀ i v y, rc_count Q e o i → Within Q e o t i →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o i v →
      am_mul Q e o c v y → Within Q e o y i)
    (hi : rc_count Q e o i) (ine : Within Q e o i n)
    (rest : BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o i u)
    (ku : am_mul Q e o k u x) (cx : am_mul Q e o c x y) :
    ∃ p q A B l m L, rc_count Q e o p ∧ rc_count Q e o q ∧ Within Q e o p i ∧
      IntrinsicSum Q q q l ∧ Within Q e o l i ∧
      rc_count Q e o A ∧ rc_count Q e o B ∧ BYiRun Q e o F n h k p A ∧ BYiRun Q e o F n h k q B ∧
      IntrinsicSum Q A B m ∧ IntrinsicSum Q m m L ∧ Within Q e o y L := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have src := bl_rest_data w data (bsp_rough_data w (ba_ones w) hh nh) hn
  refine row_count_descent w (fun i => ∀ u x y, Within Q e o i n →
    BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o i u →
    am_mul Q e o k u x → am_mul Q e o c x y →
    ∃ p q A B l m L, rc_count Q e o p ∧ rc_count Q e o q ∧ Within Q e o p i ∧
      IntrinsicSum Q q q l ∧ Within Q e o l i ∧
      rc_count Q e o A ∧ rc_count Q e o B ∧ BYiRun Q e o F n h k p A ∧ BYiRun Q e o F n h k q B ∧
      IntrinsicSum Q A B m ∧ IntrinsicSum Q m m L ∧ Within Q e o y L) ?_ hi u x y ine rest ku cx
  intro i hi ih u x y ine rest ku cx
  rcases bds_bound w (.inl hi) ht with ⟨f,hf,nf,tf⟩|it
  case inr =>
    have xo := (am_zero w ku).mpr (.inr (byf_blank w cut it rest))
    have yo := (am_zero w cx).mpr (.inr xo)
    have ho : rc_count Q e o o := rc_null am_refl
    have oi : Within Q e o o i := ⟨i,hi,(zero i).1⟩
    exact ⟨o,o,o,o,o,o,o,ho,ho,oi,(zero o).1,oi,ho,ho,byi_empty,byi_empty,
      (zero o).1,(zero o).1,o,ho,(rc_add_zero w am_refl).mpr yo⟩
  obtain ⟨a,d,ha,hd,near,ad⟩ := bk_halves w hi
  have da : Within Q e o d a := by
    rcases near with eq|step
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
    exact ⟨e,count_one w,step⟩
  have na : ¬ SameRow Q a o := by
    intro ao
    obtain ⟨j,hj,dj⟩ := da
    have do' := (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl ao).mp dj)).1
    have io := am_trans (am_rev ((rc_add_zero w do').mp ad)) ao
    exact (ro_rise w (roc_nonnegative w ht) ⟨roc_nonnegative w hf,nf⟩ tf).2 io
  have di : Within Q e o d i := ⟨a,ha,an_swap w ad⟩
  obtain ⟨b,old⟩ := bo_exists w src (rc_null am_refl) hd
  obtain ⟨b',kb,_⟩ := am_total w (ad_axis w ku) b
  obtain ⟨Y,cb,_⟩ := am_total w (cd_axis w hc) b'
  obtain ⟨p,q,A,B,l,m,L,hp,hq,pd,qq,ld,hA,hB,left,right,AB,mm,le⟩ :=
    ih d hd ⟨a,ha,na,an_swap w ad⟩ b b' Y (within_trans w di ine) old kb cb
  obtain ⟨v,hv,hit,top⟩ := byi_top w src hk hd hi
  obtain ⟨r,count⟩ := bo_exists w (bsp_rough_data w (ba_ones w) ht nt) (rc_null am_refl) hi
  have hr := (bmo_hits w count).1
  obtain ⟨j,hj,cr⟩ := cd_mul w hc hr
  obtain ⟨V,_,vr⟩ := cd_mul w hv hr
  obtain ⟨U,bV⟩ := plus b' V
  have xU := byi_band w data hn ht nt hh nh (cut t ht nt (bo_inside w)) hd hi di hv top
    old rest count kb ku vr bV
  obtain ⟨T,_,vj⟩ := cd_mul w hv hj
  obtain ⟨s,R,g,z,hs,si,hR,run,br,gg,tz⟩ :=
    byi_extend w data hk hn di near ad ine hq hB right qq ld hv hit
      (sparse i r j hi ⟨f,hf,tf⟩ count cr) vj
  obtain ⟨W,cU,_⟩ := am_total w (cd_axis w hc) U
  have cV := packet_commute w vr cr vj
  obtain ⟨P,pp⟩ := plus p p
  obtain ⟨M,RA⟩ := plus R A
  obtain ⟨Z,MM⟩ := plus M M
  have mg := defect_assoc w AB br (an_swap w RA)
  exact ⟨s,p,R,A,P,M,Z,hs,hp,si,pp,bds_harmonic_add w (within_trans w pd da) pd pp ad,
    hR,hA,run,left,RA,MM,within_trans w (be_mono w hc xU cx cU)
      (bds_harmonic_add w le tz (ag_distrib w bV cb cV cU) (bp_grid w mg mg MM mm gg))⟩

#print axioms byi_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
