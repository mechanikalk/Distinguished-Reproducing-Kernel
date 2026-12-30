import BYqPart
import BYqImage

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

/-- Retain one power of q and its magnitude. Every representative of
    that index gives the same divisibility test for the unit. -/
theorem byq_base_single (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (data : BOData Q e o F) (hn : rc_count Q e o n)
    (pow : rpow_at Q e o q i b) (bn : Within Q e o b n)
    (size : BSmSize Q e o F b y) (yy : am_mul Q e o y y v)
    (lv : am_mul Q e o l v a) (na : Within Q e o n a) :
    ∃ H u v a, BYqPart Q e o F (BYqImage Q e o q e) H ∧
      BOScan Q e o H o n u ∧ am_mul Q e o u u v ∧ am_mul Q e o l v a ∧
      Within Q e o n a := by
  have test : BFsTest Q e o (fun j => SameRow Q j b) :=
    ⟨fun j _ _ => hs_row_cases w j b,
      fun _ _ _ _ jk => ⟨am_trans (am_rev jk),am_trans jk⟩⟩
  have keep := bfs_keep w (bmag_size_data w data) test
  obtain ⟨u,scan⟩ := bo_exists w keep (rc_null am_refl) hn
  have yu := bqr_single w keep (bmo_count w hq.1 pow) (bmo_live w hq.2.1 pow) bn
    (.inl ⟨am_refl,size⟩) (fun _ _ _ _ _ ne hit => (hit.resolve_left (fun bad => ne bad.1)).2)
    scan
  refine ⟨_,u,v,a,⟨keep,?_⟩,scan,am_move w yy yu yu am_refl,lv,na⟩
  rintro j x _ _ (⟨jb,jx⟩|⟨_,xo⟩)
  · exact .inr ⟨byq_image_base w hq.1 (rpow_move w pow am_refl am_refl (am_rev jb)),jx⟩
  exact .inl xo

/-- With band factor r, choose l = 4(r + 1). For a large enough
    cutoff n take a power d of two with (r + 1)d² ≤ n ≤ l d².
    The band at d² supplies a power of q below n whose magnitude
    exceeds d. The unit supplies the smaller cutoffs. -/
theorem byq_base (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (data : BOData Q e o F) (unit : F e e)
    (band : BYpBand Q e o q F) :
    ∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧
      ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
        ∃ H u v a, BYqPart Q e o F (BYqImage Q e o q e) H ∧
          BOScan Q e o H o n u ∧ am_mul Q e o u u v ∧ am_mul Q e o l v a ∧
          Within Q e o n a := by
  obtain ⟨r,hr,hit⟩ := band
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨t,two⟩ := plus e e
  have ht := rc_succ (count_one w) two
  have nt := ri_two_live w two
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ne : ¬ SameRow Q t e := fun te => am_one_live w (rc_injective w two (zero e).1 te)
  obtain ⟨g,hg,tt⟩ := cd_mul w ht ht
  have ng := aq_live w tt nt nt
  obtain ⟨c,rc⟩ := plus r e
  have hc := rc_succ hr rc
  have nc := roc_live w hr rc
  obtain ⟨l,hl,gc⟩ := cd_mul w hg hc
  refine ⟨l,hl,aq_live w gc ng nc,?_⟩
  intro n hn nn
  obtain ⟨k,hk,nc'|cn⟩ := rc_distance w hn hc
  · have cl := be_mono w hc (be_pos w hg ng) (am_one_right w (cd_axis w hc))
      (aq_comm w gc (cd_axis w hc))
    exact byq_base_single w hq data hn (rpow_zero (cd_axis w hq.1)) (be_pos w hn nn)
      ⟨count_one w,e,unit,.inl am_refl⟩ am_one_left (am_one_right w (cd_axis w hl))
      (within_trans w ⟨k,hk,nc'⟩ cl)
  obtain ⟨i,d,s,u,h,z,_,hd,nd,dd,cs,un,th,hu,nz⟩ :=
    bgr_scale w ht nt ne hc nc hn ⟨k,hk,cn⟩
  have hs := count_mul w hd hd dd
  obtain ⟨j,b,m,x,pow,_,rs,bm,bx,large⟩ :=
    hit s d s hs (aq_live w dd nd nd) hd dd (bo_inside w)
  have mu := be_mono w hs ⟨e,count_one w,rc⟩ (aq_comm w rs (cd_axis w hs))
    (aq_comm w cs (cd_axis w hs))
  have bn := within_trans w bm (within_trans w mu un)
  obtain ⟨y,hy,sign⟩ : ∃ y, rc_count Q e o y ∧ (SameRow Q x y ∨ IntrinsicSum Q y x o) := by
    rcases data.2.1 b x (bmo_count w hq.1 pow) (bmo_live w hq.2.1 pow) bx with hx|⟨y,hy,yx⟩
    · exact ⟨x,hx,.inl am_refl⟩
    exact ⟨y,hy,.inr yx⟩
  obtain ⟨f₁,hf,dy|yd⟩ := rc_distance w hd hy
  · obtain ⟨v,hv,yy⟩ := cd_mul w hy hy
    obtain ⟨a,_,lv⟩ := cd_mul w hl hv
    have ls := am_compose w gc cs
      (am_move w hu (am_congr w th tt am_refl am_refl) am_refl am_refl)
    have za := be_mono w hl (be_both w hd hy ⟨f₁,hf,dy⟩ dd yy) ls lv
    exact byq_base_single w hq data hn pow bn ⟨hy,x,bx,sign⟩ yy lv (within_trans w nz za)
  exact (large ⟨y,hy,⟨f₁,hf,yd⟩,sign⟩).elim

#print axioms byq_base_single
#print axioms byq_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
