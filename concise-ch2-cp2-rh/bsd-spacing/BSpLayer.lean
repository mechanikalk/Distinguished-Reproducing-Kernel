import BSpLift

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem bsp_index (w : rw_marked Q e o f M D P)
    (path : BORepeat Q e o F i G) (ij : SameRow Q i j) : BORepeat Q e o F j G :=
  bo_last path (fun a H => SameRow Q a j → BORepeat Q e o F j H)
    (fun _ ao aj => bo_begin (am_trans (am_rev aj) ao))
    (fun _ _ _ old ab bj => bo_more old ((ag_rows w am_refl am_refl bj).mp ab)) ij

theorem bsp_join (w : rw_marked Q e o f M D P)
    (old : BORepeat Q e o F i G) (path : BORepeat Q e o G j H)
    (ij : IntrinsicSum Q i j k) : BORepeat Q e o F k H := by
  refine path (fun b U => ∀ c, IntrinsicSum Q i b c → BORepeat Q e o F c U)
    (fun _ bo _ ib => bsp_index w old ((rc_add_zero w bo).mp ib)) ?_ k ij
  intro a b U prev ab c ib
  obtain ⟨d,ia⟩ := (an_group w).reversible.toProbeSum.total i a
  exact bo_more (prev d ia) ((rc_add_step w ab ia).mp ib)

theorem bsp_split (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (old : BORepeat Q e o F i G)
    (hj : rc_count Q e o j) (ij : IntrinsicSum Q i j k) :
    BOFades Q e o F k ↔ BOFades Q e o G j := by
  obtain ⟨H,path⟩ := bo_supply (F := G) hj
  constructor
  · intro fade
    exact ⟨H,path,(bo_replace w src src (fun n _ _ hn nn =>
      src.2.2 n n _ _ hn nn am_refl) (bsp_join w old path ij) am_refl).mp fade⟩
  rintro ⟨U,more,thin⟩
  exact ⟨U,bsp_join w old more ij,thin⟩

/-- The enlarged mask removes exactly the multiples at depth zero. -/
theorem bsp_base (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (ht : rc_count Q e o t) (th : am_mul Q e o t h g)
    (avoid : BSpAvoid Q e o t n) (read : BUCoeff Q e o A B h n x) :
    BUCoeff Q e o A B g n x := by
  refine read (fun i y => BSpAvoid Q e o t i → BUCoeff Q e o A B g i y)
    (fun _ _ ie ye _ => bu_start ie ye) ?_ avoid
  intro p k d m i u v y block loc ih uv clean
  obtain ⟨hd,_,_,_,_,pd,_⟩ := bx_block_info w block
  obtain ⟨hp,_,_,hm,_,dm⟩ := id block
  have mi : CountDvd Q e o m i := ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
  refine bu_push block ?_ (ih (fun q hq qm => clean q hq (cd_trans w qm mi))) uv
  rcases loc with ⟨ph,uo⟩|⟨keep,val⟩
  · exact .inl ⟨cd_trans w ph ⟨t,ht,aq_comm w th (cd_axis w hh)⟩,uo⟩
  have miss := clean p hp (cd_trans w pd ⟨m,hm,dm⟩)
  exact .inr ⟨fun pg => keep ((count_euclid w hp ht hh th pg).resolve_left miss),val⟩

theorem bsp_initial (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOFades Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) j := by
  obtain ⟨hh,⟨_,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨g,hg,th⟩ := cd_mul w ht hh
  have law := bu_law w hA hB hg
  have base := bu_data w (bu_law w hA hB hh)
  refine bsp_agree w (bu_data w law) (bsp_rough_data w base ht nt) ?_
    ((be_finite w hA hB (be_one w hA hB) two hh bh ht nt th j).mp fade)
  rintro n x y _ _ nx (⟨bad,yo⟩|⟨clean,ny⟩)
  · refine am_trans ?_ (am_rev yo)
    refine (hs_row_cases w x o).resolve_right ?_
    intro nz
    exact bad (fun p hp pn pt => nz (bu_omit w law hp (cd_trans w pt ⟨h,hh,th⟩) pn nx))
  exact bu_unique w law nx (bsp_base w hh ht th clean ny)

/-- First pass to any earlier layer. Then delete all inputs meeting
    any prescribed finite set of prime directions in that layer. -/
theorem bsp_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (fade : BOFades Q e o G j) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOFades Q e o (BSpRough Q e o t G) j := by
  have start := bu_data w (bu_law w hA hB ((bu_mask w hA hB).2 h mask).1)
  refine (path (fun _ H => BOData Q e o H ∧
    ∀ j t, BOFades Q e o H j → rc_count Q e o t → ¬ SameRow Q t o →
      BOFades Q e o (BSpRough Q e o t H) j)
    (fun _ _ => ⟨start,fun _ _ => bsp_initial w hA hB mask⟩) ?_).2 j t fade ht nt
  rintro _ _ H ⟨data,prev⟩ _
  refine ⟨bo_repeat_data w data,?_⟩
  intro s b small hb nb
  obtain ⟨U,walk,_⟩ := id small
  have hs := (bo_layer w (bo_repeat_data w data) walk).1
  obtain ⟨k,es⟩ := (an_group w).reversible.toProbeSum.total e s
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have before := (bsp_split w data (bo_more (bo_begin am_refl) step) hs es).mpr small
  refine bsp_lift w data hb nb ?_
  intro u hu nu
  exact (bsp_split w (bsp_rough_data w data hu nu)
    (bo_more (bo_begin am_refl) step) hs es).mp (prev k u before hu nu)

#print axioms bsp_index
#print axioms bsp_join
#print axioms bsp_split
#print axioms bsp_base
#print axioms bsp_initial
#print axioms bsp_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
