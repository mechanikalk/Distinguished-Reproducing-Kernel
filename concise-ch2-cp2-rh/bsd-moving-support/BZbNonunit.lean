import BZbBand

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- The room in the original prime grid supplies the margin for the
    entire column. The bound is simultaneous in every exponent. -/
theorem bzb_rate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (nh : ¬ SameRow Q h o) (hr : rc_count Q e o r) :
    BVOutside Q e o (fun p => BBRate Q e o p r G) := by
  have src := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨s,ri⟩ := (an_group w).reversible.toProbeSum.total r i
  have hs := count_add w hr (bo_layer w src path).1 ri
  obtain ⟨d,q,hd,_,dq,save⟩ := bcv_saving w hA hB mask nh
  have room := bcv_room w src hd dq save hs
  refine bv_map (bv_join w (bv_keep hh nh) room) ?_
  rintro p hp ⟨keep,b,u,hb,be,us,bound⟩
  have sp : Within Q e o s p := ⟨u,rc_succ hb be,an_swap w us⟩
  refine bb_rate w src (bu_start am_refl am_refl) hp hr path ri
    (bb_base_rate w hA hB hh hp keep hs sp ?_)
  intro v t pv vs
  have vu := within_trans w (bk_upper w (bound v pv)) ⟨e,count_one w,be⟩
  exact bds_harmonic_add w vu (bo_inside w) vs us

/-- The entire nonunit conjunction previously obtained from a positive
    independent depth holds on every actual row. -/
theorem bzb_growth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o) :
    BBGrowth Q e o G := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have fac := bb_factor w hA hB hh path
  intro r hr nr
  obtain ⟨g,hg,ng,good⟩ := bzb_rate w hA hB mask path nh hr
  refine ⟨g,hg,ng,?_⟩
  intro n x hn nn avoid nx
  refine ⟨fun _ _ _ _ hp pg pn by' rx => bb_lower_step w data fac hr good hp pg hn nn avoid pn nx by' rx,?_⟩
  intro ne
  obtain ⟨hx,rx⟩ := bb_lower w data unit fac hr nr good hn nn ne avoid nx
  refine ⟨hx,rx,?_⟩
  intro a u s z v t ha an' total scan index us vr
  obtain ⟨b,sx⟩ := (an_group w).reversible.toProbeSum.total s x
  have cut := bl_cut w data unit (bl_data w data) (bl_reproduce w data unit)
    hn nn ne ha an' nx total scan index sx
  obtain ⟨d,hd,rd⟩ := rx
  exact ⟨d,hd,defect_assoc w vr rd (defect_assoc w us sx cut)⟩

/-- Establish the two simultaneous bounds without any rank test. -/
theorem bzb_nonunit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o) :
    BBGrowth Q e o G ∧ BBNegligible Q e o G ∧ BCrSmall Q e o G := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have fac := bb_factor w hA hB hh path
  obtain ⟨c,hc,nc,first⟩ := bb_initial w hA hB hh
  obtain ⟨b,hb,nb,each⟩ := bb_bound w src (bu_start am_refl am_refl) hc nc first path
  obtain ⟨k,hk,bound⟩ := bb_global w data fac hb nb each
  exact ⟨bzb_growth w hA hB mask path nh,bb_negligible w data hk bound,
    bcv_first w hA hB mask nh path⟩

#print axioms bzb_rate
#print axioms bzb_growth
#print axioms bzb_nonunit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
