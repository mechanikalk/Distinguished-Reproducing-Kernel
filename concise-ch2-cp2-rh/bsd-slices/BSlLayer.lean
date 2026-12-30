import BSlLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f A B h i j t : X}

/-- At depth zero the cut gives the coefficients of the enlarged mask.
    The finite omission theorem restores the original coefficients. -/
theorem bsl_initial (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (fade : BOFades Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) j) :
    BOFades Q e o (BUCoeff Q e o A B h) j := by
  obtain ⟨hh,⟨_,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨g,hg,th⟩ := cd_mul w ht hh
  have law := bu_law w hA hB hg
  have base := bu_data w (bu_law w hA hB hh)
  refine (be_finite w hA hB (be_one w hA hB) two hh bh ht nt th j).mpr
    (bsp_agree w (bsp_rough_data w base ht nt) (bu_data w law) ?_ fade)
  rintro n x y _ _ (⟨bad,xo⟩|⟨clean,nx⟩) ny
  · refine am_trans xo (am_rev ?_)
    refine (hs_row_cases w y o).resolve_right ?_
    intro nz
    exact bad (fun p hp pn pt => nz (bu_omit w law hp (cd_trans w pt ⟨h,hh,th⟩) pn ny))
  exact bu_unique w law (bsp_base w hh ht th clean nx) ny

/-- Delete the multiples at any layer and test any further depth.
    To restore the layer, pass the cut back to the initial coefficients. -/
theorem bsl_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOFades Q e o (BSpRough Q e o t G) j ↔ BOFades Q e o G j := by
  refine ⟨?_,fun fade => bsp_layer w hA hB mask path fade ht nt⟩
  have start := bu_data w (bu_law w hA hB ((bu_mask w hA hB).2 h mask).1)
  refine (path (fun _ H => BOData Q e o H ∧
    ∀ s, BOFades Q e o (BSpRough Q e o t H) s → BOFades Q e o H s)
    (fun _ _ => ⟨start,fun _ => bsl_initial w hA hB mask ht nt⟩) ?_).2 j
  rintro _ _ H ⟨data,prev⟩ _
  refine ⟨bo_repeat_data w data,?_⟩
  intro s small
  have cut := bsp_rough_data w data ht nt
  have before := (bsl_lift w data ht nt).mp small
  obtain ⟨_,walk,_⟩ := id before
  have hs := (bo_layer w (bo_repeat_data w cut) walk).1
  obtain ⟨k,es⟩ := (an_group w).reversible.toProbeSum.total e s
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have deeper := (bsp_split w cut (bo_more (bo_begin am_refl) step) hs es).mpr before
  exact (bsp_split w data (bo_more (bo_begin am_refl) step) hs es).mp (prev k deeper)

#print axioms bsl_initial
#print axioms bsl_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
