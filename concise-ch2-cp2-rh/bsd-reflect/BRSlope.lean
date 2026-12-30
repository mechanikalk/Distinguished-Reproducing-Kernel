import BZReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d j n Y : X}

/-- At the abscissa d, the line from the anchor has slope r = Y/(2d).
    Cancelling 2d from the point equation and then cancelling d
    forces 2r² = d. The original line now gives 4r³ = Y. -/
theorem br_slope (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n j)
    (hd : ZRational Q e o d) (nd : ¬ SameRow Q d o)
    (cube : hs_cube Q e o d c) (pt : BJPoint Q e o c d Y) :
    ∃ r h b, ZRational Q e o r ∧ ¬ SameRow Q r o ∧
      am_mul Q e o r r h ∧ am_mul Q e o r h b ∧
      am_mul Q e o h n d ∧ am_mul Q e o b j Y := by
  have hn := zr_whole w (.inl (rc_succ (count_one w) two))
  have rn := ad_axis w nn
  obtain ⟨s,ns,_⟩ := am_total w rn d
  have hs := zr_mul w hn hd ns
  have live := aq_live w ns (ri_two_live w two) nd
  obtain ⟨r,sr⟩ := by_div w (zr_axis w hs) live Y
  have hr := bp_div w hs pt.2.1 live sr
  have ar := zr_axis w hr
  obtain ⟨a,dd,da⟩ := id cube
  obtain ⟨C,nc,_⟩ := am_total w rn c
  have sa := am_compose w ns da nc
  have YY := (bsd_pullback (v:=Y) w cube ((ri_double w two).mp nc)).mp pt.2.2
  obtain ⟨v,rY,_⟩ := am_total w ar Y
  have va := (am_cancel w live (bhc_assoc w sr rY YY) sa).mpr am_refl
  obtain ⟨h,rr,_⟩ := am_total w ar r
  have rs := aq_comm w sr ar
  have sh := aq_comm w (am_compose w rr rs (am_move w rY am_refl am_refl va)) (zr_axis w hs)
  obtain ⟨t,nt,_⟩ := am_total w rn h
  have dt := bhc_assoc w (aq_comm w ns (zr_axis w hd)) nt sh
  have nh := am_move w nt am_refl am_refl ((am_cancel w nd dt dd).mpr am_refl)
  have nr : ¬ SameRow Q r o := fun ro =>
    nd ((am_zero w nh).mpr (.inr ((am_zero w rr).mpr (.inl ro))))
  have ah := am_closed w rr ar
  have hj := aq_comm w (am_compose w nn nh ns) ah
  obtain ⟨b,rh,_⟩ := am_total w ar h
  exact ⟨r,h,b,hr,nr,rr,rh,aq_comm w nh ah,am_compose w rh hj rs⟩

#print axioms br_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
