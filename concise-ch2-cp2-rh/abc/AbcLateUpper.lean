import AbcLayerLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a Y r T U A W L : X}

/-- Cancel the first factor a. At the predecessor j of T, a base
    above Y would then force j ≤ Y², although j ≥ r > Y². -/
theorem abc_late_upper (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hr : rc_count Q e o r) (rr : IntrinsicSum Q r r T)
    (YY : am_mul Q e o Y Y U) (Ur : Smaller Q e o U r)
    (aT : rpow_at Q e o a T A) (YT : rpow_at Q e o Y T W)
    (aW : am_mul Q e o a W L) (AL : Within Q e o A L) : Within Q e o a Y := by
  refine (abc_order w ha hY).resolve_right ?_
  intro Ya
  have hU := count_mul w hY hY YY
  have nr : ¬ SameRow Q r o := by
    obtain ⟨g,hg,ng,Ug⟩ := Ur
    exact abc_add_live w hg hU ng (an_swap w Ug)
  obtain ⟨i,hi,ir⟩ := (rc_cases hr).resolve_left nr
  obtain ⟨j,ri⟩ := (an_group w).reversible.toProbeSum.total r i
  have hj := count_add w hr hi ri
  have jT := (rc_add_step w ir ri).mp rr
  have Uj := (abc_order w hj hU).resolve_left (fun jU =>
    read_no_back w Ur (within_trans w (show Within Q e o r j from ⟨i,hi,ri⟩) jU))
  obtain ⟨B,aj,hB,_⟩ := abc_power w ha na hj
  obtain ⟨V,Yj,hV,nV,_⟩ := abc_power w hY nY hj
  have aB := (rpow_step w aj jT).mp aT
  have YV := (rpow_step w Yj jT).mp YT
  have hW := abc_power_count w hY YT
  have BW := (abc_order w hB hW).resolve_right (fun WB =>
    read_no_back w ((abc_dilate w hW hB ha na aW aB).mp WB) AL)
  obtain ⟨R,_,jV⟩ := cd_mul w hj hV
  obtain ⟨S,_,YB⟩ := cd_mul w hY hB
  obtain ⟨H,_,YW⟩ := cd_mul w hY hW
  have RS := abc_layer_growth w ha na hY nY Ya aj Yj jV YB
  have SH := abc_mul_mono w hY hW (abc_within_self w Y) BW YB YW
  have UV := am_compose w YY YV YW
  have HR := (abc_dilate w hU hj hV nV (aq_comm w UV (cd_axis w hV))
    (aq_comm w jV (cd_axis w hV))).mp Uj
  exact read_no_back w HR (within_trans w RS SH)

#print axioms abc_late_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
