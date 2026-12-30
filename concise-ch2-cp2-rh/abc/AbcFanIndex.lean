import AbcFirstLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d l b B W j i H : X}

/-- For positive W, the next power of two is twice a power no
    larger than W. At zero the unit power suffices when b fits. -/
theorem abc_fan_index (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hl : rc_count Q e o l)
    (ll : IntrinsicSum Q l l b) (bb : IntrinsicSum Q b b B)
    (hW : rc_count Q e o W) (ji : IntrinsicSum Q j e i)
    (BW : am_mul Q e o B W H) (lt : Smaller Q e o H j)
    (bl : Within Q e o b i ∨ ¬ SameRow Q W o) :
    ∃ t p T, rpow_at Q e o d t p ∧ Smaller Q e o W p ∧
      am_mul Q e o p b T ∧ Within Q e o T i := by
  have he := count_one w
  have hd := rc_succ he two
  rcases hs_row_cases w W o with Wo|nW
  · exact ⟨o,e,b,rpow_null (cd_axis w hd) am_refl am_refl,
      ⟨e,he,am_one_live w,an_swap w ((rc_add_zero w Wo).mpr am_refl)⟩,
      am_one_left,bl.resolve_right (fun miss => miss Wo)⟩
  have ed : Smaller Q e o e d := ⟨e,he,am_one_live w,two⟩
  obtain ⟨s,digits⟩ := abc_digits_exists w hd ed hW nW
  obtain ⟨_,u,p,ds,du,uW,Wp⟩ := abc_digits_range w hd ed digits
  obtain ⟨t,st⟩ := (an_group w).reversible.toProbeSum.total s e
  have dt := rpow_succ ds st du
  have hp := abc_power_count w hd dt
  have hb := count_add w hl hl ll
  have hB := count_add w hb hb bb
  obtain ⟨T,_,bp⟩ := cd_mul w hb hp
  have bd := aq_comm w ((ri_double w two).mpr bb) (cd_axis w hb)
  have Bu := am_compose w bd du bp
  have TH := abc_mul_mono w hB hW (abc_within_self w B) uW Bu BW
  obtain ⟨g,hg,_,Hg⟩ := lt
  exact ⟨t,p,T,dt,Wp,aq_comm w bp (cd_axis w hp),
    within_trans w TH (within_trans w ⟨g,hg,Hg⟩ ⟨e,he,ji⟩)⟩

#print axioms abc_fan_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
