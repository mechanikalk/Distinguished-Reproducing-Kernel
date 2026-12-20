import ThermalModePrecision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At and beyond the joint cutoff the direct entropy interval
    already fits strictly between zero and one unit of resolution.
    Its upper endpoint is A+H, whereas the cutoff tests 2A+H. -/
theorem thermal_entropy_cold (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (ck : rc_count Q e o k) (pk : ro_positive Q e o k)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o) :
    ∃ d g I c, IntrinsicSum Q b b d ∧ am_mul Q e o m k g ∧ IntrinsicSum Q e g I ∧
      am_mul Q e o I d c ∧ rc_count Q e o c ∧ ro_less Q e o d c ∧
      (∃ a, rc_count Q e o a ∧ ro_less Q e o c a) ∧
      ∀ a, rc_count Q e o a → (SameRow Q c a ∨ ro_less Q e o c a) →
        ∃ T x W p q A G N l u v, am_mul Q e o a T b ∧
          ModeGeometry Q e o K L r s T x W p q A G N ∧
          EntropyBand Q e o A N l u ∧ ro_positive Q e o l ∧
          am_mul Q e o m u v ∧ ro_less Q e o v e := by
  obtain ⟨d,g,I,c,a,bd,mk,eg,ic,cc,dc,ca,lt⟩ := thermal_gain_counts w ck pk cm nm cb nb
  refine ⟨d,g,I,c,bd,mk,eg,ic,cc,dc,⟨a,ca,lt⟩,?_⟩
  intro a' ca' above
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have da : ro_less Q e o d a' := by
    rcases above with same | gt
    · obtain ⟨i,pi,di⟩ := dc
      exact ⟨i,pi,(ag_rows w am_refl am_refl same).mp di⟩
    exact ro_trans w dc gt
  obtain ⟨T,_,_,_,x,W,p,q,A,G,_,N,_,H,F,z,_,_,atb,_,_,_,geo,_,_,_,_,_,en,_,_,_,pA,_,_,
    ra,fh,_,_,_,_,form,_,gain,_⟩ := thermal_mode_record w k' l' two three five ca' cb nb bd da
  obtain ⟨h,_,_,mz,_,_,_,_,_,cut,unit,_⟩ := gain m g I c pm mk eg ic
  obtain ⟨t,R,cell⟩ := thermal_cell_exists w form
  obtain ⟨_,nt,_,er,_⟩ := thermal_cell_read w cell
  have rh := (an_group w).cancel er en am_refl
  obtain ⟨l,al⟩ := (an_group w).reversible.toProbeSum.total A t
  obtain ⟨u,au⟩ := (an_group w).reversible.toProbeSum.total A H
  obtain ⟨v,mv,_⟩ := am_total w (ad_axis w mz) u
  have aa := ad_right w (an_group w) two am_one_left am_one_left ra
  have uz := thermal_regroup w (an_swap w au) aa (an_swap w fh)
  have vh := (ro_dilate w pm mv mz).mp ⟨A,pA,uz⟩
  refine ⟨T,x,W,p,q,A,G,N,l,u,v,atb,geo,
    ⟨t,R,thermal_band_point w cell,al,(ag_rows w am_refl (am_rev rh) am_refl).mp au⟩,
    ro_rise w nt pA (an_swap w al),mv,?_⟩
  rcases above with same | gt
  · obtain ⟨j,pj,vj⟩ := vh
    exact ⟨j,pj,(ag_rows w am_refl am_refl (unit.mpr same)).mp vj⟩
  exact ro_trans w vh (cut.mpr gt)

#print axioms thermal_entropy_cold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
