import ThermalCutPower
import ThermalCutRaw
import ThermalLeastUpper
import ThermalThreshold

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

/-- Strictly above the cutoff the lower comparison alone suffices.
    Every positive scalar is exceeded by an actual emitted loss,
    even if composition has not been tested. -/
theorem thermal_cut_unbounded (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bn : IntrinsicSum Q b b n) (an : ro_less Q e o a n)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    (cover : ChannelCoverage Q e o K L a b T)
    (win : ChannelWindow Q e o K L a b G W T)
    (m : X) (pm : ro_positive Q e o m) :
    ∃ A, EmittedLoss Q e o K L a b T A ∧ ro_less Q e o m A := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,ss⟩ := add s s
  obtain ⟨k,ii⟩ := add i i
  have ps := ro_rise w (ro_rise w (ro_unit w).1 (ro_unit w) two).1 (ro_unit w) three
  have pi := ro_rise w ps.1 ps ss
  have pk := ro_rise w pi.1 pi ii
  obtain ⟨t,km,_⟩ := am_total w (am_star_axis w (ro_self w pk.1)) m
  have pt := ro_times w pk pm km
  obtain ⟨l,tt,_⟩ := am_total w (am_star_axis w (ro_self w pt.1)) t
  obtain ⟨z,x,d,_,_,_,_,_,_,kz,kd,_,ld,ed,_⟩ := thermal_far w k' l' ca cb (ro_unit w) (ro_times w pt pt tt)
  obtain ⟨y,q,R,S,V,step⟩ := thermal_step_exists w k' l' ca cb x
  have tr := thermal_cut_power w k' bn an kd ed step pt tt ld
  obtain ⟨I,F,hit⟩ := cover R S ⟨x,y,q,V,step⟩
  obtain ⟨A,fa⟩ := (an_group w).reversible.onto F I
  have af := an_swap w fa
  refine ⟨A,⟨z,x,y,q,R,S,V,I,F,kz,step,hit,af⟩,?_⟩
  have copy := step
  obtain ⟨h,_,_,_,_,H,t',E,C,J,p,_,v,rx,row,px,_,_,hb,_,_,_,_,pa,ve,_,_⟩ := copy
  obtain ⟨a',xx,_⟩ := ap_total w x x
  obtain ⟨b',eb,nz,_⟩ := thermal_output w k' kz xx
  have pr := ro_rise w nz (ro_unit w) (an_swap w eb)
  have nx : ¬ SameRow Q x o := fun xo => pr.2 ((ah_anisotropic w xx).mpr xo)
  have ea := (shell_equations (m:=o) w xx).1.mp rx.1
  have rh := thermal_le_add w (thermal_le_same w am_refl) ⟨b',nz,eb⟩ two ea
  have rH := thermal_le_trans w rh (thermal_power_base_le w ⟨a',pr,ea⟩ hb nb)
  obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w k' l' row
  obtain ⟨_,U,N,_,raw,_⟩ := thermal_raw_shell w k' l' two three eu sg rw row
  obtain ⟨L',ku,el⟩ := thermal_cut_raw w two three eu sg rw ss ii rH
    (compact_positive w row.1) hh hc cj raw
  obtain ⟨g,vu,_⟩ := am_total w (ad_axis w ve) U
  have ga := (win x y q R S V H t' E C J v U N A F I g nx step row ve raw hit af vu).1
  have pv := rpow_positive w ((thermal_amplitude w k' rx.2.2.1).2 p px).1 pa
  obtain ⟨j,vl,_⟩ := am_total w (ad_axis w ve) L'
  have tj := ro_trans w tr ((ro_dilate w pv ve vl).mp el)
  exact thermal_strict_weak w ((ro_dilate w pk km (raq_cross w vu ku vl)).mpr tj) ga

#print axioms thermal_cut_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
