import ThermalPeakModes
import ThermalRetentionAdd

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

/-- For a given positive number of retained evaluations the radius
    conclusion holds for every collection and every peak name. -/
theorem thermal_retained_count (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {V' : X → Prop} (nz : ¬ SameRow Q n o)
    (run : RetentionAfter Q e o K L (SameRow Q o) n V')
    (peak : RadiusPeak Q e o V' x m) :
    rc_count Q e o m ∧ ¬ SameRow Q m o ∧ RadialLe Q e o n m := by
  obtain ⟨U',y,t,act,top,ct,nt,le⟩ :=
    thermal_retention_radius w k' l' (thermal_retention_count run) nz
  have agree := thermal_retention_unique w run _ _ act am_refl
  have mt := top.2.2 x m ((agree x).mp peak.1) peak.2.1
  obtain ⟨g,ng,tg⟩ := peak.2.2 y t ((agree y).mpr top.1) top.2.1
  have tm := (rc_add_zero w (thermal_gap_vanishes w tg ng mt am_refl)).mp tg
  exact ⟨count_move w ct tm,fun mz => nt (am_trans tm mz),
    thermal_le_trans w le (thermal_le_same w tm)⟩

/-- The precision test at a given radius is exactly comparison with
    its form diagonal. The definition of a greatest ratio contains
    neither the half ratio nor the spread. -/
theorem thermal_peak_spread (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (best : PeakRatio Q e o K L r s m T)
    (tt : IntrinsicSum Q T T u) (ut : IntrinsicSum Q u t e)
    (gt : am_mul Q e o g t v) (mh : IntrinsicSum Q m e h) :
    ro_less Q e o v e ↔ ro_less Q e o g h := by
  obtain ⟨_,_,S,_,_,_,_,_,_,_,_,_,me,_,_,_,_,_,_,_,_,_,ss,sz,hz,pz,_,_,only,_⟩ :=
    thermal_peak_modes w k' l' two three five cm nm
  have ts := only _ best
  have uy := (an_group w).single ((ag_rows w ts ts am_refl).mp tt) ss
  have tz := (an_group w).cancel ((ag_rows w uy am_refl am_refl).mp ut) sz am_refl
  have he := am_move w hz ((an_group w).single me mh) (am_rev tz) am_refl
  have pt := ro_pos_transfer w pz (am_rev tz)
  exact (ro_dilate w pt (aq_comm w gt (ad_axis w (am_reverse w he)))
    (am_reverse w he)).symm

#print axioms thermal_retained_count
#print axioms thermal_peak_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
