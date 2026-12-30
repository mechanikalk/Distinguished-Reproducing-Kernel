import ThermalPairOrder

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

/-- Both second radii are strictly smaller than their matching
    first radii. This holds independently of complementarity. -/
theorem thermal_coupled_size (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (pt : ro_positive Q e o T) (ps : ro_positive Q e o S)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    IntrinsicSum Q m p a ∧ IntrinsicSum Q a b A ∧
      ro_positive Q e o b ∧ ro_less Q e o b a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    outer,im,inner,kp,_,_,ik,jl,bc,_⟩ := pair
  obtain ⟨pj,ji,_⟩ := thermal_outer_mode w two three outer pt
  obtain ⟨pl,lk,_⟩ := thermal_outer_mode w two three inner ps
  have ij := (thermal_geometry_read w outer).2.2.1
  have kl := (thermal_geometry_read w inner).2.2.1
  exact ⟨(ag_rows w im kp am_refl).mp ik,raq_medial w ij kl ik jl bc,
    ro_rise w pj.1 pl jl,thermal_add_lt w ji lk jl ik⟩

/-- For the actual next peak d=(1+m)^3 the direct upper
    reading 2A is below d itself. The count hypothesis is used
    to compare the reciprocal p with the unit. -/
theorem thermal_coupled_jump (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : am_mul Q e o m p e) (ma : IntrinsicSum Q m p a)
    (ab : IntrinsicSum Q a b A) (ba : ro_less Q e o b a)
    (aa : IntrinsicSum Q A A u)
    (em : IntrinsicSum Q e m h) (hh : am_mul Q e o h h c)
    (hc : am_mul Q e o h c d) (dd : am_mul Q e o d d n) :
    ro_less Q e o u d ∧ ro_less Q e o d n := by
  obtain ⟨le,pe,_⟩ := thermal_reciprocal_sum w cm nm mp ma
  have rh := thermal_le_add w (thermal_le_same w am_refl) le two em
  have ah := thermal_le_add w (thermal_le_same w am_refl) pe ma (an_swap w em)
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have ph := ro_rise w (ro_unit w).1 pm em
  have pc := ro_times w ph ph hh
  have pd := ro_times w ph pc hc
  have hh' := ad_axis w hh
  obtain ⟨z,hz⟩ := (an_group w).reversible.toProbeSum.total h h
  have zc := thermal_le_scale w ph.1 rh (aq_comm w (thermal_twice w two hz) hh') hh
  obtain ⟨v,av⟩ := (an_group w).reversible.toProbeSum.total a a
  have ac := thermal_strict_weak w ((thermal_translate w ab av).mp ba)
    (thermal_le_trans w (thermal_le_add w ah ah av hz) zc)
  obtain ⟨t,ct⟩ := (an_group w).reversible.toProbeSum.total c c
  have rc := am_closed w hh hh'
  have td := thermal_le_scale w pc.1 rh (aq_comm w (thermal_twice w two ct) rc) (aq_comm w hc rc)
  have eh : ro_less Q e o e h := ⟨m,pm,em⟩
  have ed := ro_trans w (ro_trans w eh ((ro_dilate w ph (am_one_right w hh') hh).mp eh))
    ((ro_dilate w pc (am_one_right w rc) (aq_comm w hc rc)).mp eh)
  exact ⟨thermal_strict_weak w (thermal_add_lt w ac ac aa ct) td,
    (ro_dilate w pd (am_one_right w (ad_axis w dd)) dd).mp ed⟩

#print axioms thermal_coupled_size
#print axioms thermal_coupled_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
