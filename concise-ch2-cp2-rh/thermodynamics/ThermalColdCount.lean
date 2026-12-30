import ThermalRepeatedBand
import ThermalMeanOrderPair
import ThermalCold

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

/-- A power above two has quadrance whose double exceeds the unit.
    Read the same power as a product of the original cells. -/
theorem thermal_power_to_count (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q r) (two : IntrinsicSum Q e e t)
    (pow : rpow_at Q e o h k H) (th : ro_less Q e o t H) :
    ∃ n b, rc_count Q e o n ∧ am_mul Q e o n q b ∧ ro_less Q e o e b := by
  obtain ⟨_,u,_,ku,band⟩ := thermal_repeated_band w cell pow
  obtain ⟨a,b,last,au,_⟩ := thermal_band_edges w band
  obtain ⟨ph,_,_,eb,ha,_⟩ := thermal_cell_read w last
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,aa⟩ := add a a
  obtain ⟨j,bb⟩ := add b b
  obtain ⟨v,hi,_⟩ := am_total w (ad_axis w ha) i
  have hj := am_move w hi am_refl am_refl ((an_group w).single (ag_distrib w aa ha ha hi) bb)
  have eb' := (thermal_translate w two eb).mpr th
  have hj' := (thermal_translate w (an_swap w eb) bb).mp eb'
  have ei := (ro_dilate w ph (am_one_right w (ad_axis w ha)) hj).mpr hj'
  obtain ⟨g,kk⟩ := add k k
  have ck := rpow_count pow
  have cg := count_add w ck ck kk
  obtain ⟨z,gr,_⟩ := am_total w (am_star_axis w (rc_self w cg)) r
  have uu := ad_right w (an_group w) kk ku ku gr
  exact thermal_quadrance_step w cell cg gr
    (thermal_strict_weak w ei (thermal_le_add w au au aa uu))

/-- Conversely, a count multiple of the quadrance above the unit
    forces the corresponding power of the diagonal above two. -/
theorem thermal_count_to_power (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q r) (two : IntrinsicSum Q e e t)
    (pow : rpow_at Q e o h k H) (kq : am_mul Q e o k q a)
    (ea : ro_less Q e o e a) : ro_less Q e o t H := by
  obtain ⟨_,_,kl,_,band⟩ := thermal_repeated_band w cell pow
  obtain ⟨_,_,last,_,le⟩ := thermal_band_edges w band
  have er := thermal_strict_weak w
    (ro_lt_rows w ea am_refl (am_congr w kq kl am_refl am_refl)) le
  exact (thermal_translate w two (thermal_cell_read w last).2.2.2.1).mp er

/-- Suppression of the point response is equivalent to detection of
    its compact quadrance at some recovered count. -/
theorem thermal_cold_count (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e t) (read : hs_read Q e o true e x e o q v) :
    ColdVanishes Q e o K x ↔ ∃ n b, rc_count Q e o n ∧
      am_mul Q e o n q b ∧ ro_less Q e o e b := by
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨h,hx,c,hh,hc⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
  obtain ⟨r,xx,_⟩ := ap_total w x x
  have cell : RadialCell Q e o h q r := ⟨x,v,hx,xx,read⟩
  have rh := ad_axis w hh
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total t e
  have hp := rpow_one w rh
  have hd := rpow_add w hp (rpow_add w hp hp two hh) (an_swap w three) hc
  refine (thermal_cold_iff w k' kd two).trans ⟨?_,?_⟩
  · rintro ⟨k,H,dk,th⟩
    obtain ⟨i,sk,_⟩ := am_total w (am_star_axis w (rc_self w (rpow_count hd))) k
    exact thermal_power_to_count w cell two (thermal_iterate w hd dk sk) th
  rintro ⟨n,b,cn,nb,eb⟩
  obtain ⟨H,ah,hn,_⟩ := rpow_total w rh cn
  have th := thermal_count_to_power w cell two hn nb eb
  have ph := rpow_positive w (compact_positive w hx) hn
  have eh := ro_trans w (roc_next w two) th
  obtain ⟨j,jj,_⟩ := am_total w ah H
  obtain ⟨z,hj,_⟩ := am_total w ah j
  have hj' := (ro_dilate w ph (am_one_right w ah) jj).mp eh
  have jz := (ro_dilate w ph jj hj).mp hj'
  exact ⟨n,z,(rpow_product w hc hn ((rpow_product w hh hn hn).mpr jj)).mpr hj,
    ro_trans w th (ro_trans w hj' jz)⟩

#print axioms thermal_power_to_count
#print axioms thermal_count_to_power
#print axioms thermal_cold_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
