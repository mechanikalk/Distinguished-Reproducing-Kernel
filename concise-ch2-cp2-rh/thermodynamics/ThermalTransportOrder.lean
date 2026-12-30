import ThermalShellIncrements
import ThermalSubdivision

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

/-- The transported upper loss is a positive multiple of the first
    increment plus a nonnegative multiple of the second. The origin
    is allowed as the starting point. -/
theorem thermal_transport_order (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (nj : ro_real_square Q e o j)
    (da : am_mul Q e o d a p) (jb : am_mul Q e o j b q) (pq : IntrinsicSum Q p q s)
    (dx : am_mul Q e o d x u) (jy : am_mul Q e o j y v) (uv : IntrinsicSum Q u v t)
    (ax : ro_less Q e o a x) (by' : ro_less Q e o b y) : ro_less Q e o s t := by
  have pu := (ro_dilate w pd da dx).mp ax
  obtain ⟨h,ph,bh⟩ := by'
  have qv := thermal_le_scale w nj ⟨h,ph.1,bh⟩ jb jy
  obtain ⟨z,uq⟩ := (an_group w).reversible.toProbeSum.total u q
  exact thermal_strict_weak w ((thermal_translate w (an_swap w pq) (an_swap w uq)).mp pu)
    (thermal_le_add w (thermal_le_same w am_refl) qv uq uv)

/-- Moving the amplitude through the interval does not introduce
    a scale choice. Both channels receive the same multiplier. -/
theorem thermal_transport_scale (w : rw_marked Q e o f M D P)
    (da : am_mul Q e o d a p) (jb : am_mul Q e o j b q) (pq : IntrinsicSum Q p q s)
    (ma : am_mul Q e o m a x) (mb : am_mul Q e o m b y) (ms : am_mul Q e o m s t) :
    ∃ u v, am_mul Q e o d x u ∧ am_mul Q e o j y v ∧ IntrinsicSum Q u v t := by
  obtain ⟨u,mp,_⟩ := am_total w (ad_axis w ms) p
  obtain ⟨v,mq,_⟩ := am_total w (ad_axis w ms) q
  exact ⟨u,v,raq_cross w ma da mp,raq_cross w mb jb mq,ag_distrib w pq mp mq ms⟩

theorem thermal_transport_signs (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j) :
    ro_positive Q e o d ∧ ro_real_square Q e o j := by
  obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w k' l' row
  have ph := compact_positive w row.1
  have pc := ro_times w ph ph hh
  obtain ⟨p,ep,np⟩ := (shell_compact_range w).mp ⟨x,row.1⟩
  obtain ⟨i,cp,_⟩ := am_total w (am_closed w hh (ad_axis w hh)) p
  have ci := ag_distrib w ep (am_one_right w (ad_axis w cp)) cp (aq_comm w hc (ad_axis w cp))
  exact ⟨ro_times w ph pc hc,ro_transport w (ro_product w pc.1 np cp) ((an_group w).cancel ci cj am_refl)⟩

#print axioms thermal_transport_order
#print axioms thermal_transport_scale
#print axioms thermal_transport_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
