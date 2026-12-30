import ThermalCurveStep
import ThermalDensityFacts
import ThermalMeanOrderPair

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

/-- The shell of squared radius m is present for every nonnegative
    scalar. No count restriction is needed for a measurement. -/
theorem thermal_curve_at (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nm : ro_real_square Q e o m) (em : IntrinsicSum Q e m h) :
    ∃ x t d c j, ap_value Q e o x x m ∧ ShellRow Q e o K L x h t d c j := by
  obtain ⟨x,hx⟩ := (shell_compact_range w).mpr ⟨m,em,nm⟩
  obtain ⟨a,xx,_⟩ := ap_total w x x
  have ma := (an_group w).cancel em ((shell_equations (m:=o) w xx).1.mp hx) am_refl
  obtain ⟨t,d,c,j,row⟩ := thermal_density_row w kc lp hx
  exact ⟨x,t,d,c,j,ap_compat w xx am_refl am_refl (am_rev ma),row⟩

theorem thermal_curve_radius (w : rw_marked Q e o f M D P)
    (em : IntrinsicSum Q e m h) (hc : am_mul Q e o h c d)
    (cj : IntrinsicSum Q c j d) : am_mul Q e o m c j := by
  obtain ⟨_,mc,_⟩ := am_total w (az_diff_axis w am_unit (ad_axis w hc) em) c
  have ck := ad_right w (an_group w) em am_one_left mc hc
  exact am_move w mc am_refl am_refl ((an_group w).cancel ck cj am_refl)

theorem thermal_curve_strict (w : rw_marked Q e o f M D P)
    (nm : ro_real_square Q e o m) (nn : ro_real_square Q e o n)
    (em : IntrinsicSum Q e m h) (en : IntrinsicSum Q e n H)
    (hh : am_mul Q e o h h c) (HH : am_mul Q e o H H C)
    (mc : am_mul Q e o m c j) (nC : am_mul Q e o n C J)
    (mn : ro_less Q e o m n) : ro_less Q e o j J := by
  have ph := ro_rise w nm (ro_unit w) (an_swap w em)
  have pc := ro_times w ph ph hh
  have rise := thermal_side_rise w ph.1 hh HH ((thermal_translate w em en).mp mn)
  obtain ⟨u,nc,_⟩ := am_total w (ad_axis w nC) c
  have rc := am_star_axis w (ro_self w pc.1)
  have ju := (ro_dilate w pc (aq_comm w mc rc) (aq_comm w nc rc)).mp mn
  obtain ⟨b,pb,cb⟩ := rise
  exact thermal_strict_weak w ju (thermal_le_scale w nn ⟨b,pb.1,cb⟩ nc nC)

/-- Two measured curvatures agree exactly at the same squared radius. -/
theorem thermal_curve_same (w : rw_marked Q e o f M D P)
    (nm : ro_real_square Q e o m) (nn : ro_real_square Q e o n)
    (em : IntrinsicSum Q e m h) (en : IntrinsicSum Q e n H)
    (hh : am_mul Q e o h h c) (HH : am_mul Q e o H H C)
    (mc : am_mul Q e o m c j) (nC : am_mul Q e o n C J) :
    SameRow Q j J ↔ SameRow Q m n := by
  constructor
  · intro eq
    rcases ro_total w (ro_self w nm) (ro_self w nn) with same|lt|gt
    · exact same
    · exact False.elim (ro_strict w (thermal_curve_strict w nm nn em en hh HH mc nC lt) eq)
    exact False.elim (ro_strict w (thermal_curve_strict w nn nm en em HH hh nC mc gt) (am_rev eq))
  intro mn
  have he := (an_group w).single ((ag_rows w am_refl mn am_refl).mp em) en
  exact am_congr w mc nC mn (am_congr w hh HH he he)

#print axioms thermal_curve_at
#print axioms thermal_curve_radius
#print axioms thermal_curve_strict
#print axioms thermal_curve_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
