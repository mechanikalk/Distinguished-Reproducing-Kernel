import ThermalCutFactors
import ThermalRawPolynomial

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

/-- A coarse comparison used only to prove unboundedness.
    Once H≥2, 2N<C≤J and N+3U=J give E<12U. -/
theorem thermal_cut_raw (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    (ss : IntrinsicSum Q s s i) (ii : IntrinsicSum Q i i k)
    (rh : RadialLe Q e o r H) (ph : ro_positive Q e o H)
    (hh : am_mul Q e o H H C) (hc : am_mul Q e o H C E)
    (cj : IntrinsicSum Q C J E) (raw : StepLoss Q e o E C G W U N) :
    ∃ l, am_mul Q e o k U l ∧ ro_less Q e o E l := by
  have pc := ro_times w ph ph hh
  have rc := am_closed w hh (ad_axis w hh)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,cc⟩ := add C C
  have ce := thermal_le_scale w pc.1 rh (aq_comm w (thermal_twice w two cc) rc) (aq_comm w hc rc)
  have le := thermal_le_cancel w cc cj ce
  obtain ⟨p,g,rn,ep,su,ng⟩ := thermal_raw_equations w three eu sg rw cj raw
  obtain ⟨t,nn⟩ := add N N
  have tp := am_congr w (thermal_twice w two nn) rn am_refl am_refl
  have tj := thermal_strict_weak w (ro_lt_rows w (roc_next w (an_swap w ep)) (am_rev tp) am_refl) le
  have lt := (thermal_translate w nn ng).mpr tj
  obtain ⟨a,gg⟩ := add g g
  obtain ⟨l,aa⟩ := add a a
  have ja := (thermal_translate w (an_swap w ng) gg).mp lt
  have ps := ro_rise w (ro_rise w (ro_unit w).1 (ro_unit w) two).1 (ro_unit w) three
  have pi := ro_rise w ps.1 ps ss
  have pk := ro_rise w pi.1 pi ii
  obtain ⟨b,ib,_⟩ := am_total w (am_star_axis w (ro_self w pi.1)) U
  have ia := am_move w ib am_refl am_refl ((an_group w).single (ad_right w (an_group w) ss su su ib) gg)
  obtain ⟨d,kd,_⟩ := am_total w (am_star_axis w (ro_self w pk.1)) U
  have kl := am_move w kd am_refl am_refl ((an_group w).single (ad_right w (an_group w) ii ia ia kd) aa)
  exact ⟨l,kl,thermal_add_lt w (thermal_le_lt w le ja) ja cj aa⟩

#print axioms thermal_cut_raw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
