import ThermalCutExampleOrder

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

/-- A concrete hot report passes both tests at every input. -/
theorem thermal_cut_example_window (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u) :
    ChannelWindow Q e o K L r s G W (TotalReport Q e o W u) := by
  intro x y q R S V H t E C J v U N A F I m nx step row ve raw hit af vu
  obtain ⟨eh,vh,rc,sh⟩ := thermal_cut_example_step w k' l' two three nx step row ve
  obtain ⟨⟨k,rk,ki⟩,⟨l,sl,lf⟩⟩ := hit
  have moved : TotalReport Q e o W u C H I F :=
    ⟨⟨k,am_move w rk rc am_refl am_refl,ki⟩,l,am_move w sl sh am_refl am_refl,lf⟩
  obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w k' l' row
  obtain ⟨ef,p,b,z,g,ff,ra,he,hb,za,su⟩ :=
    thermal_cut_example_loss w two three eu sg rw (compact_positive w row.1) hh hc cj raw moved af
  have pf := (ro_pos_iff w).mpr
    ((thermal_translate w ((rc_add_zero w am_refl).mpr am_refl) ef).mpr eh)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pa := (thermal_sign_factor w pr ra).2 (ro_times w pf pf ff)
  obtain ⟨ma,au⟩ := thermal_cut_example_order w two three eh vh he hb pa za su vu
  exact ⟨thermal_weak ma,thermal_weak au⟩

#print axioms thermal_cut_example_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
