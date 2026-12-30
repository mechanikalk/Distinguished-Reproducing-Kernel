import ThermalCutExampleWindow
import ThermalCutFinite
import ThermalCutUnbounded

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

/-- At (3,1) a total is realized. At (2,1) and (2,3) none
    is possible. At (2,3) a concrete report passes the tests
    at every input and has arbitrarily large emitted differences. -/
theorem thermal_cut_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u) :
    (∃ Z, ShellTotal Q e o K L s e G W Z) ∧
    (∀ Z, ¬ ShellTotal Q e o K L r e G W Z) ∧
    (∀ Z, ¬ ShellTotal Q e o K L r s G W Z) ∧
    ChannelCoverage Q e o K L r s (TotalReport Q e o W u) ∧
    ChannelComposition Q e o K L r s (TotalReport Q e o W u) ∧
    ChannelWindow Q e o K L r s G W (TotalReport Q e o W u) ∧
    (∀ m, ro_positive Q e o m →
      ∃ A, EmittedLoss Q e o K L r s (TotalReport Q e o W u) A ∧ ro_less Q e o m A) ∧
    ∃ d B C A h, K o o e ∧ K e e d ∧ ro_positive Q e o A ∧
      ShellLossAt Q e o K L r s (TotalReport Q e o W u) e B ∧
      ShellLossAt Q e o K L r s (TotalReport Q e o W u) d C ∧
      IntrinsicSum Q B A h ∧ ro_less Q e o h C := by
  have one := count_one w
  have cr := rc_succ one two
  have cs := rc_succ cr three
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨_,_,Z,_,_,identify⟩ := thermal_cut_finite w k' l' cs one (am_one_live w) two
    (roc_next w three) two three eu sg rw
  obtain ⟨n,ss⟩ := (an_group w).reversible.toProbeSum.total s s
  have rn := ro_trans w (roc_next w three) (show ro_less Q e o s n from ⟨s,ps,ss⟩)
  have cover : ChannelCoverage Q e o K L r s (TotalReport Q e o W u) :=
    thermal_report_cover w r s W u
  have law : ChannelComposition Q e o K L r s (TotalReport Q e o W u) :=
    thermal_report_composes w (Y:=W) (B:=u) (fun _ _ _ _ _ hit => hit)
  have win := thermal_cut_example_window w k' l' two three eu sg rw
  obtain ⟨A,pa,jump,_⟩ := thermal_cut_descent w k' l' cr cs pr.2 ps.2 ss (.inr rn)
    two three eu sg rw cover law win
  have oo := (k' o o e).mpr (ac_unit w (ap_zero w o)).1
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 e
  obtain ⟨B,first⟩ := thermal_cut_read w k' l' cr cs cover e
  obtain ⟨C,last⟩ := thermal_cut_read w k' l' cr cs cover d
  obtain ⟨h,ba⟩ := (an_group w).reversible.toProbeSum.total B A
  exact ⟨⟨Z,(identify Z).mpr am_refl⟩,
    thermal_cut_exclude w k' l' cr one pr.2 (am_one_live w) two (.inl am_refl) two three eu sg rw,
    thermal_cut_exclude w k' l' cr cs pr.2 ps.2 ss (.inr rn) two three eu sg rw,
    cover,law,win,thermal_cut_unbounded w k' l' cr cs ps.2 ss rn two three eu sg rw cover win,
    d,B,C,A,h,oo,kd,pa,first,last,ba,jump o e d B C h oo kd first last ba⟩

#print axioms thermal_cut_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
