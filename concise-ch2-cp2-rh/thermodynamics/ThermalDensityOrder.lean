import ThermalDensityFacts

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

/-- Equal form diagonals yield the same spread, powers,
    curvature reading and density, including at the origin. -/
theorem thermal_density_same (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (one : ShellRow Q e o K L x h t d c j) (other : ShellRow Q e o K L y H T E C J)
    (eq : SameRow Q h H) :
    SameRow Q t T ∧ SameRow Q d E ∧ SameRow Q c C ∧ SameRow Q j J ∧
      ∀ R S, am_mul Q e o h j R → am_mul Q e o H J S → SameRow Q R S := by
  obtain ⟨ht,hh,hc,cj⟩ := thermal_coefficients w k' l' one
  obtain ⟨HT,HH,HC,CJ⟩ := thermal_coefficients w k' l' other
  have tt := (am_cancel w (compact_positive w one.1).2 ht
    (am_move w HT (am_rev eq) am_refl am_refl)).mpr am_refl
  have cc := am_congr w hh HH eq eq
  have de := am_congr w hc HC eq cc
  have jj := (an_group w).cancel cj ((ag_rows w cc am_refl de).mpr CJ) am_refl
  exact ⟨tt,de,cc,jj,fun _ _ hj HJ => am_congr w hj HJ eq jj⟩

/-- A fourth power comparison of positive form diagonals reflects
    and preserves strict order. The cubic order follows as well. -/
theorem thermal_fourth_order (w : rw_marked Q e o f M D P)
    (ph : ro_positive Q e o h) (pH : ro_positive Q e o H)
    (hh : am_mul Q e o h h c) (HH : am_mul Q e o H H C)
    (hc : am_mul Q e o h c d) (HC : am_mul Q e o H C E)
    (cc : am_mul Q e o c c v) (CC : am_mul Q e o C C z)
    (vz : ro_less Q e o v z) : ro_less Q e o h H ∧ ro_less Q e o d E := by
  rcases ro_total w (ro_self w ph.1) (ro_self w pH.1) with eq|lt|gt
  · have same := am_congr w hh HH eq eq
    exact False.elim (ro_strict w vz (am_congr w cc CC same same))
  · exact ⟨lt,thermal_positive_product_lt w ph (ro_times w ph ph hh)
      lt (thermal_positive_product_lt w ph ph lt lt hh HH) hc HC⟩
  have down := thermal_positive_product_lt w pH pH gt gt HH hh
  have pC := ro_times w pH pH HH
  exact False.elim (ro_reverse w vz (thermal_positive_product_lt w pC pC down down CC cc))

/-- Every compact diagonal is at least one. -/
theorem thermal_density_unit (w : rw_marked Q e o f M D P)
    (hx : hs_pair Q e o true e x e x h) (hh : am_mul Q e o h h c)
    (hc : am_mul Q e o h c d) : RadialLe Q e o e d := by
  obtain ⟨i,ei,ni⟩ := (shell_compact_range w).mp ⟨x,hx⟩
  have eh : RadialLe Q e o e h := ⟨i,ni,ei⟩
  have ph := compact_positive w hx
  have le := thermal_le_scale w ph.1 eh (am_one_right w (ad_axis w hh)) hh
  exact thermal_le_trans w eh (thermal_le_scale w ph.1
    (thermal_le_trans w eh le) (am_one_right w (ad_axis w hh)) hc)

#print axioms thermal_density_same
#print axioms thermal_fourth_order
#print axioms thermal_density_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
