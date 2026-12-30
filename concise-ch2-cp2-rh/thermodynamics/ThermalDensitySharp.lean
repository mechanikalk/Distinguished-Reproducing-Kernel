import ThermalSecantSides
import ThermalDensityBetween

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

/-- Exact separation by finite comparisons. Every competing
    nonnegative value on either side admits a strict witness.
    This includes the origin, where there are no lower shells. -/
theorem thermal_density_sharp (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h t d c j) (hj : am_mul Q e o h j R)
    (na : ro_real_square Q e o a) :
    (ro_less Q e o R a ↔ ∃ H v, ShellSecant Q e o K L Y B h H v ∧ ro_less Q e o v a) ∧
    (ro_less Q e o a R ↔ ∃ H v, ShellSecant Q e o K L Y B H h v ∧ ro_less Q e o a v) ∧
    (SameRow Q a R ↔
      (∀ H v, ShellSecant Q e o K L Y B h H v → ro_less Q e o a v) ∧
      (∀ H v, ShellSecant Q e o K L Y B H h v → ro_less Q e o v a)) := by
  obtain ⟨right,left⟩ := thermal_secant_sides w k' l' two three eu sy rb row hj
  obtain ⟨_,_,_,_,_,_,_,_,other,HJ,_,_,_,up,down⟩ :=
    thermal_density_between w k' l' row hj na
  obtain ⟨outward,inward⟩ := thermal_secant_sides w k' l' two three eu sy rb other HJ
  have high : ro_less Q e o R a ↔
      ∃ H v, ShellSecant Q e o K L Y B h H v ∧ ro_less Q e o v a := by
    constructor
    · intro lt
      obtain ⟨hH,sa⟩ := up lt
      obtain ⟨v,_,sec⟩ := thermal_secant_exists w k' l' two three eu sy rb row other hH
      exact ⟨_,v,sec,ro_trans w (inward _ v sec) sa⟩
    rintro ⟨H,v,sec,va⟩
    exact ro_trans w (right H v sec) va
  have low : ro_less Q e o a R ↔
      ∃ H v, ShellSecant Q e o K L Y B H h v ∧ ro_less Q e o a v := by
    constructor
    · intro lt
      obtain ⟨Hh,as'⟩ := down lt
      obtain ⟨v,_,sec⟩ := thermal_secant_exists w k' l' two three eu sy rb other row Hh
      exact ⟨_,v,sec,ro_trans w as' (outward _ v sec)⟩
    rintro ⟨H,v,sec,av⟩
    exact ro_trans w av (left H v sec)
  refine ⟨high,low,?_,?_⟩
  · intro eq
    exact ⟨fun H v sec => ro_lt_rows w (right H v sec) (am_rev eq) am_refl,
      fun H v sec => ro_lt_rows w (left H v sec) am_refl (am_rev eq)⟩
  rintro ⟨upper,lower⟩
  obtain ⟨q,read⟩ := row.2.1
  obtain ⟨_,_,nr,_⟩ := thermal_density_facts w k' l' row read hj
  rcases ro_total w (ro_self w na) (ro_self w nr) with eq|ar|ra
  · exact eq
  · obtain ⟨H,v,sec,av⟩ := low.mp ar
    exact False.elim (ro_strict w (ro_trans w av (lower H v sec)) am_refl)
  obtain ⟨H,v,sec,va⟩ := high.mp ra
  exact False.elim (ro_strict w (ro_trans w va (upper H v sec)) am_refl)

#print axioms thermal_density_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
