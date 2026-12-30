import ThermalRetainedPeak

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

/-- Contact is exactly unit pairing at the given positive diagonal. -/
theorem thermal_contact_one (w : rw_marked Q e o f M D P) (ee : Q e e) :
    Q x y ↔ ap_value Q e o x y e := by
  refine ⟨?_,fun hit => (ap_contact hit).mpr ee⟩
  intro xy
  obtain ⟨a,hit,_⟩ := ap_total w x y
  have ae := (ac_level w hit.1 am_unit ee).mpr ((ap_contact hit).mp xy)
  exact ap_compat w hit am_refl am_refl ae

/-- The full partner table returns the blank at precisely the contacts.
    No pair inside the open ball can give that reading. All contacts
    have the same compact cell as the unit diagonal. -/
theorem thermal_contact_cell (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    K o o e ∧ ∀ x y, (L x y o ↔ Q x y) ∧
      (Q x y → (¬ (rball Q e o x ∧ rball Q e o y)) ∧ ∀ a, K x y a ↔ K e e a) := by
  refine ⟨(k' _ _ _).mpr (ac_unit w (ap_zero w o)).1,?_⟩
  intro x y
  refine ⟨((l' _ _ _).trans (rball_pole_iff w)).trans (thermal_contact_one w ee).symm,?_⟩
  intro xy
  have hit := (thermal_contact_one w ee).mp xy
  have unit := ap_scalar w (e:=e) am_unit
  refine ⟨fun pair => rball_avoid w pair.1 pair.2 hit,?_⟩
  intro a
  refine (k' _ _ _).trans (Iff.trans ?_ (k' _ _ _).symm)
  constructor
  · rintro ⟨z,xz,shift⟩
    exact ⟨z,ap_compat w unit am_refl am_refl (ap_unique w hit xz),shift⟩
  rintro ⟨z,ez,shift⟩
  exact ⟨z,ap_compat w hit am_refl am_refl (ap_unique w unit ez),shift⟩

#print axioms thermal_contact_one
#print axioms thermal_contact_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
