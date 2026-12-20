import ThermalContactCell
import ThermalLabelsFixed
import RHShellLimit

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

/-- A unit diagonal on each input, or a unit compact diagonal
    on the partner output. Neither test names a blank row. -/
def LabelMate (K L : X → X → X → Prop) (e x t : X) : Prop :=
  (K x x e ∧ K t t e) ∨ ∃ b, L x t b ∧ K b b e

/-- Reading the compact diagonal of the returned partner label
    recovers ordinary contact on all points. -/
theorem thermal_mate_pole (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∃ b, L x t b ∧ K b b e) ↔ Q x t := by
  obtain ⟨unit,contact⟩ := thermal_contact_cell w ee kc lp
  constructor
  · rintro ⟨b,lb,kb⟩
    obtain ⟨a,c,r,pair,opp,shift,inv⟩ := (lp x t b).mp lb
    have ro := (ac_recip_zero w inv).mp ((shell_unit (x:=b) w kc lp).1.mp kb)
    exact (contact x t).1.mp ((lp x t o).mpr
      ⟨a,c,r,pair,opp,shift,.inl ⟨ro,am_refl⟩⟩)
  exact fun xt => ⟨o,(contact x t).1.mpr xt,unit⟩

/-- The first test restores exactly the pair of blank rows. -/
theorem thermal_mate_read (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    LabelMate K L e x t ↔ Q x t ∨ (Origin Q x ∧ Origin Q t) := by
  have blank (a : X) := (shell_unit (x:=a) w kc lp).1.trans (am_is_zero w).symm
  constructor
  · rintro (⟨kx,kt⟩|pole)
    · exact .inr ⟨(blank x).mp kx,(blank t).mp kt⟩
    exact .inl ((thermal_mate_pole w ee kc lp).mp pole)
  rintro (hit|⟨ox,ot⟩)
  · exact .inr ((thermal_mate_pole w ee kc lp).mpr hit)
  exact .inl ⟨(blank x).mpr ox,(blank t).mpr ot⟩

theorem thermal_mate_symm (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xt : LabelMate K L e x t) : LabelMate K L e t x := by
  apply (thermal_mate_read w ee kc lp).mpr
  rcases (thermal_mate_read w ee kc lp).mp xt with hit|⟨ox,ot⟩
  · exact .inl (w.1 x t hit)
  exact .inr ⟨ot,ox⟩

theorem thermal_mate_move (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : SameRow Q x y) (xt : LabelMate K L e x t) : LabelMate K L e y t := by
  apply (thermal_mate_read w ee kc lp).mpr
  rcases (thermal_mate_read w ee kc lp).mp xt with hit|⟨ox,ot⟩
  · exact .inl ((xy t).mp hit)
  exact .inr ⟨fun a ya => ox a ((xy a).mpr ya),ot⟩

#print axioms LabelMate
#print axioms thermal_mate_pole
#print axioms thermal_mate_read
#print axioms thermal_mate_symm
#print axioms thermal_mate_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
