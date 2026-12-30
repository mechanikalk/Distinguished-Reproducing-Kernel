import ThermalSharedEntry
import ThermalContactCell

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

/-- In a cell the second label lies in every direction exactly
    when the two original inputs are in contact. Any representative
    of the common row works as the returned label. -/
theorem thermal_label_test (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ret : CommonLabelReturn Q o) :
    ∀ x y b, (L x y b ∧ (∀ k, Contact.A Q k b)) ↔ Q x y ∧ Origin Q b := by
  intro x y b
  have origin := thermal_common_iff (a:=b) ret ee (ra_origin w e)
  have read := ((thermal_contact_cell w ee k' l').2 x y).1
  constructor
  · rintro ⟨label,all⟩
    have blank := origin.mp all
    obtain ⟨a,c,r,pair,opp,shift,inv⟩ := (l' x y b).mp label
    have ro := (ac_recip_zero w inv).mp ((am_is_zero w).mp blank)
    exact ⟨read.mp ((l' _ _ _).mpr ⟨a,c,r,pair,opp,shift,.inl ⟨ro,am_refl⟩⟩),blank⟩
  rintro ⟨contact,blank⟩
  obtain ⟨a,c,r,pair,opp,shift,inv⟩ := (l' x y o).mp (read.mpr contact)
  have ro := (ac_recip_zero w inv).mp am_refl
  exact ⟨(l' _ _ _).mpr ⟨a,c,r,pair,opp,shift,.inl ⟨ro,(am_is_zero w).mp blank⟩⟩,
    origin.mpr blank⟩

/-- The common direction label is visible at the unit diagonal.
    Testing the second label of any cell then recovers Q. -/
theorem thermal_label_readback (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ret : CommonLabelReturn Q o) :
    (∀ b, L e e b ↔ ∀ k, Contact.A Q k b) ∧
    (∀ x y b, L x y b → (Q x y ↔ L e e b)) ∧
    (∀ x y b, L x y b → Q x y → ∀ a, K a b e ∧ L a b e) := by
  have read := thermal_label_test w ee k' l' ret
  have zero {x y b : X} (label : L x y b) (hit : Q x y) : Origin Q b :=
    (am_is_zero w).mpr ((partner_entries w l').2.1 _ _ _ _ label
      (((thermal_contact_cell w ee k' l').2 x y).1.mpr hit))
  have same (b : X) : L e e b ↔ ∀ k, Contact.A Q k b := by
    have outer := thermal_common_iff (a:=b) ret ee (ra_origin w e)
    exact ⟨fun label => outer.mpr (zero label ee),
      fun all => ((read e e b).mpr ⟨ee,outer.mp all⟩).1⟩
  refine ⟨same,fun x y b label => ⟨fun hit => ((read e e b).mpr ⟨ee,zero label hit⟩).1,
    fun diag => ((read x y b).mp ⟨label,(same b).mp diag⟩).1⟩,?_⟩
  intro x y b label hit a
  have unit := ac_unit w (ap_null w (zero label hit) a)
  exact ⟨(k' _ _ _).mpr unit.1,(l' _ _ _).mpr unit.2⟩

#print axioms thermal_label_test
#print axioms thermal_label_readback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
