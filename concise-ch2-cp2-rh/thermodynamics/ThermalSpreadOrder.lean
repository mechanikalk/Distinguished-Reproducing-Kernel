import ThermalSpreadReport
import ThermalRawPrecedence
import ThermalCoupledOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The second product and the unweighted sum increase strictly
    for independently measured observations at any ordered stages. -/
theorem thermal_spread_order (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {T' S' D' C' V' G' : X}
    (one : SpreadReport Q e o K L r s k i m p T S D C V G)
    (next : SpreadReport Q e o K L r s k j n q T' S' D' C' V' G')
    (ij : ro_less Q e o i j) :
    ro_less Q e o G G' ∧ ro_less Q e o V V' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,first,pair,_⟩ := one
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,last,later,_⟩ := next
  obtain ⟨cm,nm,_,_,_,mp,_⟩ := thermal_observation_read w ee kc lp two three five first
  obtain ⟨cn,_,_,_,_,nq,_⟩ := thermal_observation_read w ee kc lp two three five last
  have mn := (thermal_stage_extension w kc lp first.1 last.1 first.2.1 last.2.1 ij).2.1
  obtain ⟨⟨_,_,tt,ss,tu⟩,_⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨⟨_,_,tt',ss',tu'⟩,_⟩ := thermal_coupled_complement w two nq later
  have gg := (thermal_coupled_order w two three four nine cm cn nm mn mp nq
    tt ss tu tt' ss' tu' pair later).2.1
  obtain ⟨_,_,g,pg,_,vg⟩ := thermal_coupled_change w two three four nine cm cn nm mn mp nq
    tt ss tu tt' ss' tu' pair later
  exact ⟨gg,g,pg,vg⟩

#print axioms thermal_spread_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
