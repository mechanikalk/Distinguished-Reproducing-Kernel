import ThermalCoupledModes
import ThermalRatioExchange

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

/-- Identify the changes on the actual measured maxima. This proof
    uses the order of their radii and the two complementary sums. -/
theorem thermal_coupled_ratios (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    {T' S' t' u' F' G' a' b' A' N' U' V' : X}
    (mn : ro_less Q e o m n)
    (tt : IntrinsicSum Q T T t) (ss : IntrinsicSum Q S S u) (tu : IntrinsicSum Q t u e)
    (tt' : IntrinsicSum Q T' T' t') (ss' : IntrinsicSum Q S' S' u') (tu' : IntrinsicSum Q t' u' e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V)
    (later : CoupledModes Q e o K L r s n v T' S' F' G' a' b' A' N' U' V') :
    ∃ h, ro_positive Q e o h ∧ IntrinsicSum Q T h T' ∧ IntrinsicSum Q S' h S := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,im,_⟩ := pair
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last,jn,_⟩ := later
  have lt := (thermal_mode_radius_order w two first last).1.mp
    (ro_lt_rows w mn (am_rev im) (am_rev jn))
  obtain ⟨h,ph,th⟩ := lt
  exact ⟨h,ph,th,thermal_ratio_exchange w two ss' tt' (an_swap w tu')
    ss tt (an_swap w tu) th⟩

#print axioms thermal_coupled_ratios
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
