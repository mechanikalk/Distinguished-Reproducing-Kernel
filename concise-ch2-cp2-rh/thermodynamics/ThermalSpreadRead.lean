import ThermalSpreadFixed
import ThermalSpreadBalance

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

/-- No weight is chosen at the outset. The first spreads reproduce
    the unit on the radii and give the same energy as every other
    such pair of weights. They recover a constant with the second
    form product at every observation. -/
theorem thermal_spread_read (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c)
    (reading : SpreadReport Q e o K L r s k i m p T S D C V G) :
    ∃ u v E h, IntrinsicSum Q T T v ∧ IntrinsicSum Q S S u ∧
      ro_positive Q e o u ∧ ro_positive Q e o v ∧ IntrinsicSum Q u v e ∧
      am_mul Q e o u m v ∧ am_mul Q e o v p u ∧
      SpreadMix Q e o u v m p e ∧ IntrinsicSum Q D C V ∧ SpreadMix Q e o u v D C E ∧
      am_mul Q e o r E h ∧ IntrinsicSum Q h G c ∧
      ∀ a b, IntrinsicSum Q a b e →
        (SpreadMix Q e o a b m p e ↔
          (SameRow Q m p ∧ Aligned Q e a) ∨ (SameRow Q a u ∧ SameRow Q b v)) ∧
        (SpreadMix Q e o a b m p e → ∀ Y, SpreadMix Q e o a b D C Y ↔ SameRow Q Y E) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,obs,pair,outer,inner⟩ := reading
  obtain ⟨_,_,_,_,_,mp,_⟩ := thermal_observation_read w ee kc lp two three five obs
  obtain ⟨u,v,_,_,g,j,E,h,tt,ss,uv,um,vp,sum,hot,cold,ud,vc,gj,re,hg,pu,pv⟩ :=
    thermal_spread_balance w two three four mp pair
  have dd := thermal_spread_energy_same w two three hot outer am_refl
  have cc := thermal_spread_energy_same w two three cold inner am_refl
  have mix : SpreadMix Q e o u v D C E := ⟨g,j,am_move w ud am_refl dd am_refl,
    am_move w vc am_refl cc am_refl,gj⟩
  exact ⟨u,v,E,h,tt,ss,pu,pv,uv,um,vp,⟨v,u,um,vp,an_swap w uv⟩,
    (ag_rows w dd cc am_refl).mp sum,mix,(ri_double w two).mpr re,hg,
    thermal_spread_fixed w uv um vp (thermal_spread_energy_same w two three outer inner) mix⟩

#print axioms thermal_spread_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
