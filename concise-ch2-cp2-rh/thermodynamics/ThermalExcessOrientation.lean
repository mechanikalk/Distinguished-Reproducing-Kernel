import ThermalExcessEndpoint
import ThermalSpreadBalance
import ThermalMeanOrderPair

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

/-- The peak is a positive count, so the doubled contact
    temperature is no larger than the doubled outer temperature.
    The latter remains strictly below the unit. -/
theorem thermal_excess_order (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : am_mul Q e o m p e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    ∀ t u, IntrinsicSum Q T T t → IntrinsicSum Q S S u →
      ro_positive Q e o u ∧ RadialLe Q e o u t ∧ ro_less Q e o t e := by
  obtain ⟨_,_,_,_,_,_,_,_,tt,ss,uv,um,_,_,_,_,_,_,_,_,_,pu,_⟩ :=
    thermal_spread_balance w two three four mp pair
  obtain ⟨b,cb,be⟩ := (rc_cases cm).resolve_left nm
  have le := thermal_le_scale w pu.1 ⟨b,roc_nonnegative w cb,an_swap w be⟩
    (am_one_right w (ad_axis w um)) um
  intro t u tt' ss'
  have a := (an_group w).single tt tt'
  have b' := (an_group w).single ss ss'
  have cu := ro_pos_transfer w pu b'
  exact ⟨cu,thermal_le_trans w (thermal_le_same w (am_rev b'))
    (thermal_le_trans w le (thermal_le_same w a)),
    u,cu,(ag_rows w a b' am_refl).mp (an_swap w uv)⟩

/-- Test the algebraic endpoints against the order carried by
    every measured peak and contact. Only the cold contact
    orientation survives. No stage at the boundary is assumed. -/
theorem thermal_excess_oriented (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g) :
    ∀ t u, IntrinsicSum Q t u e →
          ((RadialLe Q e o u t ∧ ∃ P' C' h j, am_mul Q e o t u P' ∧ am_mul Q e o c P' C' ∧
            IntrinsicSum Q s C' h ∧ am_mul Q e o g P' j ∧ am_mul Q e o h o j) ↔
           SameRow Q t e ∧ SameRow Q u o) := by
  intro t u tu
  have test := thermal_excess_endpoint w two three four six t u tu
  constructor
  · rintro ⟨ut,solve⟩
    rcases test.mp solve with ⟨to',ue⟩|good
    · have lt := ro_lt_rows w ((ro_pos_iff w).mp (ro_unit w)) (am_rev to') (am_rev ue)
      exact (ro_strict w (thermal_strict_weak w lt ut) am_refl).elim
    exact good
  rintro ⟨te,uo⟩
  have ou : ro_less Q e o u t :=
    ro_lt_rows w ((ro_pos_iff w).mp (ro_unit w)) (am_rev uo) (am_rev te)
  exact ⟨thermal_weak ou,test.mpr (.inr ⟨te,uo⟩)⟩

#print axioms thermal_excess_order
#print axioms thermal_excess_oriented
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
