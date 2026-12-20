import ThermalReturnLocal
import ThermalReturnScale
import ThermalPassPeriod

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

/-- On returning collections all diagonals are again in the
    collection. The energy scale of each of them also lies below
    the squared radius of some actual member. -/
theorem thermal_return_range (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e)
    {R' : X → Prop} (loop : PairPass Q e o K L R' R')
    (hx : R' x) (read : DiagonalEnergy Q e o K L r s x m p T S E) :
    ∃ l y, ro_less Q e o m l ∧ InsideRadii Q e o R' l ∧ ro_positive Q e o l ∧
      IntrinsicSum Q B y E ∧ ro_positive Q e o y ∧ am_mul Q e o l y g ∧
      am_mul Q e o m p e ∧ ro_positive Q e o S ∧
      ∀ a, ap_value Q e o x x a → ro_less Q e o a m := by
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨em,am',mp,_,ps,⟨b,_,xb,bb,_⟩,_,_,_,_,_,_,_,l,y,_,_,_,_,_,_,
    _,eh,hh,mf,sf,zc,by',py,ly,_⟩ := thermal_return_local w ee kc lp two three four six nine half xx read
  have hb := ((thermal_pass_period w ee kc lp two R').mp loop b).mp (.inl ⟨x,x,hx,hx,xb⟩)
  have inside := thermal_pass_radii w kc loop b m hb bb
  obtain ⟨ml,hit⟩ := thermal_return_scale w kc two three four loop em inside eh hh mf sf zc
  have pl := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) (thermal_le_lt w em ml))
  exact ⟨l,y,ml,hit,pl,by',py,ly,mp,ps,fun _ other => ro_lt_rows w am' (ap_unique w xx other) am_refl⟩

/-- The test uses only a single measured energy, the candidate
    reference, and the requested gain. No scale of the collection
    appears in it. -/
def ResolvesEnergy (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s B : X) (R' : X → Prop) (a : X) : Prop :=
  ∃ x m p T S E y b, R' x ∧ DiagonalEnergy Q e o K L r s x m p T S E ∧
    IntrinsicSum Q B y E ∧ am_mul Q e o a y b ∧ ro_less Q e o b e

#print axioms thermal_return_range
#print axioms ResolvesEnergy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
