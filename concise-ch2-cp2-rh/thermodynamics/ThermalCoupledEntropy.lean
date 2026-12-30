import ThermalCoupledOrder
import ThermalEntropyOrder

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

/-- On any two ordered positive count radii every earlier lower
    endpoint is strictly below every later upper endpoint. Neither
    of the two subdivisions has to be the direct four-mode cut. -/
theorem thermal_coupled_entropy (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {T' S' t' u' F' G' a' b' A' N' U' V' : X}
    (cm : rc_count Q e o m) (cn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (mn : ro_less Q e o m n)
    (mp : am_mul Q e o m p e) (nv : am_mul Q e o n v e)
    (tt : IntrinsicSum Q T T t) (ss : IntrinsicSum Q S S u) (tu : IntrinsicSum Q t u e)
    (tt' : IntrinsicSum Q T' T' t') (ss' : IntrinsicSum Q S' S' u') (tu' : IntrinsicSum Q t' u' e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V)
    (later : CoupledModes Q e o K L r s n v T' S' F' G' a' b' A' N' U' V') :
    ∀ l h i j, EntropyBand Q e o A N l h → EntropyBand Q e o A' N' i j → ro_less Q e o l j := by
  obtain ⟨_,_,_,_,aa,nn⟩ := thermal_coupled_order w two three four nine cm cn nm mn mp nv tt ss tu tt' ss' tu' pair later
  obtain ⟨_,_,_,_,_,_,pn,form,_⟩ := thermal_coupled_products w two three four nine mp tt ss tu pair
  obtain ⟨_,_,_,_,_,_,pn',_⟩ := thermal_coupled_products w two three four nine nv tt' ss' tu' later
  obtain ⟨z,hit,nz⟩ := thermal_form_quotient w pn pn' (.inr nn)
  obtain ⟨g,pg,ag⟩ := aa
  obtain ⟨i,j,cell⟩ := thermal_cell_exists w hit
  obtain ⟨x,gx⟩ := (an_group w).reversible.toProbeSum.total g i
  obtain ⟨y,gy⟩ := (an_group w).reversible.toProbeSum.total g j
  have pz := (thermal_cell_read w cell).1
  have px := ro_rise w (thermal_cell_read w cell).2.1 pg (an_swap w gx)
  have direct : EntropyBand Q e o g z x y := ⟨i,j,thermal_band_point w cell,gx,gy⟩
  exact fun _ _ _ _ early late => thermal_entropy_order w ag
    (aq_comm w nz (am_star_axis w (ro_self w pz.1))) hit form direct px late early

#print axioms thermal_coupled_entropy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
