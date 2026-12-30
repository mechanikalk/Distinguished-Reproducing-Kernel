import ThermalObservation
import ThermalRawPrecedence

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

/-- Reconstruct a positive continuation of two independent readings
    from the order of their counts. Recover the same later collection
    point by point, including the row that witnesses strict inclusion. -/
theorem thermal_observation_growth (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {E' H' : X → Prop} {T' S' A' N' U' V' l' h' : X}
    (first : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h)
    (other : RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h')
    (ij : ro_less Q e o i j) :
    (∀ b, E' b → H' b) ∧ ¬ E' y ∧ ro_less Q e o x y ∧
    ro_less Q e o h l' ∧ ro_less Q e o N N' ∧ ro_less Q e o T T' ∧
    ro_less Q e o S' S ∧ ro_less Q e o U U' ∧ ro_less Q e o V V' := by
  obtain ⟨cm,nm,px,xx,_,mp,pt,ps,_⟩ := thermal_observation_read w ee kc lp two three five first
  obtain ⟨cn,_,py,yy,_,nq,pt',ps',⟨t',pos,sumA⟩,_⟩ :=
    thermal_observation_read w ee kc lp two three five other
  obtain ⟨run,top,_,⟨_,_,_,_,pair⟩,_,aa⟩ := first
  obtain ⟨after,high,_,⟨_,_,_,_,later⟩,_⟩ := other
  obtain ⟨keep,mn,_,_,step,ng,_,high'⟩ := thermal_stage_extension w kc lp run after top high ij
  have xy : ro_less Q e o x y := by
    rcases ro_total w (ro_self w px.1) (ro_self w py.1) with eq|lt|gt
    · exact (ro_strict w mn (am_congr w xx yy eq eq)).elim
    · exact lt
    exact (ro_strict w (ro_trans w mn (thermal_positive_product_lt w py py gt gt yy xx)) am_refl).elim
  obtain ⟨⟨_,_,tt,ss,tu⟩,_⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨⟨_,_,tt',ss',tu'⟩,_⟩ := thermal_coupled_complement w two nq later
  obtain ⟨_,_,gap,_,_,_,_,_,_,rise,⟨a,pa,ta,sa⟩,_,_,b,pb,ub,vb⟩ :=
    thermal_coupled_growth w kc lp two three four nine cm cn nm mn mp nq tt ss tu tt' ss' tu'
      pair later top high' step ng pt ps pt' ps' aa sumA pos
  exact ⟨keep,
    fun ey => ro_strict w (thermal_strict_weak w mn (top.2.2 y n ey high.2.1)) am_refl,
    xy,gap,rise,⟨a,pa,ta⟩,⟨a,pa,sa⟩,⟨b,pb,ub⟩,⟨b,pb,vb⟩⟩

#print axioms thermal_observation_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
