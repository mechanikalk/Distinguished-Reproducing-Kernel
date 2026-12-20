import ThermalObservation
import ThermalCoupledUnique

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

/-- A tie of counts forces agreement of the measurements.
    This includes different choices of names for all four modes. -/
theorem thermal_observation_tie (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {E' H' : X → Prop} {T' S' A' N' U' V' l' h' : X}
    (first : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h)
    (other : RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h')
    (ij : SameRow Q i j) :
    (∀ b, E' b ↔ H' b) ∧ SameRow Q x y ∧ SameRow Q h h' ∧ SameRow Q N N' ∧
    SameRow Q T T' ∧ SameRow Q S S' ∧ SameRow Q U U' ∧ SameRow Q V V' := by
  obtain ⟨_,nm,px,xx,_,mp,_⟩ := thermal_observation_read w ee kc lp two three five first
  obtain ⟨_,_,py,yy,_,nq,_⟩ := thermal_observation_read w ee kc lp two three five other
  obtain ⟨run,top,_,⟨_,_,_,_,pair⟩,_,aa⟩ := first
  obtain ⟨after,high,_,⟨F',G',a',b',later⟩,_,aa'⟩ := other
  have agree := thermal_retention_unique w run j H' after ij
  have mn := thermal_peak_agreement w agree top high
  have xy : SameRow Q x y := by
    rcases ro_total w (ro_self w px.1) (ro_self w py.1) with eq|lt|gt
    · exact eq
    · exact (ro_strict w (thermal_positive_product_lt w px px lt lt xx yy) mn).elim
    exact (ro_strict w (thermal_positive_product_lt w py py gt gt yy xx) (am_rev mn)).elim
  have pq := (am_cancel w nm mp (am_move w nq (am_rev mn) am_refl am_refl)).mpr am_refl
  have rebased : CoupledModes Q e o K L r s m p T' S' F' G' a' b' A' N' U' V' := by
    obtain ⟨x,W,i,j,B,H,R,y,z,k,l,C,I,J,E,Y,u,v,a,b,outer,im,inner,kp,rest⟩ := later
    exact ⟨x,W,i,j,B,H,R,y,z,k,l,C,I,J,E,Y,u,v,a,b,outer,am_trans im (am_rev mn),
      inner,am_trans kp (am_rev pq),rest⟩
  obtain ⟨eqT,eqS,_,_,_,_,eqA,eqN,eqU,eqV⟩ :=
    thermal_coupled_unique w two three four nine mp pair _ _ _ _ _ _ _ _ _ _ rebased
  exact ⟨agree,xy,(an_group w).single ((ag_rows w eqA eqA am_refl).mp aa) aa',eqN,eqT,eqS,eqU,eqV⟩

#print axioms thermal_observation_tie
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
