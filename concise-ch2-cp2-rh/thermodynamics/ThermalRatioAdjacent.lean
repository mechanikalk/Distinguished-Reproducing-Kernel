import ThermalObservationSingle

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

/-- A single evaluation is equivalent to an equation on the fitted
    ratios alone. There is no assumption that i precedes j. -/
theorem thermal_ratio_adjacent (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    {E' H' : X → Prop} {T' S' A' N' U' V' l' h' : X}
    (first : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h)
    (other : RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h') :
    IntrinsicSum Q i e j ↔
      ∃ a u b, IntrinsicSum Q S S a ∧ hs_cube Q e o a u ∧
        am_mul Q e o u u b ∧ am_mul Q e o b T' S' := by
  obtain ⟨a,_,sa,one,_,_,_⟩ := thermal_observation_single w ee kc lp two three five first
  obtain ⟨t,c,_,last,cell,qs,pt⟩ := thermal_observation_single w ee kc lp two three five other
  have step := thermal_single_adjacent w ee kc lp two first.1 other.1 one last
  constructor
  · intro ij
    obtain ⟨u,b,d,au,uu,trial⟩ := step.mp ij
    have qb := (thermal_cell_order w cell trial).2.mpr am_refl
    exact ⟨a,u,b,sa,au,uu,am_move w qs qb am_refl am_refl⟩
  rintro ⟨g,u,b,sg,⟨w',gg,gw⟩,uu,bs⟩
  have ga := (an_group w).single sg sa
  have au : hs_cube Q e o a u :=
    ⟨w',am_move w gg ga ga am_refl,am_move w gw ga am_refl am_refl⟩
  have rt := am_star_axis w (ro_self w pt.1)
  have bq := (am_cancel w pt.2 (aq_comm w bs rt) (aq_comm w qs rt)).mpr am_refl
  exact step.mpr ⟨u,q,c,au,am_move w uu am_refl am_refl bq,cell⟩

#print axioms thermal_ratio_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
