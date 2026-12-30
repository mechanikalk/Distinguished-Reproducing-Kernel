import ParticleWeight
import ParticleReversal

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

/-- The same diagonal comparison that gives a radial sample
    also detects the critical graph for this very kernel pair. -/
theorem particle_calibration (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (x : X) :
    ∃ a q s m B C D, DegreeRow Q e o K x a q s m B C D ∧
      ((SameRow Q m D ∧ SameRow Q B C) ↔ Critical Q e o s) ∧
      (Critical Q e o s ↔ SameRow Q a e) ∧
      ∃ h', IntrinsicSum Q q h' s ∧
        (Critical Q e o s ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L h' I F R) := by
  obtain ⟨z,compact,_⟩ := (ac_total w x x).1
  have hit := (kc _ _ _).mpr compact
  obtain ⟨a,b,c,d,_,q,s,m,_,B,C,D,xx,_,law,read,_,_,_,_,_,_,zm,_,_,_,mb,mc,md,_,_,_,_,
    reversal,line⟩ := particle_reversal w kc lp two three hit
  have row : DegreeRow Q e o K x a q s m B C D := ⟨xx,read,z,e,b,c,d,hit,law,zm,
    particle_reassociate w zm mb am_one_left,particle_reassociate w zm mc am_one_left,
    particle_reassociate w zm md am_one_left⟩
  exact ⟨a,q,s,m,B,C,D,row,reversal,line⟩

/-- Neither coordinate system enlarges the observations available
    in the other. The same change of coordinates applies at all points. -/
theorem particle_change (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) :
    (∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
      ∃ I J N W, Aligned Q e I ∧ Aligned Q e J ∧ Aligned Q e N ∧ Aligned Q e W ∧
        DegreeCoordinates Q e o h p a b c d I J N W ∧
        ∀ x u q s m B C D z, DegreeRow Q e o K x u q s m B C D →
          (Blend Q e o m B C D I J N W z ↔ RayValue Q e o q a b c d z)) ∧
    (∀ I J N W, Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
      ∃ a b c d, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
        DegreeCoordinates Q e o h p a b c d I J N W ∧
        ∀ x u q s m B C D z, DegreeRow Q e o K x u q s m B C D →
          (Blend Q e o m B C D I J N W z ↔ RayValue Q e o q a b c d z)) := by
  have rh := ad_axis w (am_reverse w third)
  have rp := an_sum_axis w rh rh twice
  have nh := fun ho => am_one_live w ((am_zero w third).mpr (.inr ho))
  constructor
  · intro a b c d ra rb rc rd
    obtain ⟨I,J,N,W,ri,rj,rn,rw,coords⟩ := particle_coordinates w rh rp ra rb rc rd
    exact ⟨I,J,N,W,ri,rj,rn,rw,coords,particle_basis_at w kc lp two three third twice ra rb rc rd coords⟩
  intro I J N W ri rj rn rw
  obtain ⟨a,b,c,d,ra,rb,rc,rd,coords⟩ := particle_coordinates_back w rh rp nh ri rj rn rw
  exact ⟨a,b,c,d,ra,rb,rc,rd,coords,particle_basis_at w kc lp two three third twice ra rb rc rd coords⟩

#print axioms particle_calibration
#print axioms particle_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
