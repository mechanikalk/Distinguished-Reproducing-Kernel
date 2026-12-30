import ParticleFrameBasis
import ParticleSynthesis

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

/-- Every tuple in the indicated slots occurs in a section of the
    stated order. The quarter turn and the inverses are recovered
    inside the proof. -/
theorem particle_block_realize (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    (∀ a b, Aligned Q e a → Aligned Q e b →
      ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' e ∧
      PlaneFit Q e o F' (BlockOne Q e o f) a b o o) ∧
    (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' r ∧
      PlaneFit Q e o F' (BlockTwo Q e o f) a b c o) ∧
    ∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
      ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' t ∧
      PlaneFit Q e o F' (BlockThree Q e o f) a b c d := by
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  obtain ⟨_,hi⟩ := turn_exists w
  obtain ⟨_,_,_,_,_,ht,_⟩ := am_inverse w (am_star_axis w (rc_self w ct)) (roc_live w cr three)
  refine ⟨?_,?_,?_⟩
  · intro a b ra rb
    obtain ⟨_,_,_,_,ff,gg,hh,ii,take⟩ := particle_first_basis w kc two three hi ht
    obtain ⟨hit,move⟩ := particle_block_one w
    exact particle_synthesis w kc two three _ ce hit move ff gg hh ii take ra rb (am_null w) (am_null w)
  · intro a b c ra rb rc
    obtain ⟨_,_,_,_,ff,gg,hh,ii,take⟩ := particle_second_basis w kc two three hi ht
    obtain ⟨hit,move⟩ := particle_block_two w two
    exact particle_synthesis w kc two three _ cr hit move ff gg hh ii take ra rb rc (am_null w)
  intro a b c d ra rb rc rd
  obtain ⟨_,_,_,_,ff,gg,hh,ii,take⟩ := particle_third_basis w kc two three hi ht
  obtain ⟨hit,move⟩ := particle_block_three w two three
  exact particle_synthesis w kc two three _ ct hit move ff gg hh ii take ra rb rc rd

#print axioms particle_block_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
