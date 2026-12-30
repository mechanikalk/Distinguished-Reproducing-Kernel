import ParticleOperatorUnit
import ParticleOperatorAgreement
import ParticleWeightedOperator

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

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Classification on the entire span. Equivariance is the input
    test. The four scalar weights are witnesses in the conclusion. -/
theorem particle_operator_class (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    SharedOperator Q e o K L 𝓣 ↔
    ∃ I J N W, Aligned Q e I ∧ Aligned Q e J ∧ Aligned Q e N ∧ Aligned Q e W ∧
      (∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G') := by
  constructor
  · intro op
    obtain ⟨F',out⟩ := op.1 _ (particle_column Q e o K e)
    obtain ⟨I,J,N,W,ri,rj,rn,rw,one⟩ := particle_operator_unit w kc lp two three four op out
    have weighted := particle_weighted_operator w kc lp two three ri rj rn rw
    exact ⟨I,J,N,W,ri,rj,rn,rw,particle_operator_agree w kc lp two three four op weighted out one⟩
  rintro ⟨I,J,N,W,ri,rj,rn,rw,same⟩
  obtain ⟨total,span,unique,eq,mul,add,move⟩ := particle_weighted_operator w kc lp two three ri rj rn rw
  refine ⟨?_,fun _ _ h => span _ _ ((same _ _).mp h),
    fun _ _ _ h g => unique _ _ _ ((same _ _).mp h) ((same _ _).mp g),
    fun _ _ _ _ h a b => (same _ _).mpr (eq _ _ _ _ ((same _ _).mp h) a b),
    fun _ _ _ ra h => (same _ _).mpr (mul _ _ _ ra ((same _ _).mp h)),
    fun _ _ _ _ h g => (same _ _).mpr (add _ _ _ _ ((same _ _).mp h) ((same _ _).mp g)),
    fun _ _ _ _ _ kr lr h a b => (same _ _).mpr (move _ _ _ _ _ kr lr ((same _ _).mp h) a b)⟩
  intro F' sec
  obtain ⟨_,out⟩ := total F' sec
  exact ⟨_,(same _ _).mpr out⟩

theorem particle_weighted_rows (w : rw_marked Q e o f M D₀ P)
    (rows : SameRow Q I A ∧ SameRow Q J E ∧ SameRow Q N F ∧ SameRow Q W G)
    (out : WeightedSections Q e o K I J N W F' G') :
    WeightedSections Q e o K A E F G F' G' := by
  refine ⟨out.1,out.2.1,?_⟩
  intro x z hit
  obtain ⟨a,b,c,d,law,_,_,_,_,_,_,ia,jb,nc,wd,ac,bd,sum⟩ := out.2.2 x z hit
  exact ⟨a,b,c,d,law,_,_,_,_,_,_,am_move w ia rows.1 am_refl am_refl,
    am_move w jb rows.2.1 am_refl am_refl,am_move w nc rows.2.2.1 am_refl am_refl,
    am_move w wd rows.2.2.2 am_refl am_refl,ac,bd,sum⟩

theorem particle_operator_rows (w : rw_marked Q e o f M D₀ P)
    (first : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (second : ∀ F' G', 𝓤 F' G' ↔ WeightedSections Q e o K A E F G F' G')
    (rows : SameRow Q I A ∧ SameRow Q J E ∧ SameRow Q N F ∧ SameRow Q W G) : ∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G' := by
  have back := And.intro (am_rev rows.1) (And.intro (am_rev rows.2.1)
    (And.intro (am_rev rows.2.2.1) (am_rev rows.2.2.2)))
  exact fun _ _ => ⟨fun h => (second _ _).mpr (particle_weighted_rows w rows ((first _ _).mp h)),
    fun h => (first _ _).mpr (particle_weighted_rows w back ((second _ _).mp h))⟩

#print axioms particle_operator_class
#print axioms particle_weighted_rows
#print axioms particle_operator_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
