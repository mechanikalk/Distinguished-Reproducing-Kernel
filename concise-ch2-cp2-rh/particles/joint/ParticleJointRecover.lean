import ParticleJointPair
import ParticleJointBranch
import ParticleJointPeak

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

/-- The subspace of fixed quadratics alone determines the two motions
    up to exchange. Even if both actions are scalar there is only the
    one unordered pair of phases. -/
theorem particle_joint_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (cu : TableAction K U') (dv : TableAction K V')
    (next : ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) :
    ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
      (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U')) ∧
    ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
      ∀ F' j p, JointMode Q e o K R' S' j p F' ↔ JointMode Q e o K U' V' j p F') := by
  have here := (particle_joint_peak w kc lp two three neg opp ck dk back
    (particle_factor_inverse w kc lp ck dk back)).1
  have there := (particle_joint_peak w kc lp two three neg opp cu dv next
    (particle_factor_inverse w kc lp cu dv next)).1
  have force : (∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') →
      (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U') := by
    intro same
    rcases particle_joint_alternative w kc lp two three ph ck dk back with
        scalar|⟨H',hp,ho,live,fixed⟩
    · rcases particle_joint_alternative w kc lp two three ph cu dv next with
          other|⟨H',hp,ho,live,fixed⟩
      · have join : ∀ {X' Y' Z' : X → X → Prop}, Equivalent X' Z' → Equivalent Y' Z' →
            Equivalent X' Y' := fun {X' Y' Z'} xz yz i j => (xz i j).trans (yz i j).symm
        have rev := sixth_reverse w ph
        rcases scalar with ra|rb
        · have sb := (particle_joint_scalar w kc lp two three neg opp ph ck dk back ra).1
          rcases other with ua|ub
          · have vb := (particle_joint_scalar w kc lp two three neg opp ph cu dv next ua).1
            exact .inl ⟨join ra ua,join sb vb⟩
          have va := (particle_joint_scalar w kc lp two three neg opp rev cu dv next ub).1
          exact .inr ⟨join ra va,join sb ub⟩
        have sa := (particle_joint_scalar w kc lp two three neg opp rev ck dk back rb).1
        rcases other with ua|ub
        · have vb := (particle_joint_scalar w kc lp two three neg opp ph cu dv next ua).1
          exact .inr ⟨join rb vb,join sa ua⟩
        have va := (particle_joint_scalar w kc lp two three neg opp rev cu dv next ub).1
        exact .inl ⟨join rb ub,join sa va⟩
      have first : SectionMove R' H' H' := (here H' hp.1).mp ((same H').mpr ⟨hp,(there H' hp.1).mpr fixed⟩).2
      exact (particle_joint_pair w kc lp two three four hp.1 ho live
        ck dk back first cu dv next fixed).1
    have second : SectionMove U' H' H' := (there H' hp.1).mp ((same H').mp ⟨hp,(here H' hp.1).mpr fixed⟩).2
    exact (particle_joint_pair w kc lp two three four hp.1 ho live
      ck dk back fixed cu dv next second).1
  exact ⟨⟨force,fun pair F' => particle_joint_exchange w pair F' r r⟩,
    ⟨fun same => particle_joint_exchange w (force same),fun all F' => all F' r r⟩⟩

#print axioms particle_joint_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
