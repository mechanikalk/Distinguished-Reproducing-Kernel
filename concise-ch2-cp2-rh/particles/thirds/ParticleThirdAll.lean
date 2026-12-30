import ParticleThirdScale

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

/-- The negative value is always available. The other value occurs
    exactly when the same motion preserves a varying section. -/
theorem particle_third_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (td : am_mul Q e o t d e) (tp : am_mul Q e o t p r) (tn : am_mul Q e o t n g)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    (∀ F', PowerSpace Q e o K r F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
      (∀ q, CensusGain Q e o K R' S' F' q ↔
      (SameRow Q q p ∧ SectionMove R' F' F') ∨ (SameRow Q q n ∧ TraceGain Q e o R' S' F' g)) ∧
      ∀ q, CensusGain Q e o K R' S' F' q →
        ∀ x y z a b c, R' x y → S' x z → F' x a → F' y b → F' z c →
          ∃ i j u v, am_mul Q e o d a i ∧ am_mul Q e o q a j ∧
            IntrinsicSum Q b c u ∧ am_mul Q e o t j u ∧ IntrinsicSum Q i j v ∧
            ∀ l, IntrinsicSum Q a u l ↔ am_mul Q e o t v l) ∧
    (∀ q, (∃ F', PowerSpace Q e o K r F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
        CensusGain Q e o K R' S' F' q) ↔
      SameRow Q q n ∨ (SameRow Q q p ∧
        ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
          (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H')) := by
  obtain ⟨a,b,ph⟩ := sixth_pair w
  obtain ⟨either,_,scalar,vary,_,split⟩ :=
    particle_joint_cases w kc lp two three four neg opp ph ck dk back
  have low : LiveFamily Q o (JointMode Q e o K R' S' r g) := by
    rcases either with eq|live
    · exact (scalar eq r g).mpr (.inr (.inr (.inl ⟨am_refl,am_refl⟩)))
    exact (split live r g).mpr (.inr (.inr (.inl ⟨am_refl,.inr am_refl⟩)))
  have peak := (particle_joint_peak w kc lp two three neg opp ck dk back
    (particle_factor_inverse w kc lp ck dk back)).1
  have classify := fun {F'} (pf : PowerSpace Q e o K r F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) =>
    particle_third_classify w kc lp two three neg opp tp tn ck dk back pf live
  refine ⟨fun _ pf live => ⟨classify pf live,
    fun _ gain => particle_third_average w kc two three pf live td gain⟩,?_⟩
  intro q
  constructor
  · rintro ⟨F',pf,⟨x,z,fx,nz⟩,gain⟩
    rcases (classify pf ⟨x,z,fx,nz⟩ q).mp gain with ⟨qp,keep⟩|⟨qn,_⟩
    · exact .inr ⟨qp,vary.mp ⟨F',x,z,⟨pf,(peak F' pf.1).mpr keep⟩,fx,nz⟩⟩
    exact .inl qn
  rintro (qn|⟨qp,change⟩)
  · obtain ⟨F',x,z,jm,fx,nz⟩ := low
    exact ⟨F',jm.1,⟨x,z,fx,nz⟩,(classify jm.1 ⟨x,z,fx,nz⟩ q).mpr (.inr ⟨qn,jm.2⟩)⟩
  obtain ⟨F',x,z,jm,fx,nz⟩ := vary.mpr change
  exact ⟨F',jm.1,⟨x,z,fx,nz⟩,(classify jm.1 ⟨x,z,fx,nz⟩ q).mpr
    (.inl ⟨qp,(peak F' jm.1.1).mp jm.2⟩)⟩

#print axioms particle_third_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
