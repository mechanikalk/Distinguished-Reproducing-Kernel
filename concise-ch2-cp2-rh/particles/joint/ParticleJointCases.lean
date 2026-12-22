import ParticleJointBranch
import ParticleJointFour
import ParticleJointSix
import ParticleJointAlign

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

/-- Test the motions before selecting a reference state. The scalar
    branch has four joint labels. Preserving any varying reading is
    equivalent to attaining all six, with one common set of witnesses. -/
theorem particle_joint_cases (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ∨ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
    ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ↔ ¬ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
    ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
        (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
        (SameRow Q j r ∧ SameRow Q p g) ∨ (SameRow Q j t ∧ SameRow Q p h)) ∧
    (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
       (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H') ∧
    (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ JointWitnesses Q e o r t g h K L R' S') ∧
    (LiveFamily Q o (JointMode Q e o K R' S' r r) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
        (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
        (SameRow Q j r ∧ (SameRow Q p r ∨ SameRow Q p g)) ∨
        (SameRow Q j t ∧ (SameRow Q p h ∨ SameRow Q p e))) := by
  have inv := particle_factor_inverse w kc lp ck dk back
  have fixed := (particle_joint_peak w kc lp two three neg opp ck dk back inv).1
  have scalar : (Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) →
      (¬ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
      (∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
        (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
        (SameRow Q j r ∧ SameRow Q p g) ∨ (SameRow Q j t ∧ SameRow Q p h)) := by
    intro eq
    rcases eq with ra|rb
    · exact (particle_joint_four w kc lp two three neg opp ph ck dk back ra).2
    exact (particle_joint_four w kc lp two three neg opp (sixth_reverse w ph) ck dk back rb).2
  have alt := particle_joint_alternative w kc lp two three ph ck dk back
  have either : (Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ∨ LiveFamily Q o (JointMode Q e o K R' S' r r) := by
    rcases alt with eq|⟨H',hp,_,⟨x,z,hx,nz⟩,keep⟩
    · exact .inl eq
    exact .inr ⟨H',x,z,⟨hp,(fixed _ hp.1).mpr keep⟩,hx,nz⟩
  have change : LiveFamily Q o (JointMode Q e o K R' S' r r) → ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
       (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H' := by
    intro live
    rcases alt with eq|⟨H',hp,ho,found,keep⟩
    · exact False.elim ((scalar eq).1 live)
    exact ⟨H',o,hp.1,ho,found,keep⟩
  have build : (∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
       (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H') → JointWitnesses Q e o r t g h K L R' S' := by
    rintro ⟨H',c,sh,hc,⟨x,z,hx,nz⟩,keep⟩
    obtain ⟨d,J',hd,sj,jo,_,same,vary,_⟩ := particle_factor_variable w kc lp two three four sh
    have dc := particle_section_single w kc two three sh hd hc
    have lj := vary.mp ⟨x,z,hx,fun zd => nz (am_trans zd dc)⟩
    have kj : SectionMove R' J' J' := ((same R').mp ⟨ck,keep,S',dk,back⟩).2.1
    exact (particle_joint_align w kc lp two three four neg opp sj jo lj ck dk back kj).2.1
  have live : JointWitnesses Q e o r t g h K L R' S' → LiveFamily Q o (JointMode Q e o K R' S' r r) := by
    intro grid
    exact (particle_joint_six w kc lp two three neg opp ck dk back inv grid r r).mpr
      (.inr (.inr (.inl ⟨am_refl,.inl am_refl⟩)))
  refine ⟨either,⟨fun eq => (scalar eq).1,?_⟩,fun eq => (scalar eq).2,
    ⟨change,fun varying => live (build varying)⟩,⟨fun hit => build (change hit),live⟩,
    fun hit => particle_joint_six w kc lp two three neg opp ck dk back inv (build (change hit))⟩
  intro no
  exact either.elim (fun eq => eq) (fun hit => False.elim (no hit))

#print axioms particle_joint_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
