import ParticleFactorComplete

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

/-- Keep one factor fixed. A square, the complete product, and an
    oblique product lie at the same order. Only the middle product
    passes the displacement test. -/
theorem particle_factor_examples (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ F' G' U' A' B' C', PairResolution Q e o F' G' ∧
      (∃ V', PairResolution Q e o U' V') ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o F' U' C' ∧
      ResolvedLine Q e o K L A' ∧ ResolvedLine Q e o K L B' ∧ (¬ ResolvedLine Q e o K L C') ∧
      (∃ x z, C' x z ∧ ¬ SameRow Q z o) ∧ (¬ ∃ a, SectionRatio Q e o F' U' a) ∧
      (¬ ∃ R', SplitMotion Q K A' R') ∧ (∃ R', SplitMotion Q K B' R') ∧ ¬ ∃ R', SplitMotion Q K C' R' := by
  obtain ⟨F',G',U',A',B',C',fg,gf,tilt,pa,pb,pc,ff,prod,fu,ra,no,rb,_,live,sep,bad,rc⟩ :=
    particle_product_witness w kc lp two three four
  have left : ∃ S', PairResolution Q e o F' S' := ⟨G',fg⟩
  have square := particle_factor_iff w kc lp two three left left pa.1 ff
  have good := particle_factor_iff w kc lp two three left ⟨F',gf⟩ pb.1 prod
  have oblique := particle_factor_iff w kc lp two three left tilt pc.1 fu
  have frame := (particle_product_line w kc lp two three four left left pa ff).2.2.1
  exact ⟨F',G',U',A',B',C',fg,tilt,pa,pb,pc,ff,prod,fu,ra,rb,rc,live,sep,
    fun test => no (frame.mpr (square.mp test)),good.mpr fg,fun test => bad (oblique.mp test)⟩

#print axioms particle_factor_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
