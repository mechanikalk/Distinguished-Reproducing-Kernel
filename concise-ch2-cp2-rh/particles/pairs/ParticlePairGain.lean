import ParticlePairGlobal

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

/-- The partner test can be read from a single operator gain, without
    selecting a value of the gain. -/
theorem particle_pair_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (spectrum : (∀ j, SectionOrder Q e o K j → ∃ b,
        (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
        (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
          ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
      ∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
        ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    OnePartnerLine Q e o K L H' ↔ ∃ b, OperatorGain Q e o 𝓣 b H' := by
  have read := (particle_pair_exact w kc lp two three four sh live).2
  constructor
  · intro one
    obtain ⟨j,ph⟩ := read.mp one
    obtain ⟨b,_,_,gain⟩ := spectrum.1 j ⟨H',sh,live,ph.2⟩
    exact ⟨b,(gain H').mpr ph⟩
  rintro ⟨b,hit⟩
  obtain ⟨x,z,hx,nz⟩ := live
  obtain ⟨j,order,eq⟩ := (spectrum.2 b).mp ⟨H',x,z,hit,hx,nz⟩
  obtain ⟨a,_,unique,gain⟩ := spectrum.1 j order
  have ba := unique b eq
  obtain ⟨G',op,scale⟩ := hit
  have actual : OperatorGain Q e o 𝓣 a H' :=
    ⟨G',op,fun y p q hy gy => am_move w (scale y p q hy gy) ba am_refl am_refl⟩
  exact read.mpr ⟨j,(gain H').mp actual⟩

#print axioms particle_pair_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
