import ParticleFactorComplete
import ParticleFactorGap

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

/-- For an arbitrary unit multiplier the motion test is equivalent
    to the internal critical comparison. Neither a null witness nor
    a prior restriction on the real part is supplied. -/
theorem particle_factor_critical (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (prod : SectionProduct Q e o F' G' H')
    (star : am_star Q e o a b) (ab : am_mul Q e o a b e) :
    ((∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ Critical Q e o a) ∧
      (Critical Q e o a ↔ SixthPair Q e o a b) ∧
      ∃ c d, IntrinsicSum Q a c e ∧ IntrinsicSum Q c d a ∧
        ((∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R) := by
  have ra := ad_axis w ab
  have phase : Critical Q e o a ↔ SixthPair Q e o a b := by
    constructor
    · rintro ⟨u,au,sum⟩
      exact ⟨ad_axis w (am_reverse w ab),
        (ag_rows w am_refl (am_star_congr w au star am_refl) am_refl).mp sum,ab⟩
    exact fun ph => ⟨b,star,ph.2.1⟩
  have iff' : (∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ Critical Q e o a := by
    constructor
    · rintro ⟨R',⟨ck,_,S',dk,back⟩,gain⟩
      obtain ⟨u,_,basis,first,_⟩ := (particle_resolution_labels w kc lp).mp pair
      have fs := particle_factor_reciprocal w (particle_factor_inverse w kc lp ck dk back) ab gain
      exact ⟨b,star,particle_factor_trace w basis.2.1 first ck dk back ab gain fs⟩
    intro line
    obtain ⟨R',_,test,_,_,_,_,_,_,gain,_⟩ :=
      particle_factor_complete w kc lp two three pair sh prod (phase.mp line)
    exact ⟨R',test,gain⟩
  obtain ⟨c,ac⟩ := (an_group w).reversible.onto a e
  obtain ⟨d,cd⟩ := (an_group w).reversible.onto c a
  refine ⟨iff',phase,c,d,ac,cd,iff'.trans ?_⟩
  constructor
  · intro line
    obtain ⟨I,F,l,index,_,graph⟩ := graph_line_witness w kc lp ra ac cd line
    exact ⟨X,I,F,_,index,graph⟩
  rintro ⟨_,_,_,_,index,graph⟩
  exact graph_null_line w kc lp ra ac cd index graph

#print axioms particle_factor_critical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
