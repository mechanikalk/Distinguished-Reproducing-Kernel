import ParticleTurnsPatterns
import ParticleTurnsNecessary

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Complete image of the three gain measurements, together with
    the signed area multiplier. A unit determinant is not imposed.
    Neither the signs nor the scale are chosen in the forward test. -/
theorem particle_turns_classify (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph₀ : PowerSpace Q e o K r H') (pi₀ : PowerSpace Q e o K r I')
    (pj₀ : PowerSpace Q e o K r J')
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r (SectionScale Q e o d H'))
    (pi : PowerSpace Q e o K r (SectionScale Q e o d I'))
    (pj : PowerSpace Q e o K r (SectionScale Q e o d J'))
    (square : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d H') x y →
      AreaOutput Q e o f (SectionScale Q e o d H') y z → IntrinsicSum Q x z o)
    (squareI : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d I') x y →
      AreaOutput Q e o f (SectionScale Q e o d I') y z → IntrinsicSum Q x z o)
    (product : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d I') x y → AreaOutput Q e o f (SectionScale Q e o d H') y z →
      AreaOutput Q e o f (SectionScale Q e o d J') x z) :
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
      TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
      PlaneDet Q e o f (maps d H') e ∧
      (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
      MotionGain Q e o (maps d H') J' g
    axis d H' I' J' → axis d I' J' H' → axis d J' H' I' →
    ∀ D A B C, (∃ U', TableAction K U' ∧ TableAction L U' ∧ PlaneDet Q e o f U' D ∧
      MotionGain Q e o U' H' A ∧ MotionGain Q e o U' I' B ∧ MotionGain Q e o U' J' C) ↔
      NormAt Q e o D e ∧ ∃ a b c, am_mul Q e o D a A ∧ am_mul Q e o D b B ∧
      am_mul Q e o D c C ∧ am_mul Q e o a a e ∧ am_mul Q e o b b e ∧ am_mul Q e o a b c := by
  intro maps axis h i j D A B C
  constructor
  · exact particle_turns_necessary w kc lp two three neg ph pi pj square squareI product h.1 i.1
  rintro ⟨norm,a,b,c,Da,Db,Dc,aa,bb,ab⟩
  obtain ⟨U',ku,⟨x,y,ex,fy,xy⟩,gh,gi,gj⟩ :=
    particle_turns_patterns w kc lp two three neg ph₀ pi₀ pj₀ aa bb ab (d:=d) h i j
  obtain ⟨S',ks,_,gain,area⟩ := particle_turns_phase w kc lp two three norm
  obtain ⟨u,xu⟩ := ks.total x
  obtain ⟨v,yv⟩ := ks.total y
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have ck := action_chain ku ks
  exact ⟨Chain U' S',ck,(hs_same_group sol _).2.mp ck,
    ⟨u,v,⟨x,ex,xu⟩,⟨y,fy,yv⟩,area x y u v xu yv xy⟩,
    particle_turns_chain w kc two three ph₀ gh (gain H' ph₀) Da,
    particle_turns_chain w kc two three pi₀ gi (gain I' pi₀) Db,
    particle_turns_chain w kc two three pj₀ gj (gain J' pj₀) Dc⟩

#print axioms particle_turns_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
