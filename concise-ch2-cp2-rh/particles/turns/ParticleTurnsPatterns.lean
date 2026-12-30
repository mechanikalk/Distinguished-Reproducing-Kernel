import ParticleTurnsPhase
import ParticleTurnsSigns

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

/-- Every allowed pair of relative signs occurs. The first two
    determine the third and select a witness among the central
    unit action and the three area outputs. -/
theorem particle_turns_patterns (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (aa : am_mul Q e o a a e) (bb : am_mul Q e o b b e) (ab : am_mul Q e o a b c) :
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
      TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
      PlaneDet Q e o f (maps d H') e ∧
      (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
      MotionGain Q e o (maps d H') J' g
    axis d H' I' J' → axis d I' J' H' → axis d J' H' I' →
    ∃ U', TableAction K U' ∧ PlaneDet Q e o f U' e ∧
      MotionGain Q e o U' H' a ∧ MotionGain Q e o U' I' b ∧ MotionGain Q e o U' J' c := by
  intro maps axis h i j
  have useMotion (m n p : X) (ma : SameRow Q m a) (nb : SameRow Q n b)
      (mn : am_mul Q e o m n p) (U' : X → X → Prop) (ck : TableAction K U')
      (det : PlaneDet Q e o f U' e) (gh : MotionGain Q e o U' H' m)
      (gi : MotionGain Q e o U' I' n) (gj : MotionGain Q e o U' J' p) :
      ∃ U', TableAction K U' ∧ PlaneDet Q e o f U' e ∧
      MotionGain Q e o U' H' a ∧ MotionGain Q e o U' I' b ∧ MotionGain Q e o U' J' c := by
    have pc := am_congr w mn ab ma nb
    exact ⟨U',ck,det,
      fun _ _ _ _ xy xi yk => am_move w (gh _ _ _ _ xy xi yk) ma am_refl am_refl,
      fun _ _ _ _ xy xi yk => am_move w (gi _ _ _ _ xy xi yk) nb am_refl am_refl,
      fun _ _ _ _ xy xi yk => am_move w (gj _ _ _ _ xy xi yk) pc am_refl am_refl⟩
  rcases an_order_two w aa with ea|ea
  · rcases an_order_two w bb with eb|eb
    · obtain ⟨S',ck,det,gain,_⟩ := particle_turns_phase w kc lp two three
        (D:=e) ⟨e,am_star_one,am_one_left⟩
      exact useMotion e e e ea eb am_one_left S' ck det (gain H' ph) (gain I' pi) (gain J' pj)
    obtain ⟨ck,_,det,_,gh,gi,gj⟩ := h
    exact useMotion e g g ea (an_unique w neg eb) am_one_left _ ck det gh gi gj
  rcases an_order_two w bb with eb|eb
  · obtain ⟨ck,_,det,_,gi,gj,gh⟩ := i
    exact useMotion g e g (an_unique w neg ea) eb (am_one_right w (an_axis w neg).1) _ ck det gh gi gj
  obtain ⟨ck,_,det,_,gj,gh,gi⟩ := j
  exact useMotion g g e (an_unique w neg ea) (an_unique w neg eb) (sign_unit w neg) _ ck det gh gi gj

#print axioms particle_turns_patterns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
