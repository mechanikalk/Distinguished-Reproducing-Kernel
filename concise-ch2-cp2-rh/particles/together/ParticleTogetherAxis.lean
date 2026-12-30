import ParticleTogetherTest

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- At a critical eigenvector the two joint images both negate
    the reading. A unit trace there forces the diagonal entry to vanish. -/
theorem particle_together_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (kr : TableAction K R') (ks : TableAction K S')
    (label : ∀ y z, F' y z ↔ ap_value Q e o y x z)
    (fr : MotionGain Q e o R' F' a) (fs : MotionGain Q e o S' F' b)
    (test : Coupling Q e o t K Φ) (tr : CoupledTrace Q e o R' S' Φ e) :
    Φ x x o := by
  obtain ⟨u,xu⟩ := kr.total x
  obtain ⟨v,xv⟩ := ks.total x
  obtain ⟨d,xd⟩ := (particle_span w kc two three (test.2.1 x) x).1
  obtain ⟨i,ui⟩ := (particle_span w kc two three (test.2.1 u) u).1
  obtain ⟨j,vj⟩ := (particle_span w kc two three (test.2.1 v) v).1
  have scale := particle_alternating_order w kc lp two three select test
  have cube {a b u i : X} {T' : X → X → Prop} (pair : SixthPair Q e o a b)
      (kt : TableAction K T') (ft : MotionGain Q e o T' F' a) (xu : T' x u) (ui : Φ u u i) :
      am_mul Q e o g d i := by
    obtain ⟨m,aa,am⟩ := sixth_cube w pair neg
    have star := (particle_factor_six w pair).1
    have step := particle_factor_eigen w kc lp label kt star pair.2.2 ft xu
    have pow := rpow_succ (rpow_succ (rpow_one w (ad_axis w aa)) two aa) three am
    exact scale a (am_mul Q e o a) ⟨b,star,pair.2.2⟩ (fun _ _ => Iff.rfl)
      g pow x x u u d i step step xd ui
  obtain ⟨s,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have read := tr _ _ _ _ _ _ _ _ _ _ xu xu xv xv xd ui vj ij
  have ra := (an_axis w neg).1
  obtain ⟨p,hp,_⟩ := am_total w (an_sum_axis w ra ra (particle_trace_twice w neg two opp)) d
  have add := ad_right w (an_group w) (particle_trace_twice w neg two opp)
    (cube ph kr fr xu ui) (cube (sixth_reverse w ph) ks fs xv vj) hp
  rcases ro_cases w d with zero|live
  · exact particle_section_rows w kc (test.2.1 x) xd zero
  exact False.elim ((particle_trace_distinct w two three neg opp).2.1
    (particle_action_cancel w live (am_move w hp am_refl am_refl ((an_group w).single add ij)) read))

#print axioms particle_together_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
