import ParticleTraceReturn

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

/-- At either doubled gain the signed three-point average recovers
    the original section. Its motion law therefore holds for the
    section itself. The reciprocal motion gives the converse. -/
theorem particle_joint_peak (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x) :
    (∀ F', SectionSpan Q e o (fun _ => True) K F' →
      (TraceGain Q e o R' S' F' r ↔ SectionMove R' F' F')) ∧
    (∀ F', SectionSpan Q e o (fun _ => True) K F' →
      (TraceGain Q e o R' S' F' h ↔ MotionGain Q e o R' F' g)) := by
  have peak : ∀ {F' : X → X → Prop} {d p : X},
      SectionSpan Q e o (fun _ => True) K F' → am_mul Q e o d d e → IntrinsicSum Q d d p →
      (TraceGain Q e o R' S' F' p → SectionGain Q e o F' g d) →
      (TraceGain Q e o R' S' F' p ↔ MotionGain Q e o R' F' d) := by
    intro F' d p sf sq twice parity
    constructor
    · intro hf
      refine (particle_trace_move w kc two three ck dk back inv neg sq sf (parity hf)
        (A':=F') ?_).1
      intro x y z a b c i xy xz fa fb fc fi
      have law := an_group w
      obtain ⟨u,da,_⟩ := am_total w (ad_axis w sq) a
      obtain ⟨v,bc⟩ := law.reversible.toProbeSum.total b c
      have pa := hf x y z a b c v xy xz fa fb fc bc
      have ru := (ri_double w two).mpr (ad_right w law twice da da pa)
      have rt := an_sum_axis w (ad_axis w ru) am_unit three
      obtain ⟨k,tu,_⟩ := am_total w rt u
      have uv := ad_right w law (an_swap w three) am_one_left ru tu
      have di := am_move w da am_refl (particle_section_single w kc two three sf fa fi) am_refl
      exact ⟨u,v,k,u,da,bc,uv,di,tu⟩
    intro motion
    exact particle_trace_gain_add w motion (particle_factor_reciprocal w inv sq motion) twice
  constructor
  · intro F' sf
    have even : TraceGain Q e o R' S' F' r → SectionGain Q e o F' g e := fun hf =>
      (particle_trace_sign w kc lp two three neg opp ck dk back inv sf hf).1 (.inl am_refl)
    refine (peak sf am_one_left two even).trans ?_
    constructor
    · intro motion x y xy z
      constructor
      · intro fx
        obtain ⟨b,fy⟩ := (particle_span w kc two three sf y).1
        exact particle_section_rows w kc sf fy
          (am_congr w (motion x y z b xy fx fy) am_one_left am_refl am_refl)
      intro fy
      obtain ⟨a,fx⟩ := (particle_span w kc two three sf x).1
      exact particle_section_rows w kc sf fx
        (am_congr w am_one_left (motion x y a z xy fx fy) am_refl am_refl)
    intro move x y a b xy fa fb
    exact am_move w am_one_left am_refl am_refl
      (particle_section_single w kc two three sf ((move xy a).mp fa) fb)
  intro F' sf
  exact peak sf (sign_unit w neg) (particle_trace_twice w neg two opp) (fun hf =>
    (particle_trace_sign w kc lp two three neg opp ck dk back inv sf hf).2 (.inl am_refl))

#print axioms particle_joint_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
