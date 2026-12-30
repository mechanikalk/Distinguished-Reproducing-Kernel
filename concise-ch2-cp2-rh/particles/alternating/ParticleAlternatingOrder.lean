import ParticleAlternatingGain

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

/-- The first slot contributes one copy of the scalar, the second
    its square. This holds even when every diagonal value vanishes. -/
theorem particle_alternating_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (_lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ) :
    ∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
      ∀ h, rpow_at Q e o s t h → JointGain Q e o R' Φ h := by
  obtain ⟨left,right⟩ := (select Φ).mp test
  rintro s R' ⟨_,_,unit⟩ eq h pow x y u v a b xu yv hit out
  have rs := ad_axis w unit
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨_,sp,_⟩ := am_total w rs p
  have one := rpow_one w rs
  have sq := rpow_succ one two ss
  have sh := am_move w sp am_refl am_refl (rpow_unique w (rpow_succ sq three sp) pow)
  obtain ⟨c,mid⟩ := (particle_span w kc two three (right x).1 v).1
  have pa := particle_joint_scalar_gain w kc two three eq (right x) sq y v a c yv hit mid
  have sc := particle_joint_scalar_gain w kc two three eq (left v) one x u c b xu mid out
  exact am_compose w sh pa sc

/-- At one nonzero reading the two proposed gains can be cancelled.
    A quarter turn then separates the admitted orders. -/
theorem particle_alternating_order_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ)
    (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (order : SectionOrder Q e o K j) :
    (∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
      ∀ h, rpow_at Q e o s j h → JointGain Q e o R' Φ h) ↔ SameRow Q j t := by
  have actual := particle_alternating_order w kc lp two three select test
  constructor
  · intro trial
    obtain ⟨x,y,z,hit,nz⟩ := live
    obtain ⟨i,turn⟩ := turn_exists w
    have ri := turn_axis w turn
    obtain ⟨_,p,_,_,star,_,_,_,cube,_⟩ := particle_phase_values w two three turn
    have unit : NormAt Q e o i e := ⟨p,star,(turn_star w turn star).2⟩
    have third : SectionOrder Q e o K t :=
      (particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))
    obtain ⟨_,four⟩ := (an_group w).reversible.toProbeSum.total t e
    have count := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨q,_,pow,_⟩ := rpow_total w ri count
    obtain ⟨u,ix,_⟩ := am_total w ri x
    obtain ⟨v,iy,_⟩ := am_total w ri y
    obtain ⟨b,out⟩ := (particle_span w kc two three (test.2.1 u) v).1
    have self : Equivalent (am_mul Q e o i) (am_mul Q e o i) := fun _ _ => Iff.rfl
    have qz := trial i _ unit self q pow x y u v z b ix iy hit out
    have pz := actual i _ unit self p cube x y u v z b ix iy hit out
    exact (particle_phase_distinct w kc two three turn order third pow cube).mp
      (particle_action_cancel w nz qz pz)
  intro jt s R' unit eq h pow
  exact actual s R' unit eq h (rpow_move w pow am_refl jt am_refl)

#print axioms particle_alternating_order
#print axioms particle_alternating_order_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
