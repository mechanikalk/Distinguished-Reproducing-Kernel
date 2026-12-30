import ParticleAlternatingMix
import ParticleAlternatingRatio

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

/-- Two distinct lines and a live mixture. The universal scalar
    conclusions range over all couplings with a blank diagonal. -/
theorem particle_alternating_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (hf : PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e)
    (hg : PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) :
    let live := fun Φ : X → X → X → Prop => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
      let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
        AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
        ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
          ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
            ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
      (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
        ¬ JointWeight Q e o K L e Ψ) ∧
      (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
        ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
          R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h) := by
  intro live line
  have zero : SectionOrder Q e o K o := (particle_spectrum w kc two three).mpr (.inl am_refl)
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  have pair : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have build : ∀ i j Z', SectionOrder Q e o K i → rc_count Q e o i → IntrinsicSum Q i e j →
      (PowerSpace Q e o K e Z' ∧ AxisWeight Q e o K L i Z' ∧ Z' x e) → ∃ Φ, line j Φ Z' := by
    rintro i j Z' oi ci step ⟨pz,wz,ze⟩
    obtain ⟨Φ,test,diag,law,_⟩ := particle_alternating_lift w kc lp two three select first second neg pz
    have gain := (particle_alternating_weight w kc lp two three pz law ci step).mp wz
    have nz := (particle_alternating_hit w kc two three pz law).mpr ⟨x,e,ze,am_one_live w⟩
    refine ⟨Φ,test,diag,law,nz,gain,?_⟩
    intro Ψ alt blank weight
    obtain ⟨W',pw,other,_⟩ :=
      (particle_alternating_iff w kc lp two three select first second neg alt).mp blank
    exact particle_alternating_ratio w kc lp two three four pz law nz pw other oi ci step gain weight
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨Φ,lo⟩ := build o e F' zero (rc_null am_refl) oe hf
  obtain ⟨Ψ,hi⟩ := build e r G' one (count_one w) two hg
  have diff : ∀ Φ, Coupling Q e o t K Φ → live Φ →
      JointWeight Q e o K L e Φ → JointWeight Q e o K L r Φ → False :=
    fun _ test nz a b => ro_strict w (roc_next w two)
      (particle_alternating_single w kc lp two three test nz one pair a b)
  refine ⟨⟨Φ,Ψ,lo,hi,diff Φ lo.1 lo.2.2.2.1 lo.2.2.2.2.1,
    fun other => diff Ψ hi.1 hi.2.2.2.1 other hi.2.2.2.2.1⟩,?_⟩
  obtain ⟨Z',pz,ze,zf,_⟩ := particle_coupling_two w kc two three e e am_unit am_unit
  obtain ⟨Θ,test,diag,law,_⟩ := particle_alternating_lift w kc lp two three select first second neg pz
  have nz := (particle_alternating_hit w kc two three pz law).mpr ⟨e,e,ze,am_one_live w⟩
  exact ⟨Θ,test,diag,nz,fun _ _ => particle_alternating_mix w kc lp two three pz law ze zf⟩

#print axioms particle_alternating_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
