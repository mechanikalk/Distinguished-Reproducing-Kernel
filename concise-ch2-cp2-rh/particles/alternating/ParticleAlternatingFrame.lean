import ParticleAlternatingClass
import ParticleAlternatingCenter
import ParticleAlternatingRead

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

/-- Recover the two unit-probed readings in the very same frame as
    the area tests. No measurement rule enters the response tests. -/
theorem particle_alternating_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ Φ Ψ, AreaProduct Q e o f Φ F' → AreaProduct Q e o f Ψ G' →
        ∀ T', (TableAction K T' ∧ JointGain Q e o T' Φ e ∧ JointGain Q e o T' Ψ e) ↔
          (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H')) ∧
      (∀ T', (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H') ↔
        Equivalent T' (am_mul Q e o e) ∨ Equivalent T' (am_mul Q e o m) ∨
          Equivalent T' (am_mul Q e o n)) ∧
      (∀ Φ, Coupling Q e o t K Φ ↔
          (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
          (∀ x, PowerSpace Q e o K r (Φ x))) ∧
      (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
        (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
        ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∀ R', TableAction K R' → ∃ d, PlaneDet Q e o f R' d ∧ NormAt Q e o d e ∧
        (∀ c, PlaneDet Q e o f R' c → SameRow Q c d) ∧
        ∀ x y u v a b, R' x u → R' y v → wa Q e f o x y a →
          am_mul Q e o d a b → wa Q e f o u v b) ∧
      (∃ s, Turn Q e o s) ∧
      (∀ s, Turn Q e o s → ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' s) ∧
      (∀ Φ, Coupling Q e o t K Φ →
        ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
          ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
        (∀ s, (∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) ↔
          Aligned Q e s ∧ ∀ x y, Φ x y o) ∧
        (∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
          ∀ h, rpow_at Q e o s t h → JointGain Q e o R' Φ h) ∧
        ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) → ∀ j, SectionOrder Q e o K j →
          ((∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
            ∀ h, rpow_at Q e o s j h → JointGain Q e o R' Φ h) ↔ SameRow Q j t)) ∧
        ∀ Z', PowerSpace Q e o K e Z' → AreaProduct Q e o f Φ Z' →
          (∀ R' d h k, TableAction K R' → PlaneDet Q e o f R' d →
            Aligned Q e h → am_mul Q e o d h k →
            (MotionGain Q e o R' Z' h ↔ JointGain Q e o R' Φ k)) ∧
          (∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
            (AxisWeight Q e o K L i Z' ↔ JointWeight Q e o K L j Φ)) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) ↔ ∃ y b, Z' y b ∧ ¬ SameRow Q b o) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
            (∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' → R' e e →
              AxisPhase Q e o R' s → ((∃ h, JointGain Q e o R' Φ h) ↔
                JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
            ∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
              (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨
              (SameRow Q i r ∧ JointWeight Q e o K L r Φ)))) ∧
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
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,second,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,td,tu,tv,tw,sq,mix,other,read,actions⟩ :=
    particle_coupling_basis w kc lp two three four neg opp ph tp tl rl gap roots
  have select := particle_coupling_select w kc two three mm mn me ne diff actions
  obtain ⟨allowed,law⟩ := particle_alternating_read w kc lp two three four neg tl rl gap sq mix
  exact ⟨x,F',G',A',B',R',S',pair,first,second,hf,hg,ha.1,hb.1,ff,fg,ck,dk,back,
    sq,mix,allowed,law,
    fun _ _ => particle_alternating_center w kc lp two three pair hf.1 hg.1 roots actions,actions,select,
    particle_alternating_class w kc lp two three four select first second neg hf hg⟩

#print axioms particle_alternating_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
