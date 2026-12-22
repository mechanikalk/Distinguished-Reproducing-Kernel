import ParticleCouplingBasis
import ParticleCouplingLift
import ParticleCouplingSelect
import ParticleCouplingHidden
import ParticleCouplingRigid
import ParticleCouplingMotion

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

/-- The mixed factorizations are distinct as tables of two inputs.
    Test them at the first frame vector and the common unit input. -/
theorem particle_coupling_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (hx : H' x e) (jx : J' x e) :
    OuterReading Q e o F' H' e x e ∧ OuterReading Q e o G' J' e x o ∧
      ¬ OuterReading Q e o G' J' e x e := by
  have base := particle_primitive_basis w
  have fe := (first e e).mpr base.2.1
  have go := (second e o).mpr base.2.2.2
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  refine ⟨⟨e,e,fe,hx,am_one_left⟩,⟨o,e,go,jx,am_zero_left⟩,?_⟩
  rintro ⟨a,b,ga,_,ab⟩
  exact am_one_live w ((am_zero w ab).mpr (.inl (particle_section_single w kc two three pg.1 ga go)))

/-- The return test, measured products and two-input classification
    all use the same two primitive readings. -/
theorem particle_coupling_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
          TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q l) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ R', (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
              Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨
                Equivalent R' (am_mul Q e o n)) ∧
          (OuterReading Q e o F' B' e x e ∧ OuterReading Q e o G' A' e x o ∧
            ¬ OuterReading Q e o G' A' e x e) ∧
          (OuterReading Q e o F' C' e x e ∧ OuterReading Q e o G' B' e x o ∧
            ¬ OuterReading Q e o G' B' e x e) ∧
          (∀ Φ, Coupling Q e o t K Φ ↔
            (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
            (∀ x, PowerSpace Q e o K r (Φ x))) ∧
          (∀ i F' u, PowerSpace Q e o K e F' → F' u e → SectionOrder Q e o K i →
            AxisWeight Q e o K L i F' →
            (∀ H', PowerSpace Q e o K r H' →
              Coupling Q e o t K (OuterReading Q e o F' H') ∧
              (∀ y, AxisWeight Q e o K L i (fun x z => OuterReading Q e o F' H' x y z)) ∧
              Equivalent (OuterReading Q e o F' H' u) H') ∧
            ∀ Φ, Coupling Q e o t K Φ →
              ((∀ y, AxisWeight Q e o K L i (fun x z => Φ x y z)) ↔
                ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o F' H' x)) ∧
                  ∀ J', PowerSpace Q e o K r J' →
                    (∀ x, Equivalent (Φ x) (OuterReading Q e o F' J' x)) → Equivalent H' J')) ∧
          (∃ x, IntrinsicSum Q e f x ∧ F' x e ∧ G' x e ∧
            ∀ a b c d i j, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              Aligned Q e d → Aligned Q e i → Aligned Q e j →
              ∃ Φ, Coupling Q e o t K Φ ∧ Φ e e a ∧ Φ e f b ∧ Φ e x c ∧
                Φ f e d ∧ Φ f f i ∧ Φ f x j ∧
                ∀ Ψ, Coupling Q e o t K Ψ → Ψ e e a → Ψ e f b → Ψ e x c →
                  Ψ f e d → Ψ f f i → Ψ f x j → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            PowerSpace Q e o K t (fun x z => Φ x x z) ∧
            (∀ x, Equivalent (Φ x) (CrossEvaluation Q e o F' G' (Φ e) (Φ f) x)) ∧
            ∃ a i j u v d b c, SectionChart Q e o f (Φ e) a i j o ∧
              SectionChart Q e o f (Φ f) u v d o ∧ IntrinsicSum Q i u b ∧ IntrinsicSum Q j v c ∧
              SectionChart Q e o f (fun x z => Φ x x z) a b c d) ∧
          (∀ D', PowerSpace Q e o K t D' ↔
            ∀ i j, Aligned Q e i → Aligned Q e j →
              ∃ Φ, Coupling Q e o t K Φ ∧ Equivalent (fun x z => Φ x x z) D' ∧
                (∃ a, SectionChart Q e o f (Φ e) a i j o) ∧
                ∀ Ψ, Coupling Q e o t K Ψ → Equivalent (fun x z => Ψ x x z) D' →
                  (∃ b, SectionChart Q e o f (Ψ e) b i j o) → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∀ Z', PowerSpace Q e o K e Z' →
            ∃ H' J', PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r J' ∧
              SectionProduct Q e o G' Z' H' ∧ SectionProduct Q e o F' Z' J') ∧
          (∀ R', TableAction K R' → TableAction L R' → ∀ Φ, Coupling Q e o t K Φ →
            ∃ Ψ, Coupling Q e o t K Ψ ∧ (∀ x y v z, R' y v → (Ψ x y z ↔ Φ x v z)) ∧
              ∀ i, (∀ v, AxisWeight Q e o K L i (fun x z => Φ x v z)) →
                ∀ y, AxisWeight Q e o K L i (fun x z => Ψ x y z)) ∧
          (∀ R', (TableAction K R' ∧ PreservesDiagonal Q e o t K R' ↔
            ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s)) ∧
            (TableAction K R' → PreservesDiagonal Q e o t K R' →
              ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q)) ∧
          (∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e f ∧ R' f e ∧
            ¬ PreservesDiagonal Q e o t K R' ∧
            (∀ x y z, R' x y → (A' x z ↔ C' y z)) ∧
            (∀ x y z, R' x y → (B' x z ↔ B' y z)) ∧
            (∀ x y z, R' x y → (C' x z ↔ A' y z))) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            ((∀ x, Φ x x o) ↔
              ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' (Φ e) ∧
                SectionProduct Q e o F' Z' (SectionScale Q e o g (Φ f)) ∧
                ∀ W', PowerSpace Q e o K e W' → SectionProduct Q e o G' W' (Φ e) →
                  SectionProduct Q e o F' W' (SectionScale Q e o g (Φ f)) → Equivalent Z' W')) ∧
          ∀ H' J', PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
          ((∀ x a b c d z, F' x a → G' x b → H' x c → J' x d →
            am_mul Q e o a c z → am_mul Q e o b d z) ↔
          ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' H' ∧
            SectionProduct Q e o F' Z' J' ∧ ∀ W', PowerSpace Q e o K e W' →
              SectionProduct Q e o G' W' H' → SectionProduct Q e o F' W' J' → Equivalent Z' W') := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,second,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,td,tu,tv,tw,sq,mix,other,read,actions⟩ :=
    particle_coupling_basis w kc lp two three four neg opp ph tp tl rl gap roots
  have select := particle_coupling_select w kc two three mm mn me ne diff actions
  have rigid := particle_coupling_rigid w kc lp two three select first second pair hf.1 hg.1 hf.2.2 hg.2.2
    hf.2.1 hg.2.1 ha.1 hb.1 hc.1 hu.1 hv.1 ff fg gg fb fc ga gb
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,second,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,td,tu,tv,tw,sq,mix,other,read,actions,
    particle_coupling_distinct w kc two three first second hb.2.2 ha.2.2,
    particle_coupling_distinct w kc two three first second hc.2.2 hb.2.2,
    select,particle_coupling_weight w kc lp two three four select,
    particle_coupling_six w kc lp two three select first second,?_,
    particle_coupling_lift w kc lp two three four select first second,?_,
    particle_coupling_pull w kc lp select,rigid,
    particle_coupling_swap w kc lp two three first second hf.1 hg.1 ha.1 hb.1 hc.1 ff fg gg rigid,
    particle_coupling_hidden w kc lp two three select first second neg,
    fun _ _ ph pj => particle_coupling_overlap w kc two three first second ph pj⟩
  · intro Φ test
    obtain ⟨pd,coefs⟩ := particle_coupling_diagonal w kc lp two three select first second test
    exact ⟨pd,particle_coupling_expand w kc lp two three select first second test,coefs⟩
  intro Z' pz
  obtain ⟨I',pi,gi⟩ := particle_product_make w kc two three hg.1 pz
  obtain ⟨J',pj,fj⟩ := particle_product_make w kc two three hf.1 pz
  exact ⟨I',J',pi,pj,gi,fj⟩

#print axioms particle_coupling_distinct
#print axioms particle_coupling_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
