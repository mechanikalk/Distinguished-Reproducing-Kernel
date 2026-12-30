import ParticleCompositionFrame
import ParticleCompositionCenter
import ParticleCompositionNeutral
import ParticleCompositionMirror
import ParticleCompositionCubes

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

/-- Existence and comparison for the same motions, primitive sections,
    product graphs and unit. All the alternative valuations range over
    the full domain of attained reports. -/
theorem particle_composition_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (td : am_mul Q e o t d e) (tp : am_mul Q e o t p r) (tn : am_mul Q e o t n g)
    (dn : IntrinsicSum Q d n o) (gap : IntrinsicSum Q e n p)
    (balance : ∀ a b, (IntrinsicSum Q e b a ∧ ∃ c, IntrinsicSum Q b b c ∧ IntrinsicSum Q a c o) ↔
      SameRow Q a p ∧ SameRow Q b n) :
    ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
      TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
      TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q n) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q n) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
        (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
        (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
      ∀ Φ, ProductReading Q e o K L Φ →
        (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
          (Φ t e o ∧ ∀ a b, Φ e o a → Φ e e b → IntrinsicSum Q e a b)) ∧
        (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
          ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) ∧
        (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) →
        (Φ o o o ∧ Φ e o n ∧ Φ e e p ∧
        (∃ m v, IntrinsicSum Q n n m ∧ IntrinsicSum Q p p v ∧
          Φ r o m ∧ Φ r e d ∧ Φ r r v ∧ IntrinsicSum Q p m o ∧ IntrinsicSum Q n d o) ∧
        Φ t o g ∧ Φ t e o ∧ Φ t r e ∧ Φ t t r ∧
        (∀ j i, Position Q e o K j i →
          (Φ j i o ↔ (SameRow Q j o ∧ SameRow Q i o) ∨ (SameRow Q j t ∧ SameRow Q i e)))) ∧
        (∀ j i F', Position Q e o K j i → PowerSpace Q e o K j F' →
          AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          ∃ m, Position Q e o K j m ∧ IntrinsicSum Q i m j ∧
            (∀ a b, Φ j i a → Φ j m b → ∀ c, IntrinsicSum Q a b c ↔ am_mul Q e o d j c) ∧
            ∀ T', ReverseReading K L T' → (∀ x y, T' x y → K x y e ∧ L x y e) →
              ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o T' F' G' ∧
                (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L m G') ∧
        (∀ i F', Position Q e o K t i → PowerSpace Q e o K t F' →
          AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          (∀ z, Φ t i z ↔ IntrinsicSum Q e z i) ∧
          ((SameRow Q i o ∧ Φ t i g ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h) ∨
           (SameRow Q i e ∧ Φ t i o ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
           (SameRow Q i r ∧ Φ t i e ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
           (SameRow Q i t ∧ Φ t i r ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h)))) := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,dd',tu,tv,tw,sq,mix,other⟩ :=
    particle_composition_frame w kc lp two three neg opp ph tp tn
  have rn := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dn
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,dd⟩ := add d d
  obtain ⟨u,tm,_⟩ := am_total w (ad_axis w td) m
  have ur := (an_group w).single (ag_distrib w dd td td tm) two
  have mp := (am_cancel w (roc_live w (rc_succ (count_one w) two) three) tm tp).mpr ur
  have np := az_rotate w (an_swap w dn) ((ag_rows w am_refl am_refl mp).mp dd)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1
  obtain ⟨existsRule,selected⟩ := particle_composition_select w kc lp two three four rn gap sq mix
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,dd',tu,tv,tw,sq,mix,other,existsRule,?_⟩
  intro Φ rule
  have compare := selected Φ rule
  have center := particle_composition_center w kc lp two three four gap balance rule
  have dom := particle_line_domain w kc two three four
  have lo : Position Q e o K e o := (dom _ _).mpr (.inr (.inl ⟨am_refl,.inl am_refl⟩))
  have hi : Position Q e o K e e := (dom _ _).mpr (.inr (.inl ⟨am_refl,.inr am_refl⟩))
  refine ⟨⟨?_,?_⟩,compare,?_⟩
  · rintro ⟨a1,a2⟩
    exact center.mpr ⟨(a1 n).mpr ((sq n).mpr am_refl),(a2 p).mpr ((mix p).mpr am_refl)⟩
  · intro measured
    obtain ⟨left,right⟩ := center.mp measured
    exact ⟨fun z => ⟨fun hz => (sq z).mpr (particle_composition_single rule lo hz left),
      fun hz => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ((sq z).mp hz)) left⟩,
      fun z => ⟨fun hz => (mix z).mpr (particle_composition_single rule hi hz right),
      fun hz => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ((mix z).mp hz)) right⟩⟩
  intro measured
  have vals := compare.mp measured
  exact ⟨particle_composition_neutral w kc two three four neg tn tp td rn gap np dn rule vals,
    particle_composition_mirror w kc lp two three four rn gap np vals,
    particle_composition_cubes w kc lp two three four neg tn rn ck dk hd hu hv hw dd' tu tv tw vals⟩

#print axioms particle_composition_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
