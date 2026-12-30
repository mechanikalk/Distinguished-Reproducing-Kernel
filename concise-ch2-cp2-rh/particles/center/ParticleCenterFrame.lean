import ParticleCenterActions
import ParticleCenterCharacter
import ParticleCenterOffset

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

/-- Compare the central action with the product readings on the
    same witnessed frame. The quadratic census and the common cubic
    stabilizer are obtained independently before comparing their outputs. -/
theorem particle_center_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (td : am_mul Q e o t d e)
    (tp : am_mul Q e o t p r) (tn : am_mul Q e o t n g)
    (dn : IntrinsicSum Q d n o) (gap : IntrinsicSum Q e n p)
    (uu : am_mul Q e o u u v) (uv : am_mul Q e o u v e)
    (ue : ¬ SameRow Q u e) (ve : ¬ SameRow Q v e) (dist : ¬ SameRow Q u v)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s u ∨ SameRow Q s v) :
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
          (∀ R', (TableAction K R' ∧ SectionMove R' D' D' ∧ SectionMove R' U' U' ↔
            hs_central K R' ∧ hs_central L R' ∧
              ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ∧
            ((TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
              Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o u) ∨
                Equivalent R' (am_mul Q e o v))) ∧
          ∀ Φ, ProductReading Q e o K L Φ →
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
            ∀ j i z, Position Q e o K j i → Φ j i z →
              (∀ c, IntrinsicSum Q z c i ↔ am_mul Q e o t c j) ∧
              ∀ J', PowerSpace Q e o K j J' → (∃ y l, J' y l ∧ ¬ SameRow Q l o) →
                (∀ l, MotionGain Q e o (am_mul Q e o u) J' l ↔ rpow_at Q e o u j l) ∧
                (MotionGain Q e o (am_mul Q e o u) J' u ↔ IntrinsicSum Q z d i) ∧
                (MotionGain Q e o (am_mul Q e o u) J' v ↔ IntrinsicSum Q z p i) ∧
                (SectionMove (am_mul Q e o u) J' J' ↔ SameRow Q z i ∨ IntrinsicSum Q z e i) := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,dd',tu,tv,tw,sq,mix,other⟩ :=
    particle_composition_frame w kc lp two three neg opp ph tp tn
  have rn := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dn
  obtain ⟨made,select⟩ := particle_composition_select w kc lp two three four rn gap sq mix
  have actions := particle_center_classify w kc lp two three pair hf.1 hg.1 ha.1 hd.1 hu.1
    hf.2.2 hg.2.2 hd.2.2 hu.2.2 ff fa ga roots
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,ck,dk,back,dd',tu,tv,tw,sq,mix,other,made,actions,?_⟩
  intro Φ rule left right j i z pos value
  have expansion := (select Φ rule).mp ⟨left,right⟩
  have off := particle_center_offset w td dn ((expansion j i pos z).mp value)
  exact ⟨off,fun _ pf live => particle_center_character w kc two three four td tp uu uv ue ve dist
    pos pf live off⟩

#print axioms particle_center_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
