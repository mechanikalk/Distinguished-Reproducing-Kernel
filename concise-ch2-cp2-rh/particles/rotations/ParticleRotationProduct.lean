import ParticleRotationArea
import ParticleRotationCycle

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

/-- Reading the area at just the two reference points detects
    the product of the two linear gains. -/
theorem particle_rotation_reciprocal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kt : TableAction K T') :
    let area := fun (T' : X → X → Prop) =>
      ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    let reciprocal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧ am_mul Q e o a b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    diagonal T' ∧ area T' ↔ reciprocal T' := by
  intro area diagonal reciprocal
  constructor
  · rintro ⟨⟨a,b,⟨h,ah,ax⟩,⟨j,bj,bx⟩,fa,gb⟩,keep⟩
    obtain ⟨u,eu⟩ := kt.total e
    obtain ⟨v,fv⟩ := kt.total f
    have ae := particle_factor_eigen w kc lp first kt ah ax fa eu
    have bf := particle_factor_eigen w kc lp second kt bj bx gb fv
    obtain ⟨c,ba,_⟩ := am_total w (ad_axis w bx) a
    have uv := area_scale_right w (wa_scale w (wa_unit w) ae (am_one_right w (ad_axis w ax))) bf ba
    have ce := wa_unique w uv (keep _ _ _ _ _ eu fv (wa_unit w))
    exact ⟨a,b,⟨h,ah,ax⟩,⟨j,bj,bx⟩,am_move w (aq_comm w ba (ad_axis w ax)) am_refl am_refl ce,fa,gb⟩
  rintro ⟨a,b,na,nb,ab,fa,gb⟩
  exact ⟨⟨a,b,na,nb,fa,gb⟩,fun _ _ _ _ _ xu yv xy => particle_closure_area w first second fa gb ab xu yv xy⟩

/-- Transport the ordered product and the cycle separately, then
    compare the restrictions on exactly the same motion. -/
theorem particle_rotation_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (phase : SixthPair Q e o a b)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (H' I' J' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let area := fun (T' : X → X → Prop) =>
      ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    let reciprocal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧ am_mul Q e o a b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    cycle H' I' J' → read H' I' J' → read I' J' H' → read J' H' I' →
    (∀ T' V', TableAction K T' → TableAction K V' →
      ((∀ x y z, T' x y → V' x z → ∀ t,
        (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
        Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g)))) →
    (∀ T', TableAction K T' → ∀ A' B' C', PowerSpace Q e o K r A' →
      PowerSpace Q e o K r B' → PowerSpace Q e o K r C' →
      SectionMove T' A' H' → SectionMove T' B' I' → SectionMove T' C' J' →
      ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
        AreaOutput Q e o f C' x p) ↔ area T') ∧
      (area T' → read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧
        TableAction L (AreaOutput Q e o f A') ∧ TableAction L (AreaOutput Q e o f B') ∧
        TableAction L (AreaOutput Q e o f C')) ∧
      (cycle A' B' C' ↔ diagonal T') ∧
      (cycle A' B' C' ∧ read A' B' C' ↔ reciprocal T')) := by
  intro cycle read area diagonal reciprocal orbit h i j lift T' kt A' B' C' pa pb pc ah bi cj
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  obtain ⟨law,act⟩ := particle_rotation_area w kc lp two three kt ph pi pj pa pb pc ah bi cj h.1 i.1 j.1 h.2
  have same := particle_rotation_cycle w kc lp two three neg phase pair first second pf pg kr kt fr gr
    ih ji hj pa pb pc ah bi cj lift
  have both := particle_rotation_reciprocal w kc lp first second kt
  refine ⟨law,?_,same,?_⟩
  · intro keep
    obtain ⟨aa,bb,cc⟩ := act keep
    exact ⟨⟨aa.1,law.mpr keep⟩,
      ⟨bb.1,particle_rephase_carry w kc lp kt keep bi cj ah i.2⟩,
      ⟨cc.1,particle_rephase_carry w kc lp kt keep cj ah bi j.2⟩,aa.2,bb.2,cc.2⟩
  constructor
  · rintro ⟨cy,hit⟩
    exact both.mp ⟨same.mp cy,law.mp hit.2⟩
  intro ok
  obtain ⟨dg,keep⟩ := both.mpr ok
  exact ⟨same.mpr dg,(act keep).1.1,law.mpr keep⟩

#print axioms particle_rotation_reciprocal
#print axioms particle_rotation_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
