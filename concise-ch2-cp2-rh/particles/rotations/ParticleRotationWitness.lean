import ParticleRotationProduct
import ParticleRotationOrder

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

/-- The first area map preserves every ordered product. The pulled
    readings cannot still be a cycle for the original motion. -/
theorem particle_rotation_witness (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (kr : TableAction K R') (ih : SectionMove R' I' H')
    (ei : I' e i) (ni : ¬ SameRow Q i o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J') :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let pulled := fun (T' H' I' J' A' B' C' : X → X → Prop) =>
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
      SectionMove T' A' H' ∧ SectionMove T' B' I' ∧ SectionMove T' C' J'
    let axis := fun (H' I' J' : X → X → Prop) =>
      (∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
        wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (AreaOutput Q e o f H') H' e ∧
      MotionGain Q e o (AreaOutput Q e o f H') I' g ∧ MotionGain Q e o (AreaOutput Q e o f H') J' g
    read H' I' J' → read I' J' H' → read J' H' I' →
    TableAction L (AreaOutput Q e o f H') → axis H' I' J' →
    (∃ u v i, Chain R' (AreaOutput Q e o f H') e u ∧ Chain (AreaOutput Q e o f H') R' e v ∧
      H' u i ∧ ¬ H' v i) ∧
    (∃ A' B' C', pulled (AreaOutput Q e o f H') H' I' J' A' B' C' ∧
      read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧ ¬ cycle A' B' C') := by
  intro cycle read pulled axis h i' j lh props
  obtain ⟨_,keep,gh,gi,_⟩ := props
  have kt := h.1
  obtain ⟨u,v,ru,rv,ui,nv⟩ := particle_rotation_order w (R':=R') (I':=I') kc two three neg ph ih kr kt gh gi ei ni
  have space := particle_power_space w kc lp r
  obtain ⟨A',pa,p⟩ := particle_space_pull space kt lh ph
  obtain ⟨B',pb,q⟩ := particle_space_pull space kt lh pi
  obtain ⟨C',pc,s⟩ := particle_space_pull space kt lh pj
  have ah : SectionMove (AreaOutput Q e o f H') A' H' := fun {_ _} xy t => p _ _ t xy
  have bi : SectionMove (AreaOutput Q e o f H') B' I' := fun {_ _} xy t => q _ _ t xy
  have cj : SectionMove (AreaOutput Q e o f H') C' J' := fun {_ _} xy t => s _ _ t xy
  obtain ⟨law,act⟩ := particle_rotation_area w kc lp two three kt ph pi pj pa pb pc ah bi cj h.1 i'.1 j.1 h.2
  obtain ⟨aa,bb,cc⟩ := act keep
  refine ⟨⟨u,v,i,ru,rv,ui,nv⟩,A',B',C',⟨pa,pb,pc,ah,bi,cj⟩,⟨aa.1,law.mpr keep⟩,
    ⟨bb.1,particle_rephase_carry w kc lp kt keep bi cj ah i'.2⟩,
    ⟨cc.1,particle_rephase_carry w kc lp kt keep cj ah bi j.2⟩,?_⟩
  rintro ⟨_,_,_,ba,_⟩
  exact nv (((particle_rotation_intertwine kr kt ih ah bi).mp ba e v u rv ru i).mpr ui)

#print axioms particle_rotation_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
