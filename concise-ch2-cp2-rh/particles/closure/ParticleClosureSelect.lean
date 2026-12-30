import ParticleClosureOrbit
import ParticleClosureNormalize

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

/-- No representative or scalar is supplied to the closure test.
    If a product is an area map at all, polarization forces
    cancellation. In the converse direction, derive the entire
    multiplication table before identifying the representative. -/
theorem particle_closure_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ u v z, R' u v → S' u z → IntrinsicSum Q v z u)
    (xy : R' x y) (xz : S' x z)
    (inv : ∀ u v, R' u v ↔ S' v u)
    (phases : SixthPair Q e o a b)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (gap : IntrinsicSum Q b h a) (norm : NormAt Q e o h t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f)
    (test : ∀ H' I', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → PowerSpace Q e o K r I' → SectionMove R' I' H' →
      (CyclicAxis Q e o r t K x y z R' T' H' ↔
        ∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
          AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ∧
      (CyclicAxis Q e o r t K x y z R' T' H' →
        ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)) :
    let law := fun (H' I' J' : X → X → Prop) =>
      (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
        (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
          AreaOutput Q e o f J' x u → am_mul Q e o h u p) ∧
        (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
          AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
        PowerSpace Q e o K r (SectionScale Q e o h J') ∧
        ∀ D', PowerSpace Q e o K r D' →
          ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) ↔
            Equivalent D' (SectionScale Q e o h J')) ∧
          ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) →
            ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c h)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let turn := fun (d : X) (H' : X → X → Prop) =>
      PowerSpace Q e o K r (SectionScale Q e o d H') ∧
        (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
        ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
          AreaOutput Q e o f (SectionScale Q e o d H') y z →
          AreaOutput Q e o f (SectionScale Q e o d H') z u →
          AreaOutput Q e o f (SectionScale Q e o d H') u v →
          SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
    ∀ H' I' J', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
      (CyclicAxis Q e o r t K x y z R' T' H' ↔
        ∃ D', PowerSpace Q e o K r D' ∧
          ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) ∧
      (CyclicAxis Q e o r t K x y z R' T' H' →
        law H' I' J' ∧ law I' J' H' ∧ law J' H' I' ∧
        ∃ d, Aligned Q e d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d h e ∧
          turn d H' ∧ turn d I' ∧ turn d J' ∧
          returns d H' I' J' ∧ returns d I' J' H' ∧ returns d J' H' I' ∧
          ∀ c, Aligned Q e c → ¬ SameRow Q c o →
            (returns c H' I' J' ↔ SameRow Q c d) ∧
            (returns c I' J' H' ↔ SameRow Q c d) ∧ (returns c J' H' I' ↔ SameRow Q c d)) := by
  intro law returns turn H' I' J' ph unit fixed pi pj ih ji hj
  have base := test H' I' ph unit fixed pi ih
  have complete : CyclicAxis Q e o r t K x y z R' T' H' →
      law H' I' J' ∧ law I' J' H' ∧ law J' H' I' := by
    intro axis
    obtain ⟨c,rc,fit⟩ := particle_tripod_form w kc two three mixed ef ph unit fixed
    exact particle_closure_orbit w kc lp two three neg ck dk back xy xz inv phases first second fr gr fs gs gap norm
      ph pi pj ih ji hj unit rc rc fit (base.2 axis)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro axis
    have found := (complete axis).1.2.2.2
    have ps := found.1
    exact ⟨SectionScale Q e o h J',ps,((found.2 _ ps).1).mpr (fun _ _ => Iff.rfl)⟩
  · rintro ⟨D',pd,compose⟩
    have cancel := particle_closure_symmetry w kc two three ph pi pd compose
    obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
    obtain ⟨v,ev,_⟩ := particle_area_total w kc two three pi e
    obtain ⟨p,up,_⟩ := particle_area_total w kc two three pi u
    obtain ⟨q,vq,_⟩ := particle_area_total w kc two three ph v
    exact base.1.mpr ⟨u,v,p,q,eu,ev,up,vq,cancel e u v p q eu ev up vq⟩
  intro axis
  obtain ⟨uv,vw,wu⟩ := complete axis
  exact ⟨uv,vw,wu,particle_closure_normalize w kc lp two three phases gap norm ph pi pj
    uv.1 vw.1 wu.1 uv.2.1 vw.2.1 wu.2.1⟩

#print axioms particle_closure_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
