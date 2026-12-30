import ParticleClosureShift
import ParticleClosureProduct
import ParticleClosureRotate
import ParticleClosureTable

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

/-- The ordered law and the measured multiplier persist all the
    way around the orbit. No symmetry exchanging the frame is
    needed for this step once the square is known. -/
theorem particle_closure_orbit (w : rw_marked Q e o f M D₀ P)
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
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (unit : CyclicMean Q e o t x y z H' e)
    (ri : Aligned Q e i) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o)
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) :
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
    law H' I' J' ∧ law I' J' H' ∧ law J' H' I' := by
  intro law
  have area : ∀ x y u v d, R' x u → R' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fr gr phases.2.2
  have rev : ∀ x y u v d, S' x u → S' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fs gs (am_reverse w phases.2.2)
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,ii⟩ := sum i i
  obtain ⟨_,kk⟩ := sum k k
  have shift := particle_closure_shift w kc two three first second fr gr fs gs gap ph ri rk fit ii kk
  have uv := particle_closure_product w kc lp two three phases gap norm ck dk inv back area rev ih ji hj
    ph shift square
  obtain ⟨vv,vw⟩ := particle_closure_rotate w kc lp ck dk inv area ih ji hj square uv
  obtain ⟨ww,wu⟩ := particle_closure_rotate w kc lp ck dk inv area ji hj ih vv vw
  have rh := az_diff_axis w phases.1 (ad_axis w phases.2.2) gap
  have cycle := (particle_cyclic_mean w kc lp two three neg ck dk back xy xz).2.1
  have mi := (cycle I' H' ph ih e).mpr unit
  have mj := (cycle J' I' pi ji e).mpr mi
  exact ⟨particle_closure_table w kc lp two three neg ck dk back xy xz ph pi pj rh mj square uv,
    particle_closure_table w kc lp two three neg ck dk back xy xz pi pj ph rh unit vv vw,
    particle_closure_table w kc lp two three neg ck dk back xy xz pj ph pi rh mi ww wu⟩

#print axioms particle_closure_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
