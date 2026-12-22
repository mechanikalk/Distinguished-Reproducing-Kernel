import ParticleMeanProduct
import ParticleMeanLive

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

/-- The inverse of the observed mean is the only multiplier
    giving unit mean. The zero multiplier is included in this test. -/
theorem particle_mean_inverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b)
    (ph : PowerSpace Q e o K r H')
    (mj : CyclicMean Q e o t x y z H' j)
    (nj : ¬ SameRow Q j o) (vj : am_mul Q e o v j e)
    (b : X) (rb : Aligned Q e b) :
    CyclicMean Q e o t x y z (SectionScale Q e o b H') e ↔ SameRow Q b v := by
  constructor
  · intro unit
    obtain ⟨c,bj,_⟩ := am_total w rb j
    obtain ⟨_,_,row⟩ := means _ ((particle_power_space w kc lp r).2.1.1 b _ rb ph)
    have ce := am_trans ((row c).mp (times H' j b c mj bj)) (am_rev ((row e).mp unit))
    exact particle_action_cancel w nj (am_move w bj am_refl am_refl ce) vj
  exact fun eq => times _ j b e mj (am_move w vj (am_rev eq) am_refl am_refl)

/-- A verified inverse transports both comparisons to a
    representative of unit mean. -/
theorem particle_mean_adjust (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    ∀ H' j v, valid H' → CyclicMean Q e o t x y z H' j → am_mul Q e o v j e →
      passes (scale v H') := by
  intro scale valid passes H' j v
  rintro ⟨ph,closed,act⟩ mj vj
  have rv := ad_axis w vj
  have jv := am_reverse w vj
  have rj := ad_axis w jv
  have nj : ¬ SameRow Q j o := fun h => am_one_live w ((am_zero w vj).mpr (.inr h))
  have rescale := (particle_power_space w kc lp r).2.1.1
  have pv := rescale v _ rv ph
  obtain ⟨s,rs,ck⟩ := act
  have ns := particle_mean_nonzero w kc lp two three ph rs ck
  obtain ⟨a,sj,_⟩ := am_total w rs j
  have ra := am_closed w sj rj
  have na : ¬ SameRow Q a o := fun ao => ((am_zero w sj).mp ao).elim ns nj
  have av := am_compose w sj jv (am_one_right w rs)
  have eq := particle_mean_scale w rv av H'
  exact ⟨pv,times H' j v e mj vj,particle_mean_product w kc lp two three ph rv closed,
    a,ra,na,(particle_mean_action w kc lp two three (rescale a _ ra pv) eq ck).1⟩

/-- Derive both live quantities before taking any inverse. No
    conclusion from the unit-mean classification enters this proof. -/
theorem particle_mean_normalize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    ∀ H', valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
      am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
      (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
      passes (scale v H') := by
  intro scale valid passes H' hit
  obtain ⟨ph,closed,act⟩ := hit
  have live := particle_mean_live w kc lp two three neg mn first second kr ab fr gr aa bb mixed ph closed act
  obtain ⟨j,rj,row⟩ := means H' ph
  have nj : ¬ SameRow Q j o := fun jo => live ((row o).mpr (am_rev jo))
  have mj := (row j).mpr am_refl
  obtain ⟨v,rv,nv,_,_,vj,_⟩ := am_inverse w rj nj
  exact ⟨j,v,rj,nj,rv,nv,vj,row,
    particle_mean_inverse w kc lp means times ph mj nj vj,
    particle_mean_adjust w kc lp two three times H' j v ⟨ph,closed,act⟩ mj vj⟩

#print axioms particle_mean_inverse
#print axioms particle_mean_adjust
#print axioms particle_mean_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
