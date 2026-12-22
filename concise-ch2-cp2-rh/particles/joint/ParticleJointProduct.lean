import ParticleTraceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two reciprocal first-order responses produce a fixed quadratic.
    No normalization of the factors is needed. If each vanishes where
    the other is live, their two inputs add to a common live input. -/
theorem particle_joint_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (lf : ∃ x z, F' x z ∧ ¬ SameRow Q z o) (lg : ∃ x z, G' x z ∧ ¬ SameRow Q z o)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b) :
    ∃ H', PowerSpace Q e o K r H' ∧ H' o o ∧
      (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧ SectionMove R' H' H' := by
  obtain ⟨H',ph',prod⟩ := particle_product_make w kc two three pf pg
  obtain ⟨u,first⟩ := (particle_primitive_label w kc two three).mp pf
  obtain ⟨v,second⟩ := (particle_primitive_label w kc two three).mp pg
  have ho := (particle_orbit_product_zero w kc two three pf.1 pg.1 ph'.1 prod o).mpr
    (.inl ((first o o).mpr (ap_zero w u)))
  refine ⟨H',ph',ho,?_,?_⟩
  · have live : ∀ x i j, F' x i → G' x j → (¬ SameRow Q i o) → (¬ SameRow Q j o) →
        ∃ z, H' x z ∧ ¬ SameRow Q z o := by
      intro x i j fi gj ni nj
      obtain ⟨z,hz⟩ := (particle_span w kc two three ph'.1 x).1
      exact ⟨z,hz,aq_live w (prod x i j z fi gj hz) ni nj⟩
    obtain ⟨x,i,fx,ni⟩ := lf
    obtain ⟨y,j,gy,nj⟩ := lg
    obtain ⟨p,gx⟩ := (particle_span w kc two three pg.1 x).1
    rcases ro_cases w p with po|np
    · obtain ⟨q,fy⟩ := (particle_span w kc two three pf.1 y).1
      rcases ro_cases w q with qo|nq
      · obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
        have iq : IntrinsicSum Q i q i := (rc_add_zero w qo).mpr am_refl
        have jp : IntrinsicSum Q j p j := (rc_add_zero w po).mpr am_refl
        have fz := (first z i).mpr (ap_add w ((first x i).mp fx) ((first y q).mp fy) xy iq)
        have gz := (second z j).mpr
          (ap_add w ((second x p).mp gx) ((second y j).mp gy) xy (an_swap w jp))
        exact ⟨z,live z i j fz gz ni nj⟩
      exact ⟨y,live y q j fy gy nq nj⟩
    exact ⟨x,live x i p fx gx ni np⟩
  have gain := particle_trace_gain_product w kc two three pf.1 pg.1 prod fr gr ph.2.2
  intro x y xy z
  constructor
  · intro hx
    obtain ⟨i,hy⟩ := (particle_span w kc two three ph'.1 y).1
    exact particle_section_rows w kc ph'.1 hy
      (am_congr w (gain x y z i xy hx hy) am_one_left am_refl am_refl)
  intro hy
  obtain ⟨i,hx⟩ := (particle_span w kc two three ph'.1 x).1
  exact particle_section_rows w kc ph'.1 hx
    (am_congr w am_one_left (gain x y i z xy hx hy) am_refl am_refl)

#print axioms particle_joint_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
