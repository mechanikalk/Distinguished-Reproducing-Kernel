import ParticleClosureExact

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

/-- Four evaluations return the original row. Two evaluations
    return that row only at zero. -/
theorem particle_closure_four (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (ph : PowerSpace Q e o K r H')
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)
    (dh : am_mul Q e o d h e) :
    PowerSpace Q e o K r (SectionScale Q e o d H') ∧
      (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
      ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
        AreaOutput Q e o f (SectionScale Q e o d H') y z →
        AreaOutput Q e o f (SectionScale Q e o d H') z u →
        AreaOutput Q e o f (SectionScale Q e o d H') u v →
        SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o) := by
  have turn := particle_closure_turn w kc lp two three phases gap norm ph square dh
  refine ⟨(particle_power_space w kc lp r).2.1.1 d H' (ad_axis w dh) ph,turn,?_⟩
  intro x y z u v xy yz zu uv
  have xz := turn x y z xy yz
  have zv := turn z u v zu uv
  exact ⟨an_unique w zv (an_swap w xz),
    ⟨fun zx => (an_fixed w xz).mp (am_rev zx),fun xo => am_rev ((an_fixed w xz).mpr xo)⟩⟩

/-- Simultaneous reproduction in all three orders determines one
    common normalization. Each cyclic pair separately recovers it. -/
theorem particle_closure_normalize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (uu : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) (vv : ∀ a u s, AreaOutput Q e o f I' a u → AreaOutput Q e o f I' u s → am_mul Q e o t a s)
    (ww : ∀ a u s, AreaOutput Q e o f J' a u → AreaOutput Q e o f J' u s → am_mul Q e o t a s)
    (uv : ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p)
    (vw : ∀ x y p u, AreaOutput Q e o f J' x y → AreaOutput Q e o f I' y p →
      AreaOutput Q e o f H' x u → am_mul Q e o h u p)
    (wu : ∀ x y p u, AreaOutput Q e o f H' x y → AreaOutput Q e o f J' y p →
      AreaOutput Q e o f I' x u → am_mul Q e o h u p) :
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
    ∃ d, Aligned Q e d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d h e ∧
      turn d H' ∧ turn d I' ∧ turn d J' ∧
      returns d H' I' J' ∧ returns d I' J' H' ∧ returns d J' H' I' ∧
      ∀ c, Aligned Q e c → ¬ SameRow Q c o →
        (returns c H' I' J' ↔ SameRow Q c d) ∧
        (returns c I' J' H' ↔ SameRow Q c d) ∧ (returns c J' H' I' ↔ SameRow Q c d) := by
  intro returns turn
  have rh := az_diff_axis w phases.1 (ad_axis w phases.2.2) gap
  have nh : ¬ SameRow Q h o := by
    obtain ⟨_,_,hc⟩ := norm
    exact fun ho => roc_live w (rc_succ (count_one w) two) three ((am_zero w hc).mpr (.inl ho))
  obtain ⟨d,rd,nd,_,hd,dh,_⟩ := am_inverse w rh nh
  refine ⟨d,rd,nd,dh,
    particle_closure_four w kc lp two three phases gap norm ph uu dh,
    particle_closure_four w kc lp two three phases gap norm pi vv dh,
    particle_closure_four w kc lp two three phases gap norm pj ww dh,
    (particle_closure_exact w kc lp two three ph pi pj ww uv rd nd).mpr dh,
    (particle_closure_exact w kc lp two three pi pj ph uu vw rd nd).mpr dh,
    (particle_closure_exact w kc lp two three pj ph pi vv wu rd nd).mpr dh,?_⟩
  intro c rc nc
  have unique : am_mul Q e o c h e ↔ SameRow Q c d :=
    ⟨fun ch => (am_cancel w nh (am_reverse w ch) hd).mpr am_refl,
      fun cd => am_move w dh (am_rev cd) am_refl am_refl⟩
  exact ⟨Iff.trans (particle_closure_exact w kc lp two three ph pi pj ww uv rc nc) unique,
    Iff.trans (particle_closure_exact w kc lp two three pi pj ph uu vw rc nc) unique,
    Iff.trans (particle_closure_exact w kc lp two three pj ph pi vv wu rc nc) unique⟩

#print axioms particle_closure_four
#print axioms particle_closure_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
