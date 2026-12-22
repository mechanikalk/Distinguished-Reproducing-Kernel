import ParticleMetricDual
import ParticleMetricMotion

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

/-- Transport the availability of a column expansion along a motion.
    The second argument can be arbitrary since it has a pullback. -/
theorem particle_metric_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (cl : TableAction L R') (uv : SectionMove R' U' V')
    (live : ∀ I', PowerSpace Q e o K r I' → ∃ a, ColumnPair Q e o K r U' I' a) :
    ∀ I', PowerSpace Q e o K r I' → ∃ a, ColumnPair Q e o K r V' I' a := by
  intro I' pi
  obtain ⟨J',pj,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl pi
  obtain ⟨a,ha⟩ := live J' pj
  have move : SectionMove R' J' I' := fun {_ _} xy z => pull _ _ z xy
  exact ⟨a,particle_metric_motion w kc lp two three ck uv move ha⟩

/-- Use the three unit readings to evaluate arbitrary quadratics.
    No assumption that the measured columns span the space is needed. -/
theorem particle_metric_full (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (cl : TableAction L R')
    (uv : SectionMove R' U' V') (vw : SectionMove R' V' W')
    (live : ∀ I', PowerSpace Q e o K r I' → ∃ a, ColumnPair Q e o K r U' I' a)
    (synth : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') :
    ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a := by
  intro H' I' ph pi
  have second := particle_metric_transport w kc lp two three ck cl uv live
  have third := particle_metric_transport w kc lp two three ck cl vw second
  obtain ⟨i,ui⟩ := live I' pi
  obtain ⟨j,vj⟩ := second I' pi
  obtain ⟨k,wk⟩ := third I' pi
  obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
  obtain ⟨c,hc⟩ := (particle_span w kc two three ph.1 z).1
  have ra := particle_section_aligned w kc ph.1 ha
  have rb := particle_section_aligned w kc ph.1 hb
  have rc := particle_section_aligned w kc ph.1 hc
  obtain ⟨_,_,_,_,eq⟩ := synth a b c ra rb rc
  obtain ⟨A,ai,_⟩ := am_total w ra i
  obtain ⟨B,bj,_⟩ := am_total w rb j
  obtain ⟨C,ck',_⟩ := am_total w rc k
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,bc⟩ := add B C
  obtain ⟨q,au⟩ := add A u
  have combined := particle_metric_add (particle_metric_scale ui ai)
    (particle_metric_add (particle_metric_scale vj bj) (particle_metric_scale wk ck') bc) au
  exact ⟨q,particle_metric_move combined (eq H' ph ha hb hc) am_refl⟩

#print axioms particle_metric_transport
#print axioms particle_metric_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
