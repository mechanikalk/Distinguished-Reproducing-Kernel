import ParticleMetricMean
import ParticleMetricHermitian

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


/-- The orbit mean is six times the pairing against the mixed section.
    This also covers sections with vanishing cyclic sum. -/
theorem particle_metric_reading (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (six : IntrinsicSum Q t t s) (st : am_mul Q e o s t j)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q A' (SectionAdd Q B' C')) (SectionScale Q e o j D'))
    (pd : PowerSpace Q e o K r D') (pi : PowerSpace Q e o K r I')
    (pair : ColumnPair Q e o K r I' D' a) (mean : CyclicMean Q e o t x y z I' b) :
    am_mul Q e o s a b := by
  have cr := rc_succ (count_one w) two
  have tt := rc_self w (rc_succ cr three)
  have rt := am_star_axis w tt
  have jj := particle_grade_star_mul w (ap_star_add w tt tt six six) tt st st
  have rj := am_star_axis w jj
  obtain ⟨c,rev⟩ := all D' I' pd pi
  have ac := particle_metric_hermitian w kc lp two three pair rev
  obtain ⟨_,tb,_⟩ := am_total w rt b
  obtain ⟨_,sum,star⟩ := particle_metric_mean_sum w kc ca cb cc eq pi mean tb
  obtain ⟨_,jc,_⟩ := am_total w rj c
  have same := particle_metric_single w kc lp two three all pi (particle_metric_scale rev jc) sum
  obtain ⟨_,ja,_⟩ := am_total w rj a
  have agree := am_star_congr w (am_star_rev w (particle_grade_star_mul w jj ac ja jc))
    (am_star_rev w star) same
  obtain ⟨_,sa,_⟩ := am_total w (ad_axis w st) a
  have tsa := particle_reassociate w (aq_comm w st rt) sa ja
  exact am_move w sa am_refl am_refl ((am_cancel w (roc_live w cr three) tsa tb).mpr agree)

#print axioms particle_metric_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
