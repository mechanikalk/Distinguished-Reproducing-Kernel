import ParticleMetricPair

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


/-- Changing the presentation of the second argument preserves the pairing. -/
theorem particle_metric_right_move (eq : Equivalent F' G')
    (val : ColumnPair Q e o K r H' F' a) : ColumnPair Q e o K r H' G' a := by
  intro R read scale add move
  exact val R (fun y C' b c col hit star => read y C' b c col ((eq y b).mp hit) star)
    scale add move

/-- The two sections have scalar readings separately, so their adjoints
    exist before addition, even when the readings cancel. -/
theorem particle_metric_right_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (val : ColumnPair Q e o K r H' (SectionAdd Q F' G') a) :
    ∃ b c, ColumnPair Q e o K r H' F' b ∧ ColumnPair Q e o K r H' G' c ∧
      IntrinsicSum Q b c a := by
  have add := (an_group w).reversible.toProbeSum.total
  refine val (fun C' d => ∃ b c, ColumnPair Q e o K r C' F' b ∧
    ColumnPair Q e o K r C' G' c ∧ IntrinsicSum Q b c d) ?_ ?_ ?_ ?_
  · rintro y C' i j col ⟨u,v,fu,gv,uv⟩ ij
    obtain ⟨b,_,ub,_⟩ := am_star_total w (particle_section_aligned w kc sf fu)
    obtain ⟨c,_,vc,_⟩ := am_star_total w (particle_section_aligned w kc sg gv)
    obtain ⟨_,bc⟩ := add b c
    have same := am_star_congr w (ap_star_add w ub vc uv bc) ij am_refl
    exact ⟨b,c,particle_metric_base col fu ub,particle_metric_base col gv vc,
      (ag_rows w am_refl am_refl same).mp bc⟩
  · rintro _ _ _ _ ⟨b,c,fb,gc,bc⟩ mul
    obtain ⟨_,sb,_⟩ := am_total w (ad_axis w mul) b
    obtain ⟨_,sc,_⟩ := am_total w (ad_axis w mul) c
    exact ⟨_,_,particle_metric_scale fb sb,particle_metric_scale gc sc,
      ag_distrib w bc sb sc mul⟩
  · rintro _ _ _ _ _ ⟨b,c,fb,gc,bc⟩ ⟨u,v,fu,gv,uv⟩ sum
    obtain ⟨_,bu⟩ := add b u
    obtain ⟨_,cv⟩ := add c v
    exact ⟨_,_,particle_metric_add fb fu bu,particle_metric_add gc gv cv,
      raq_medial w bc uv bu cv sum⟩
  rintro _ _ _ _ ⟨b,c,fb,gc,bc⟩ eq same
  exact ⟨b,c,particle_metric_move fb eq am_refl,particle_metric_move gc eq am_refl,
    (ag_rows w am_refl am_refl same).mp bc⟩

/-- A right multiplier acts by its adjoint on the resulting scalar. -/
theorem particle_metric_right_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (star : am_star Q e o s t)
    (val : ColumnPair Q e o K r H' (SectionScale Q e o s F') a) :
    ∃ b, ColumnPair Q e o K r H' F' b ∧ am_mul Q e o t b a := by
  have rt := am_star_axis w (am_star_rev w star)
  refine val (fun C' d => ∃ b, ColumnPair Q e o K r C' F' b ∧ am_mul Q e o t b d)
    ?_ ?_ ?_ ?_
  · rintro y C' i j col ⟨u,fu,su⟩ ij
    obtain ⟨b,_,ub,_⟩ := am_star_total w (particle_section_aligned w kc sf fu)
    obtain ⟨_,tb,_⟩ := am_total w rt b
    have same := am_star_congr w (particle_grade_star_mul w star ub su tb) ij am_refl
    exact ⟨b,particle_metric_base col fu ub,am_move w tb am_refl am_refl same⟩
  · rintro _ _ _ _ ⟨b,fb,tb⟩ mul
    obtain ⟨_,ub,_⟩ := am_total w (ad_axis w mul) b
    exact ⟨_,particle_metric_scale fb ub,particle_trace_commute w tb ub mul⟩
  · rintro _ _ _ _ _ ⟨b,fb,tb⟩ ⟨c,fc,tc⟩ sum
    obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
    obtain ⟨_,td,_⟩ := am_total w rt d
    exact ⟨d,particle_metric_add fb fc bc,
      am_move w td am_refl am_refl ((an_group w).single (ag_distrib w bc tb tc td) sum)⟩
  rintro _ _ _ _ ⟨b,fb,tb⟩ eq same
  exact ⟨b,particle_metric_move fb eq am_refl,am_move w tb am_refl am_refl same⟩

#print axioms particle_metric_right_move
#print axioms particle_metric_right_sum
#print axioms particle_metric_right_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
