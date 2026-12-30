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

/-- The column at the label of a primitive reading transforms
    with the square of that reading's gain. -/
theorem particle_metric_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (label : ∀ x c, F' x c ↔ ap_value Q e o x y c)
    (col : QuadraticColumn Q e o K r y H')
    (gain : MotionGain Q e o R' F' a) (aa : am_mul Q e o a a m) :
    MotionGain Q e o R' H' m := by
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  intro u v i j uv hu hv
  obtain ⟨b,uy,_⟩ := ap_total w u y
  obtain ⟨c,vy,_⟩ := ap_total w v y
  have ab := gain u v b c uv ((label u b).mpr uy) ((label v c).mpr vy)
  obtain ⟨p,bb,_⟩ := am_total w uy.1 b
  obtain ⟨q,cc,_⟩ := am_total w vy.1 c
  obtain ⟨_,tp,_⟩ := am_total w rt p
  obtain ⟨_,tq,_⟩ := am_total w rt q
  have first := particle_metric_value w kc two three col uy bb tp
  have second := particle_metric_value w kc two three col vy cc tq
  exact am_move w (raq_cross w tp (aq_quad w ab ab aa bb cc) tq) am_refl
    (particle_section_single w kc two three col.1.1 first hu)
    (particle_section_single w kc two three col.1.1 second hv)

/-- In the same frame the two endpoint columns and the mixed
    product are pairwise perpendicular. The complementary motion
    preserves their individual lines. -/
theorem particle_metric_weights (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pb : PowerSpace Q e o K r B') (fg : SectionProduct Q e o F' G' B')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (mean : ∀ c, ColumnPair Q e o K r B' B' c → am_mul Q e o s c e) :
    ∃ I' J' c, QuadraticColumn Q e o K r e I' ∧ QuadraticColumn Q e o K r f J' ∧
      MotionGain Q e o R' I' m ∧ MotionGain Q e o R' J' n ∧
      ColumnPair Q e o K r I' I' t ∧ ColumnPair Q e o K r J' J' t ∧
      ColumnPair Q e o K r B' B' c ∧ am_mul Q e o s c e ∧
      ColumnPair Q e o K r I' J' o ∧ ColumnPair Q e o K r J' I' o ∧
      ColumnPair Q e o K r I' B' o ∧ ColumnPair Q e o K r B' I' o ∧
      ColumnPair Q e o K r J' B' o ∧ ColumnPair Q e o K r B' J' o := by
  obtain ⟨I',ci,_⟩ := particle_metric_column w kc two three e
  obtain ⟨J',cj,_⟩ := particle_metric_column w kc two three f
  obtain ⟨c,bc⟩ := all B' B' pb pb
  have tt := rc_self w (rc_succ (rc_succ (count_one w) two) three)
  have rt := am_star_axis w tt
  obtain ⟨_,ee,ff,ef⟩ := particle_primitive_basis w
  have fe := ap_swap w ef am_star_zero
  have ti := particle_metric_value w kc two three ci ee am_one_left (am_one_right w rt)
  have tj := particle_metric_value w kc two three cj ff am_one_left (am_one_right w rt)
  have fi := particle_metric_value w kc two three ci fe am_zero_left (am_zero_right w rt)
  have ej := particle_metric_value w kc two three cj ef am_zero_left (am_zero_right w rt)
  obtain ⟨u,bu⟩ := (particle_span w kc two three pb.1 e).1
  obtain ⟨v,bv⟩ := (particle_span w kc two three pb.1 f).1
  have eu := fg e e o u ((first e e).mpr ee) ((second e o).mpr ef) bu
  have fv := fg f o e v ((first f o).mpr fe) ((second f e).mpr ff) bv
  have be := particle_section_rows w kc pb.1 bu (am_congr w eu am_one_left am_refl am_refl)
  have bf := particle_section_rows w kc pb.1 bv (am_congr w fv am_zero_left am_refl am_refl)
  have rev : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ColumnPair Q e o K r H' I' o → ColumnPair Q e o K r I' H' o := by
    intro H' I' ph pi hi
    obtain ⟨d,ih⟩ := all I' H' pi ph
    have star := particle_metric_hermitian w kc lp two three hi ih
    exact particle_metric_move ih (fun _ _ => Iff.rfl) (am_star_congr w star am_star_zero am_refl)
  have ib := particle_metric_base ci be am_star_zero
  have jb := particle_metric_base cj bf am_star_zero
  exact ⟨I',J',c,ci,cj,particle_metric_gain w kc two three first ci fr aa,
    particle_metric_gain w kc two three second cj gr bb,particle_metric_base ci ti tt,
    particle_metric_base cj tj tt,bc,mean c bc,particle_metric_base ci ej am_star_zero,
    particle_metric_base cj fi am_star_zero,ib,rev I' B' ci.1 pb ib,jb,rev J' B' cj.1 pb jb⟩

#print axioms particle_metric_gain
#print axioms particle_metric_weights
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
