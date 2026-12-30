import ParticleSquareAffine
import ParticleSquareMotion
import ParticleSquareComplete
import ParticleSquareExchange
import ParticleSquareOutside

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

/-- Detect primitive readings among arbitrary compact sections.
    For actual partners, a compact square, a blank at the origin and
    one unit comparison determine exact reconstruction. Every pair
    giving reconstruction is related by a unique common motion. -/
theorem particle_square_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k H g 𝓣,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧ IntrinsicSum Q e g o ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      (∀ H', SectionSpan Q e o (fun _ => True) K H' →
        ((∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o H' H' G') ↔
          ∃ a u, H' o a ∧
            (∀ x y z, ap_value Q e o x u y → H' x z → IntrinsicSum Q a y z) ∧
            ∀ b v, H' o b → (∀ x y z, ap_value Q e o x v y → H' x z → IntrinsicSum Q b y z) →
              SameRow Q a b ∧ SameRow Q u v)) ∧
      (∀ F', SectionSpan Q e o (fun _ => True) K F' →
        ((F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
          ∃ u, ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
        ((F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
          OperatorGain Q e o 𝓣 H F') ∧
        ((F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
          ∃ 𝒮, VariableAtom Q e o K L 𝒮 ∧ (¬ ProductMember Q e o K L 𝒮) ∧ 𝒮 F') ∧
        ((∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          ((F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
            ((∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
              TwoPartnerLines Q e o K L F' ∧ ¬ KeepsPartnerLine Q e o K L F')))) ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        (∃ F' G', PairResolution Q e o F' G' ∧ PartnerRead Q e o R' F' G' ∧
          F' e e ∧ G' e o ∧ ¬ ∃ a, SectionRatio Q e o F' G' a) ∧
        (∃ F' G', PowerSpace Q e o K r F' ∧ F' e e ∧ F' o o ∧
          SectionSpan Q e o (fun _ => True) K G' ∧ PartnerRead Q e o R' F' G' ∧ G' e o ∧
          (¬ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
          ¬ ∃ A', PairResolution Q e o F' A') ∧
        ∀ F', SectionSpan Q e o (fun _ => True) K F' →
          ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ PartnerRead Q e o R' F' G' ∧
            (∀ B', SectionSpan Q e o (fun _ => True) K B' → PartnerRead Q e o R' F' B' → Equivalent G' B') ∧
            ((∃ A', PairResolution Q e o F' A') ↔ PairResolution Q e o F' G') ∧
            ∀ x, ap_value Q e o x x e → (PairResolution Q e o F' G' ↔
              (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
              (∃ a b p q, F' x a ∧ G' x b ∧ NormAt Q e o a p ∧ NormAt Q e o b q ∧ IntrinsicSum Q p q e))) ∧
      ∀ F' G' A' B', PairResolution Q e o F' G' → PairResolution Q e o A' B' →
        ∃ R', TableAction K R' ∧ TableAction L R' ∧
          (∀ x y, R' x y ↔ ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) ∧
          ∀ S', TableAction K S' →
            (∀ x y, S' x y → ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) →
              Equivalent R' S'
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  have ct := rc_succ (rc_succ (count_one w) two) three
  have nt := roc_live w (rc_succ (count_one w) two) three
  obtain ⟨h,_,_,_,third,_⟩ := am_inverse w (am_star_axis w (rc_self w ct)) nt
  obtain ⟨p,twice⟩ := add h h
  obtain ⟨g,neg,_⟩ := (an_group w).inverse e
  obtain ⟨U,rt,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) t
  obtain ⟨_,_,H,_,_,_,_,eRow,critical,_⟩ := particle_transfer_critical w kc lp two three
  have hh := (particle_contrast_critical w eRow.1 eRow.2.1).2.mp critical
  have rh := (particle_order_coordinates w eRow.2.1).2.1
  have rr := (ri_double w two).mpr (az_rotate w three two four)
  obtain ⟨W,hw,_⟩ := (an_group w).inverse H
  have rw := az_diff_axis w rh (am_null w) hw
  have op := particle_weighted_operator w kc lp two three am_unit rh (am_null w) rw
  have select := (particle_contrast_selection w kc lp two three four op third rh rw hh hw).mpr
    (fun _ _ => Iff.rfl)
  have mode := (particle_contrast_mode w kc lp two three four op third twice neg rt rh rw hh hw).mp select
  have basis := particle_primitive_basis w
  have completes := (particle_resolution_columns w kc lp basis).2
  have spectrum := particle_grade_spectrum w kc lp two three four third twice neg rt mode
  have orderOne : SectionOrder Q e o _ e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  obtain ⟨_,⟨_,bb,be⟩,_,read⟩ := spectrum.1 e orderOne
  have gain := particle_primitive_gain w two hh bb be read
  refine ⟨r,t,k,H,g,_,two,three,four,turn_exists w,hh,neg,
    (fun _ _ => thermal_census_shape w (count_one w) two rr),
    (fun _ => particle_rectangle w (count_one w) (count_one w) two two rr),op,select.1,select.2,
    particle_reverse_exists w kc lp,(fun _ => particle_square_affine w kc two three),?_,?_,?_,
    fun _ _ _ _ => particle_square_motion w kc lp⟩
  · intro F' sf
    have sq := particle_square_exact w kc two three sf
    exact ⟨sq.trans (particle_primitive_label w kc two three),sq.trans (gain F').symm,
      particle_square_variable w kc lp two three four third sf,
      particle_square_exchange w kc lp two three four sf⟩
  · intro F' u label
    obtain ⟨n,a,s,m,B,C,D,row,mirror,_,d,ad,graph⟩ := particle_calibration w kc lp two three u
    have crit := (particle_primitive_critical w kc lp basis label row.1 row.2.1).1
    have eq := (completes _).trans crit
    exact ⟨n,a,s,m,B,C,D,d,row,ad,eq,eq.trans mirror.symm,eq.trans graph⟩
  intro R' rev cells
  exact ⟨particle_square_example w kc lp rev cells,particle_square_outside w kc lp two three rev cells,
    fun _ => particle_square_complete w kc lp two three rev cells⟩

#print axioms particle_square_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
