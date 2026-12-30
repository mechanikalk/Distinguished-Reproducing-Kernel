import ParticlePartnerParity
import ParticlePartnerLabels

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

/-- The primitive partner test extends to the four attained
    orders. Both the sign of two successive reversals and the
    adjoint of the turn response detect the same division. -/
theorem particle_partner_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ r t k g H 𝓣,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∀ j, SectionOrder Q e o K j ↔
        SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (∀ j, SectionOrder Q e o K j → ∃ b,
        (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
        (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
        ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
      (∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
        ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
      (∃ F' G', PairResolution Q e o F' G') ∧
      (∀ F' G', PairResolution Q e o F' G' ↔
        (∃ u, ap_value Q e o u u e ∧ ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
        SectionSpan Q e o (fun _ => True) K G' ∧
        ∃ R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧
          PartnerRead Q e o R' F' G') ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        (∀ S', ReverseReading K L S' → (∀ x y, S' x y → K x y e ∧ L x y e) →
          ∃ a, NormAt Q e o a e ∧
            (∀ x y z, R' x y → S' x z → am_mul Q e o a y z) ∧
            (∀ b, (∀ x y z, R' x y → S' x z → am_mul Q e o b y z) → SameRow Q b a) ∧
            ∀ j, SectionOrder Q e o K j → ∃ m, rpow_at Q e o a j m ∧ NormAt Q e o m e ∧
              ∀ F' G' H', PowerSpace Q e o K j F' →
                SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
                PartnerRead Q e o R' F' G' → PartnerRead Q e o S' F' H' →
                SectionRatio Q e o H' G' m ∧
                ((∃ x z, F' x z ∧ ¬ SameRow Q z o) → ∀ b, SectionRatio Q e o H' G' b → SameRow Q b m)) ∧
        (∀ a, NormAt Q e o a e →
          ∃ S', ReverseReading K L S' ∧ (∀ x y, S' x y → K x y e ∧ L x y e) ∧
            ∀ x y, S' x y ↔ ∃ z, R' x z ∧ am_mul Q e o a z y) ∧
        ∀ j, SectionOrder Q e o K j →
          (rpow_at Q e o g j e ↔ SameRow Q j o ∨ SameRow Q j r) ∧
          (rpow_at Q e o g j g ↔ SameRow Q j e ∨ SameRow Q j t) ∧
          (∀ i, Turn Q e o i → ∃ u, rpow_at Q e o i j u ∧
            (am_star Q e o u u ↔ rpow_at Q e o g j e) ∧
            ((∃ v, am_star Q e o u v ∧ IntrinsicSum Q u v o) ↔ rpow_at Q e o g j g)) ∧
          (∀ F', PowerSpace Q e o K j F' →
            ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o R' F' G' ∧
              ((∃ x z, F' x z ∧ ¬ SameRow Q z o) → ∃ y b, G' y b ∧ ¬ SameRow Q b o) ∧
              (∀ U', SectionSpan Q e o (fun _ => True) K U' → PartnerRead Q e o R' F' U' →
                ∀ y b, G' y b ↔ U' y b) ∧
              ∃ H' l, PowerSpace Q e o K j H' ∧ PartnerRead Q e o R' G' H' ∧
                rpow_at Q e o g j l ∧ SectionRatio Q e o F' H' l) ∧
          (rpow_at Q e o g j e ↔ ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
            PartnerRead Q e o R' F' F') ∧
          (rpow_at Q e o g j g ↔ ∀ F' G', PowerSpace Q e o K j F' → SectionSpan Q e o (fun _ => True) K G' →
            PartnerRead Q e o R' F' G' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
            ¬ ∃ a, SectionRatio Q e o F' G' a)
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
  refine ⟨r,t,k,g,H,_,two,three,four,neg,turn_exists w,hh,
    (fun _ _ => thermal_census_shape w (count_one w) two rr),
    (fun _ => particle_rectangle w (count_one w) (count_one w) two two rr),op,select.1,select.2,
    (fun _ => particle_spectrum w kc two three),spectrum.1,spectrum.2,
    ⟨fun y a => ap_value Q e o y e a,fun y a => ap_value Q e o y f a,
      (particle_resolution_labels w kc lp).mpr ⟨e,f,basis,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩,
    (fun _ _ => particle_partner_resolution w kc lp),?_,particle_reverse_exists w kc lp,?_⟩
  · intro F' u label
    obtain ⟨n,a,s,m,B,C,D,row,mirror,_,d,ad,graph⟩ := particle_calibration w kc lp two three u
    have crit := (particle_primitive_critical w kc lp basis label row.1 row.2.1).1
    have eq := (completes _).trans crit
    exact ⟨n,a,s,m,B,C,D,d,row,ad,eq,eq.trans mirror.symm,eq.trans graph⟩
  intro R' rev cells
  refine ⟨fun _ other hits => particle_partner_global w kc lp two three rev cells other hits,
    fun _ norm => particle_reverse_phase w kc lp rev cells norm,?_⟩
  intro j order
  obtain ⟨even,odd⟩ := particle_partner_sign w kc two three neg order
  refine ⟨even,odd,?_,fun _ sf => particle_partner_twice w kc lp two three rev cells neg order sf,
    particle_partner_parity w kc lp two three rev cells neg order⟩
  intro i turn
  have count := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨u,_,pow,_⟩ := rpow_total w (turn_axis w turn) count
  obtain ⟨self,skew⟩ := particle_grade_parity w kc two three i j u turn order pow
  exact ⟨u,pow,self.trans even.symm,skew.trans odd.symm⟩

#print axioms particle_partner_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
