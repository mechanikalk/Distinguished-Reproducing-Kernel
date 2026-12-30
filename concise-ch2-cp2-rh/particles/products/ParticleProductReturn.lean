import ParticleProductStable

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

/-- Joint recovery, balanced projection, and preservation of a line
    by partner reversal isolate the same quadratic
    orbit. Individually completable factors need not pass together. -/
theorem particle_product_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k H 𝓣,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∀ F', OperatorGain Q e o 𝓣 H F' ↔ PowerSpace Q e o K e F') ∧
      (∀ F', OperatorGain Q e o 𝓣 o F' ↔ PowerSpace Q e o K r F') ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        (∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
        PartnerRead Q e o R' H' H' ∧ ¬ KeepsPartnerLine Q e o K L H') ∧
        ∀ i, Turn Q e o i →
          ∃ Z', ReverseReading K L Z' ∧ (∀ x y, Z' x y → K x y e ∧ L x y e) ∧
          (∀ x y, Z' x y ↔ ∃ z, R' x z ∧ am_mul Q e o i z y) ∧
          ∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
            (KeepsPartnerLine Q e o K L H' ↔
              (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
                PartnerRead Q e o R' H' S' ∧ SectionRatio Q e o H' S' a) ∧
              (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
                PartnerRead Q e o Z' H' S' ∧ SectionRatio Q e o H' S' a))) ∧
      (∃ C' F' G' B', PowerSpace Q e o K o C' ∧ (∀ x, C' x e) ∧ PairResolution Q e o F' G' ∧
        PowerSpace Q e o K r B' ∧ SectionProduct Q e o F' G' B' ∧
        (∃ x z, B' x z ∧ ¬ SameRow Q z o) ∧ FrameZeros Q e o B' ∧
        (¬ SharedRay Q e o K L C' B') ∧
        ∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
          (KeepsPartnerLine Q e o K L H' ↔ SharedRay Q e o K L C' H' ∨ SharedRay Q e o K L B' H')) ∧
      (∀ H', OperatorGain Q e o 𝓣 o H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        (∃ u, ap_value Q e o u u e ∧ H' u o) ∧
        (FrameZeros Q e o H' ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
          SectionProduct Q e o F' G' T' ∧ ¬ SameRow Q a o ∧ SectionRatio Q e o T' H' a) ∧
        (FrameZeros Q e o H' ↔ ∃ n S', rc_count Q e o n ∧ ShellProjection Q e o r n ∧ IntrinsicSum Q n n r ∧
          PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
          AxisWeight Q e o K L n S' ∧ SharedRay Q e o K L S' H') ∧
        (FrameZeros Q e o H' → ResolvedLine Q e o K L H') ∧
        (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
          ∃ S', PowerSpace Q e o K r S' ∧ PartnerRead Q e o R' H' S' ∧
            (∀ T', SectionSpan Q e o (fun _ => True) K T' → PartnerRead Q e o R' H' T' →
              ∀ x a, S' x a ↔ T' x a) ∧
            (FrameZeros Q e o H' ↔
              ∃ a, SectionRatio Q e o H' S' a) ∧
            (∀ a, SectionRatio Q e o H' S' a → NormAt Q e o a e ∧
              ∀ b, SectionRatio Q e o H' S' b → SameRow Q b a))) ∧
      (∀ F' G', OperatorGain Q e o 𝓣 H F' → OperatorGain Q e o 𝓣 H G' →
        ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' ∧
        ∀ S', SectionSpan Q e o (fun _ => True) K S' → SectionProduct Q e o F' G' S' →
          ∀ x a, H' x a ↔ S' x a) ∧
      (∀ F' G' H', (∃ A', PairResolution Q e o F' A') → (∃ B', PairResolution Q e o G' B') →
        PowerSpace Q e o K r H' → SectionProduct Q e o F' G' H' →
        (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
        (AdditiveZeros Q o H' ↔ ∃ a, SectionRatio Q e o F' G' a) ∧
        (FrameZeros Q e o H' ↔ PairResolution Q e o F' G') ∧
        (PairResolution Q e o F' G' → ¬ ∃ a, SectionRatio Q e o F' G' a) ∧
        (ResolvedLine Q e o K L H' ↔ (∃ a, SectionRatio Q e o F' G' a) ∨ PairResolution Q e o F' G') ∧
        (ResolvedLine Q e o K L H' ↔
          ∃ i, ap_value Q e o i i e ∧ LineAt Q e o K L i F' ∧ LineAt Q e o K L i G') ∧
        (∃ i, ap_value Q e o i i e ∧ H' i o) ∧
        (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
          ∀ S', SectionSpan Q e o (fun _ => True) K S' → PartnerRead Q e o R' H' S' →
            (PairResolution Q e o F' G' ↔ ∃ a, SectionRatio Q e o H' S' a))) ∧
      ∃ F' G' U' A' B' C',
        PairResolution Q e o F' G' ∧ PairResolution Q e o G' F' ∧
        (∃ V', PairResolution Q e o U' V') ∧
        PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o F' U' C' ∧
        ResolvedLine Q e o K L A' ∧ ¬ FrameZeros Q e o A' ∧
        ResolvedLine Q e o K L B' ∧ FrameZeros Q e o B' ∧
        (∃ x z, C' x z ∧ ¬ SameRow Q z o) ∧
        (¬ ∃ a, SectionRatio Q e o F' U' a) ∧ ¬ PairResolution Q e o F' U' ∧
        ¬ ResolvedLine Q e o K L C'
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
  have orderTwo : SectionOrder Q e o _ r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  obtain ⟨_,⟨_,bb,be⟩,_,read⟩ := spectrum.1 e orderOne
  have gainOne := particle_primitive_gain w two hh bb be read
  obtain ⟨_,_,unique,readTwo⟩ := spectrum.1 r orderTwo
  have gainTwo := particle_product_gain w readTwo unique
  have examples := particle_product_witness w kc lp two three four
  obtain ⟨C',pc,_,constant⟩ := particle_line_constant w kc lp two three
  obtain ⟨F',G',_,_,B',_,pair,_,_,_,pb,_,_,fg,_,_,_,rb,zb,_⟩ := examples
  have stable := particle_product_stable w kc lp two three four pc
    ⟨e,e,constant e,am_one_live w⟩ pb rb zb
  refine ⟨r,t,k,H,_,two,three,four,turn_exists w,hh,
    (fun _ _ => thermal_census_shape w (count_one w) two rr),
    (fun _ => particle_rectangle w (count_one w) (count_one w) two two rr),op,select.1,select.2,
    gainOne,gainTwo,?_,particle_reverse_exists w kc lp,
    (fun _ rev cells => ⟨particle_product_single w kc lp two three four rev cells,
      fun _ turn => particle_product_two w kc lp two three four rev cells turn⟩),
    ⟨C',F',G',B',pc,constant,pair,pb,fg,rb.2.1,zb,stable⟩,
    (fun _ gh => particle_product_selection w kc lp two three four ((gainTwo _).mp gh)),
    (fun _ _ gf gg => particle_product_unique w kc two three ((gainOne _).mp gf) ((gainOne _).mp gg)),
    (fun _ _ _ a b => particle_product_line w kc lp two three four a b),
    particle_product_witness w kc lp two three four⟩
  intro F' u label
  obtain ⟨n,a,s,m,B,C,D,row,mirror,_,d,ad,graph⟩ := particle_calibration w kc lp two three u
  have crit := (particle_primitive_critical w kc lp basis label row.1 row.2.1).1
  have eq := (completes _).trans crit
  exact ⟨n,a,s,m,B,C,D,d,row,ad,eq,eq.trans mirror.symm,eq.trans graph⟩

#print axioms particle_product_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
