import ParticlePairExchange
import ParticlePairGain
import ParticlePairAtom
import ParticlePairWitness
import ParticlePairOutside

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

/-- If two output lines suffice for all partners, a single one
    suffices. The same test detects membership in one minimal family.
    Whether that partner line agrees with the original is a further
    question, settled by the preceding classification. -/
theorem particle_pair_return (given : (∃ x y, Q x y) ∧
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
      ((∀ j, SectionOrder Q e o K j → ∃ b,
          (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
          (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
          ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
        ∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
          ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      (∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        (TwoPartnerLines Q e o K L H' ↔ OnePartnerLine Q e o K L H') ∧
        (OnePartnerLine Q e o K L H' ↔ ∃ j, PowerSpace Q e o K j H') ∧
        (OnePartnerLine Q e o K L H' ↔ ∃ b, OperatorGain Q e o 𝓣 b H') ∧
        (OnePartnerLine Q e o K L H' ↔ ∃ 𝒮, SharedAtom Q e o K L 𝒮 ∧ 𝒮 H') ∧
        (∀ 𝒮, SharedAtom Q e o K L 𝒮 → 𝒮 H' →
          (∀ 𝒯, SharedAtom Q e o K L 𝒯 → 𝒯 H' → ∀ F', 𝒮 F' ↔ 𝒯 F') ∧
          ∃ j m c, PowerSpace Q e o K j H' ∧ IntrinsicSum Q j e m ∧ am_mul Q e o m m c ∧
            ∀ a b, SectorCensus Q e o 𝒮 a b ↔ SameRow Q a m ∧ SameRow Q b c)) ∧
      (∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        TwoPartnerLines Q e o K L H' →
        ∃ j l, SectionOrder Q e o K j ∧ PowerSpace Q e o K j H' ∧
        (∀ n, PowerSpace Q e o K n H' → SameRow Q n j) ∧
        rpow_at Q e o g j l ∧
        ((SameRow Q l e ∧ (SameRow Q j o ∨ SameRow Q j r)) ∨
          (SameRow Q l g ∧ (SameRow Q j e ∨ SameRow Q j t))) ∧
        ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
          ∃ S', PowerSpace Q e o K j S' ∧ PartnerRead Q e o R' H' S' ∧
            (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
            ((∃ a, SectionRatio Q e o H' S' a) ↔ KeepsPartnerLine Q e o K L H') ∧
            ∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) →
              ∃ T' U' a b, PowerSpace Q e o K j T' ∧ PowerSpace Q e o K j U' ∧
                PartnerRead Q e o Z' H' T' ∧ PartnerRead Q e o Z' S' U' ∧
                NormAt Q e o a e ∧ am_mul Q e o a l b ∧
                SectionRatio Q e o S' T' a ∧ SectionRatio Q e o H' U' b ∧
                (∀ c, SectionRatio Q e o S' T' c → SameRow Q c a) ∧
                (∀ d, SectionRatio Q e o H' U' d → SameRow Q d b)) ∧
      (∀ j, SectionOrder Q e o K j ↔ SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (∀ j, SectionOrder Q e o K j → ((¬ SameRow Q j o) ↔
        ∃ H', PowerSpace Q e o K j H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
          OnePartnerLine Q e o K L H' ∧ ¬ KeepsPartnerLine Q e o K L H')) ∧
      (∃ H', PowerSpace Q e o K r H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
        OnePartnerLine Q e o K L H' ∧ ¬ KeepsPartnerLine Q e o K L H' ∧ ¬ ResolvedLine Q e o K L H') ∧
      ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
        PartnerRead Q e o R' H' H' ∧ ¬ TwoPartnerLines Q e o K L H'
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
  refine ⟨r,t,k,H,g,_,two,three,four,turn_exists w,hh,neg,
    (fun _ _ => thermal_census_shape w (count_one w) two rr),
    (fun _ => particle_rectangle w (count_one w) (count_one w) two two rr),op,select.1,select.2,
    spectrum,?_,particle_reverse_exists w kc lp,?_,
    (fun _ => particle_pair_exchange w kc lp two three four neg),
    (fun _ => particle_spectrum w kc two three),
    (fun _ => particle_pair_witness w kc lp two three four),
    particle_pair_oblique w kc lp two three four,
    (fun _ => particle_pair_outside w kc lp two three four)⟩
  · intro F' u label
    obtain ⟨n,a,s,m,B,C,D,row,mirror,_,d,ad,graph⟩ := particle_calibration w kc lp two three u
    have crit := (particle_primitive_critical w kc lp basis label row.1 row.2.1).1
    have eq := (completes _).trans crit
    exact ⟨n,a,s,m,B,C,D,d,row,ad,eq,eq.trans mirror.symm,eq.trans graph⟩
  intro H' sh live
  obtain ⟨eq,order⟩ := particle_pair_exact w kc lp two three four sh live
  exact ⟨eq,order,particle_pair_gain w kc lp two three four spectrum sh live,
    particle_pair_atom w kc lp two three four third twice neg rt sh live⟩

#print axioms particle_pair_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
