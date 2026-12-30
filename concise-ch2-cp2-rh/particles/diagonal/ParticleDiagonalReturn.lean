import ParticleDiagonalSingle
import ParticleDiagonalOutside
import ParticleDiagonalClosure
import ParticleDiagonalKernel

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

/-- Starting with the three clauses of polar selection, test the compact
    diagonal at every point. This recovers full comparisons on two faces,
    with the same operator gain on each component of every successful pair. -/
theorem particle_diagonal_return (given : (∃ x y, Q x y) ∧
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
      (∃ i j, PlaneFrame Q e o e i j) ∧
      (¬ ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧
        ∀ x a, F' x a → ∃ n, NormAt Q e o a n ∧ ap_value Q e o x x n) ∧
      (∃ F' G', PairResolution Q e o F' G' ∧ F' e e ∧ G' e o ∧ ¬ ∃ a, SectionRatio Q e o F' G' a) ∧
      (∃ F' G', OutputRows Q F' ∧ SectionSpan Q e o (fun _ => True) K G' ∧
        DiagonalPair Q e o F' G' ∧ (¬ SectionSpan Q e o (fun _ => True) K F') ∧
        ¬ PairResolution Q e o F' G') ∧
      (∀ F' G', PairResolution Q e o F' G' ↔ SectionSpan Q e o (fun _ => True) K F' ∧
        SectionSpan Q e o (fun _ => True) K G' ∧ DiagonalPair Q e o F' G') ∧
      (∀ F' G', SectionSpan Q e o (fun _ => True) K F' → SectionSpan Q e o (fun _ => True) K G' →
        ∀ i j, PlaneFrame Q e o e i j →
          ((∀ x, ∃ y z, JointReading Q e o i j F' G' x y ∧ K x x z ∧ K y y z) ↔ PairResolution Q e o F' G') ∧
          (PairResolution Q e o F' G' ↔ TableAction K (JointReading Q e o i j F' G')) ∧
          (PairResolution Q e o F' G' ↔ TableAction L (JointReading Q e o i j F' G'))) ∧
      (∀ F' G', PairResolution Q e o F' G' →
        OperatorGain Q e o 𝓣 H F' ∧ OperatorGain Q e o 𝓣 H G' ∧
        (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
        (G' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o G' G' H') ∧
        (¬ ∃ a, SectionRatio Q e o F' G' a) ∧
        (∃ R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧ PartnerRead Q e o R' F' G') ∧
        ∃ u v, PlaneFrame Q e o e u v ∧ (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
          (∀ x a, G' x a ↔ ap_value Q e o x v a) ∧ F' u e ∧ F' v o ∧ G' u o ∧ G' v e) ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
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
  obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
  obtain ⟨F',G',pair,_,fe,ge,diff⟩ := particle_square_example w kc lp rev cells
  refine ⟨r,t,k,H,g,_,two,three,four,turn_exists w,hh,neg,
    (fun _ _ => thermal_census_shape w (count_one w) two rr),
    (fun _ => particle_rectangle w (count_one w) (count_one w) two two rr),op,select.1,select.2,
    ⟨_,_,basis⟩,particle_diagonal_single w kc two three,⟨_,_,pair,fe,ge,diff⟩,
    particle_diagonal_outside w kc lp two three,(fun _ _ => particle_diagonal_exact w kc lp two three),
    ?_,?_,?_,fun _ _ _ _ => particle_square_motion w kc lp⟩
  · intro A' B' sa sb i j frame
    exact ⟨particle_diagonal_kernel w kc lp two three sa sb frame,particle_diagonal_actions w kc lp frame⟩
  · intro A' B' resolution
    obtain ⟨sa,sb,diag⟩ := (particle_diagonal_exact w kc lp two three).mp resolution
    have out := particle_diagonal_closure w kc lp two three sa sb diag
    exact ⟨(gain A').mpr ((particle_square_exact w kc two three sa).mp out.1),
      (gain B').mpr ((particle_square_exact w kc two three sb).mp out.2.1),out⟩
  intro A' u label
  obtain ⟨n,a,s,m,B,C,D,row,mirror,_,d,ad,graph⟩ := particle_calibration w kc lp two three u
  have crit := (particle_primitive_critical w kc lp basis label row.1 row.2.1).1
  have eq := (completes _).trans crit
  exact ⟨n,a,s,m,B,C,D,d,row,ad,eq,eq.trans mirror.symm,eq.trans graph⟩

#print axioms particle_diagonal_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
