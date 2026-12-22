import ParticleRankCensus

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

/-- Measure each scaling order directly on the recovered frame,
    compare with its thermal count and exchange mode, and realize
    the coefficients of all orders simultaneously. -/
theorem particle_rank_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ f r t k U, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      am_mul Q e o r t U ∧ Aligned Q e o ∧ (¬ SameRow Q e o) ∧
      (∀ x, ∃ a b, FramePoint Q e o f x a b) ∧
      (∀ a b, Aligned Q e a → Aligned Q e b → ∃ x, FramePoint Q e o f x a b) ∧
      (∀ x a b c d, FramePoint Q e o f x a b → FramePoint Q e o f x c d →
        SameRow Q a c ∧ SameRow Q b d) ∧
      (∀ j, SectionOrder Q e o K j ↔ SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      TransferTest Q e o K r t t r e ∧ ReportRates Q e o K r t U t U k k t ∧
      (∀ a b c, TransferTest Q e o K r t a b c ↔ SameRow Q a t ∧ SameRow Q b r ∧ SameRow Q c e) ∧
      (∀ j a b c d,
        (SameRow Q j o → (ReportSlots Q e o r t j a b c d ↔ SameRow Q b o ∧ SameRow Q c o ∧ SameRow Q d o)) ∧
        (SameRow Q j e → (ReportSlots Q e o r t j a b c d ↔ SameRow Q c o ∧ SameRow Q d o)) ∧
        (SameRow Q j r → (ReportSlots Q e o r t j a b c d ↔ SameRow Q d o)) ∧
        (SameRow Q j t → ReportSlots Q e o r t j a b c d)) ∧
      (∀ j, SectionOrder Q e o K j →
      ∃ h c l I J N W, IntrinsicSum Q j e h ∧ ProjectionCensus Q e o j h c ∧
      am_mul Q e o h h c ∧ IntrinsicSum Q l e c ∧ ZLabel Q e o j l ∧
      SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W ∧
      (∀ A B, ProjectionCensus Q e o j A B ↔ SameRow Q A h ∧ SameRow Q B c) ∧
      (∀ i, rc_count Q e o i → ShellProjection Q e o j i →
        SameRow Q i o ∨ SameRow Q i e ∨ SameRow Q i r ∨ SameRow Q i t) ∧
      (∀ F', SectionSpan Q e o (fun _ => True) K F' → SectionPower Q e o F' j →
        ∃ a b c d, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
          SectionChart Q e o f F' a b c d ∧ ReportSlots Q e o r t j a b c d ∧
          ∀ G', SectionSpan Q e o (fun _ => True) K G' → SectionPower Q e o G' j →
            ∀ A B C D, SectionChart Q e o f G' A B C D →
              (Equivalent F' G' ↔ SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D)) ∧
      ∀ a b c d, (∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' j ∧ SectionChart Q e o f F' a b c d) ↔
        Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧ ReportSlots Q e o r t j a b c d) ∧
      (∀ F', SectionSpan Q e o (fun _ => True) K F' →
      ∃ A' B' C' D', SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
        SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
        SectionPower Q e o A' o ∧ SectionPower Q e o B' e ∧
        SectionPower Q e o C' r ∧ SectionPower Q e o D' t ∧ RayParts Q e o F' A' B' C' D' ∧
        Equivalent F' (SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D')) ∧
        ∀ G' H' I' J', SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
          SectionSpan Q e o (fun _ => True) K I' → SectionSpan Q e o (fun _ => True) K J' → RayParts Q e o F' G' H' I' J' →
            Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J') ∧
      (∀ A' B' C' D', SectionSpan Q e o (fun _ => True) K A' → SectionSpan Q e o (fun _ => True) K B' →
      SectionSpan Q e o (fun _ => True) K C' → SectionSpan Q e o (fun _ => True) K D' →
      SectionPower Q e o A' o → SectionPower Q e o B' e →
      SectionPower Q e o C' r → SectionPower Q e o D' t →
        ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ RayParts Q e o F' A' B' C' D') ∧
      (∀ F' G' h a b c d A B C D i j n l,
        SectionSpan Q e o (fun _ => True) K F' → SectionPower Q e o F' h → SectionChart Q e o f F' a b c d →
        SectionSpan Q e o (fun _ => True) K G' → SectionPower Q e o G' h → SectionChart Q e o f G' A B C D →
        IntrinsicSum Q a A i → IntrinsicSum Q b B j → IntrinsicSum Q c C n → IntrinsicSum Q d D l →
        SectionSpan Q e o (fun _ => True) K (SectionAdd Q F' G') ∧ SectionPower Q e o (SectionAdd Q F' G') h ∧
          SectionChart Q e o f (SectionAdd Q F' G') i j n l) ∧
      (∀ F' h a b c d l A B C D,
        SectionSpan Q e o (fun _ => True) K F' → SectionPower Q e o F' h → SectionChart Q e o f F' a b c d →
        am_mul Q e o l a A → am_mul Q e o l b B → am_mul Q e o l c C → am_mul Q e o l d D →
        SectionSpan Q e o (fun _ => True) K (SectionScale Q e o l F') ∧ SectionPower Q e o (SectionScale Q e o l F') h ∧
          SectionChart Q e o f (SectionScale Q e o l F') A B C D) ∧
      (∀ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉, PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ →
        ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionReadout Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉) ∧
      ∀ F', SectionSpan Q e o (fun _ => True) K F' → ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉,
      PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧ SectionReadout Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧
      ∀ G', SectionSpan Q e o (fun _ => True) K G' → ∀ u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉,
        SectionReadout Q e o f G' u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ →
        (Equivalent F' G' ↔ SameRow Q v₀ u₀ ∧ SameRow Q v₁ u₁ ∧ SameRow Q v₂ u₂ ∧ SameRow Q v₃ u₃ ∧ SameRow Q v₄ u₄ ∧
      SameRow Q v₅ u₅ ∧ SameRow Q v₆ u₆ ∧ SameRow Q v₇ u₇ ∧ SameRow Q v₈ u₈ ∧ SameRow Q v₉ u₉)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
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
  obtain ⟨split,join⟩ := particle_direct_sum w kc two three
  exact ⟨_,r,t,k,U,two,three,four,rt,am_null w,am_one_live w,
    particle_frame_at w,fun _ _ => particle_frame_make w,fun _ _ _ _ _ => particle_frame_unique w,
    fun _ => particle_spectrum w kc two three,
    (particle_transfer_test w kc lp two three).mpr ⟨am_refl,am_refl,am_refl⟩,
    (particle_report_rates w kc lp two three four rt).mpr ⟨am_refl,am_refl,am_refl,am_refl,am_refl,am_refl⟩,
    fun _ _ _ => particle_transfer_test w kc lp two three,
    fun _ _ _ _ _ => particle_slots w two three four,
    particle_rank_census w kc lp two three four third twice neg rt,split,join,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => particle_slot_add w,
    fun _ _ _ _ _ _ _ _ _ _ _ => particle_slot_scale w,
    fun _ _ _ _ _ _ _ _ _ _ => particle_ten_realize w kc two three,particle_ten_complete w kc two three⟩

#print axioms particle_rank_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
