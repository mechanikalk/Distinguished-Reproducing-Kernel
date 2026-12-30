import ParticleFullForm
import ParticleAllReports
import ParticleRateIdentification
import ParticleEdges
import ParticleSecant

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

/-- Compare the exact counts of adjacent reports to the proved
    radial response. Derive the multipliers and all live modes.
    No exchange rule or rates occur in the input to this theorem. -/
theorem particle_exchange_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k U V h p g A B C,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      am_mul Q e o r t U ∧ am_mul Q e o t h e ∧ IntrinsicSum Q h h p ∧ IntrinsicSum Q e g o ∧
      ContractionLaw Q e o K o o e g ∧
      (∀ x a q s m B C D, DegreeRow Q e o K x a q s m B C D → ∃ h b c y u S j, IntrinsicSum Q e a h ∧ am_mul Q e o s s b ∧
        am_mul Q e o h b s ∧ am_mul Q e o h h c ∧
        ChartBack Q e o true x x x y ∧ ChartMetric Q e o true x x y x ∧
        am_mul Q e o c x y ∧ ap_value Q e o y x u ∧ am_mul Q e o a c u ∧
        (∃ v, am_mul Q e o b b v ∧ am_mul Q e o u v S) ∧
        am_mul Q e o q s S ∧ am_mul Q e o q S j ∧ am_mul Q e o t j C ∧
        (∀ T, am_mul Q e o t T C ↔ SameRow Q T j) ∧
        ∀ q' s' T, hs_read Q e o true e x e o q' s' → (am_mul Q e o q' s' T ↔ SameRow Q T S)) ∧
      (∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
        ContractionLaw Q e o K a b c d → SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c e ∧ SameRow Q d g) ∧
      (∀ j, SectionOrder Q e o K j ↔ SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (∀ i, rc_count Q e o i → ∃ a, IntrinsicSum Q i e a ∧ rc_count Q e o a ∧
        ∀ b, rc_count Q e o b →
          ((∀ x, rc_count Q e o x → (ShellProjection Q e o i x ↔ ro_less Q e o x b)) ↔
            SameRow Q b a)) ∧
      (∀ s t, Aligned Q e s → Aligned Q e t →
        ∃ A B C, SecantFactors Q e o s t A B C ∧
          (∀ a b c, SecantFactors Q e o s t a b c ↔
            SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C) ∧
          ∀ d, IntrinsicSum Q t d s → ∃ u v x y i j k,
            am_mul Q e o s s u ∧ am_mul Q e o t t v ∧
            am_mul Q e o s u x ∧ am_mul Q e o t v y ∧
            am_mul Q e o A d i ∧ am_mul Q e o B d j ∧ am_mul Q e o C d k ∧
            IntrinsicSum Q y i x ∧ IntrinsicSum Q v j u ∧ IntrinsicSum Q t k s) ∧
      TransferTest Q e o K r t t r e ∧
      (∀ a b c, (TransferTest Q e o K r t a b c ↔ SecantFactors Q e o e e a b c) ∧
        (TransferTest Q e o K r t a b c ↔ SameRow Q a t ∧ SameRow Q b r ∧ SameRow Q c e)) ∧
      ReportRates Q e o K r t U t U k k t ∧
      (∀ a b c d i j, ReportRates Q e o K r t a b c d i j ↔
        SameRow Q a U ∧ SameRow Q b t ∧ SameRow Q c U ∧ SameRow Q d k ∧ SameRow Q i k ∧ SameRow Q j t) ∧
      ReportEdge Q e o e r U t U ∧ ReportEdge Q e o r t U k V ∧ ReportEdge Q e o t k k t V ∧
      ((∀ a b c d I J N W A E F G i j n m, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          Aligned Q e d → Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
          ExchangeAction Q e o U t U k k t I J N W A E F G →
          ExchangeAction Q e o U t U k k t a b c d i j n m →
          ∃ z s, am_star Q e o z s ∧
            (∀ v, ReportPairing Q e o r t k a b c d A E F G v ↔ SameRow Q v z) ∧
            ∀ v, ReportPairing Q e o r t k I J N W i j n m v ↔ SameRow Q v s) ∧
        ∀ I J N W A E F G, Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
          ExchangeAction Q e o U t U k k t I J N W A E F G →
          ∃ z, ro_real_square Q e o z ∧ (SameRow Q z o ↔ SameRow Q I J ∧ SameRow Q J N ∧ SameRow Q N W) ∧
            ∀ v, ReportPairing Q e o r t k I J N W A E F G v ↔ SameRow Q v z) ∧
      (∃ a b c d i j n m x y z l,
        ExchangeAction Q e o U t U k k t e o o o a b c d ∧
        ExchangeAction Q e o U t U k k t e e o o i j n m ∧
        ExchangeAction Q e o U t U k k t e e e o x y z l ∧
        ∀ U₁ D₁ U₂ D₂ U₃ D₃,
          ReportRates Q e o K r t U₁ D₁ U₂ D₂ U₃ D₃ ↔
            ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e o o o a b c d ∧
            ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e e o o i j n m ∧
            ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e e e o x y z l) ∧
      (∀ I J N W, Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
        ∃ a b c d A E F G i j n m,
          Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
          DegreeCoordinates Q e o h p a b c d I J N W ∧
          FluxAction Q e o e g r t k a b c d A E F G ∧
          DegreeCoordinates Q e o h p A E F G i j n m ∧
          ExchangeAction Q e o U t U k k t I J N W i j n m ∧
          (∀ x y z v, ExchangeAction Q e o U t U k k t I J N W x y z v ↔
            SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z n ∧ SameRow Q v m) ∧
          ∀ l, ExchangeMode Q e o K U t U k k t l I J N W ↔ RadialMode Q e o K e g r t k l a b c d) ∧
      ZLabel Q e o o o ∧ ZLabel Q e o e A ∧ ZLabel Q e o r B ∧ ZLabel Q e o t C ∧
      SameRow Q A t ∧ ro_less Q e o o A ∧ ro_less Q e o A B ∧ ro_less Q e o B C ∧
      (¬ SameRow Q o A) ∧ (¬ SameRow Q o B) ∧ (¬ SameRow Q o C) ∧
      (¬ SameRow Q A B) ∧ (¬ SameRow Q A C) ∧ (¬ SameRow Q B C) ∧
      (∀ l, ((∃ I J N W, ExchangeMode Q e o K U t U k k t l I J N W) ↔
        ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) ∧
        ((∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W) ↔
          SameRow Q l o ∨ SameRow Q l A ∨ SameRow Q l B ∨ SameRow Q l C)) ∧
      ∀ l z I J N W a b c d, SameRow Q I e → SameRow Q a e →
        ExchangeMode Q e o K U t U k k t l I J N W → ExchangeMode Q e o K U t U k k t z a b c d →
          (SameRow Q l z ↔ SameRow Q J b) ∧ (SameRow Q l z → SameRow Q N c ∧ SameRow Q W d)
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
  obtain ⟨A,B,C,blank,unit',middle,top,eq,pa,pb,pc,range⟩ := particle_labels w kc two three four
  obtain ⟨U,rt,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) t
  obtain ⟨V,first,second,last⟩ := particle_edges w two three four rt
  refine ⟨r,t,k,U,V,h,p,g,A,B,C,two,three,four,rt,third,twice,neg,
    particle_weight w kc lp two three neg,fun _ _ _ _ _ _ _ _ row => particle_contraction w kc lp two three row,
    fun _ _ _ _ => particle_weight_unique w kc lp two three third twice neg,fun _ => particle_spectrum w kc two three,?_,
    fun _ _ => particle_secant w,particle_transfer_row w kc lp two three,?_,
    (particle_report_rates w kc lp two three four rt).mpr ⟨am_refl,am_refl,am_refl,am_refl,am_refl,am_refl⟩,
    fun _ _ _ _ _ _ => particle_report_rates w kc lp two three four rt,first,second,last,
    particle_full_form w two three four first second last,
    particle_rate_identification w kc lp two three four rt,
    particle_all_reports w kc lp two three four third twice neg rt,
    blank,unit',middle,top,eq,pa,pb,pc,
    ro_strict w pa,ro_strict w (ro_trans w pa pb),ro_strict w (ro_trans w pa (ro_trans w pb pc)),
    ro_strict w pb,ro_strict w (ro_trans w pb pc),ro_strict w pc,?_,
    fun _ _ _ _ _ _ _ _ _ _ => particle_exchange_separate w kc lp two three four third twice neg rt⟩
  · intro i ci
    obtain ⟨a,ia⟩ := add i e
    exact ⟨a,ia,rc_succ ci ia,particle_single_count w ci ia⟩
  · intro a b c
    have test := particle_transfer_test (U:=a) (V:=b) (W:=c) w kc lp two three
    exact ⟨test.trans (particle_secant_unit w two three).symm,test⟩
  intro l
  obtain ⟨any,normal⟩ := particle_exchange_spectrum (l:=l) w kc lp two three four third twice neg rt
  exact ⟨any,normal.trans (range l)⟩

#print axioms particle_exchange_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
