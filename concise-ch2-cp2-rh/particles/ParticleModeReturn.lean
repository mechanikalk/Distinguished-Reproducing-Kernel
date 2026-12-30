import ParticleSpectrum
import ParticleGain
import ParticleReversal
import ParticleTerminal
import RHPolarSelection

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

/-- Classify all nonblank homogeneous sections and recover their
    orders from a single common multiplier. Compare the normalized
    components with the measured spread and the ordered reports
    with the support and stopping value of the radial recurrence. -/
theorem particle_mode_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k f, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      ro_less Q e o o e ∧ ro_less Q e o e r ∧ ro_less Q e o r t ∧ ro_less Q e o t k ∧
      (∃ i n p, Turn Q e o i ∧ IntrinsicSum Q e n o ∧ IntrinsicSum Q i p o) ∧
      (∀ j, SectionOrder Q e o K j ↔ SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (¬ SectionOrder Q e o K k) ∧
      (∃ A' B' C' D' : X → X → Prop,
        SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
        SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
        SectionPower Q e o A' o ∧ SectionPower Q e o B' e ∧
        SectionPower Q e o C' r ∧ SectionPower Q e o D' t ∧
        A' e e ∧ B' e t ∧ C' e t ∧ D' e e ∧
        ∀ x a b c d, RayLaw Q e o (fun u z => K u e z) x a b c d →
          A' x a ∧ B' x b ∧ C' x c ∧ D' x d) ∧
      (∀ x, SectionSpan Q e o (fun _ => True) K (fun u z => K u x z) ∧ ∃ z, K x x z) ∧
      (∀ F', SectionSpan Q e o (fun _ => True) K F' →
        (∀ x, (∃ z, F' x z) ∧ ∃ a b c d, RayLaw Q e o F' x a b c d) ∧
        (∀ x a b c d A B C D, RayLaw Q e o F' x a b c d → RayLaw Q e o F' x A B C D →
          SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) ∧
        (∀ i n p x a b c d, Turn Q e o i → IntrinsicSum Q e n o → IntrinsicSum Q i p o →
          (RayLaw Q e o F' x a b c d ↔ RaySample Q e o F' x e a b c d ∧ RaySample Q e o F' x n a b c d ∧
            RaySample Q e o F' x i a b c d ∧ RaySample Q e o F' x p a b c d)) ∧
        (∀ l, (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          (SectionGain Q e o F' r l ↔
            ∃ j, rpow_at Q e o r j l ∧ SectionPower Q e o F' j ∧
              ∀ k, SectionPower Q e o F' k → SameRow Q k j)) ∧
        ∀ i, Turn Q e o i → ∃ A' B' C' D' : X → X → Prop,
          SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
          SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
          SectionPower Q e o A' o ∧ SectionPower Q e o B' e ∧
          SectionPower Q e o C' r ∧ SectionPower Q e o D' t ∧
          (∀ x a b c d, RayLaw Q e o F' x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d) ∧
          ∀ x z, F' x z → ∃ a b c d g h, A' x a ∧ B' x b ∧ C' x c ∧ D' x d ∧
            IntrinsicSum Q a c g ∧ IntrinsicSum Q b d h ∧ IntrinsicSum Q g h z) ∧
      (∀ a, ap_value Q e o e e a → SameRow Q a e) ∧
      (∀ x z, K x x z → ∃ a b c d h q s m y B C D,
        ap_value Q e o x x a ∧ IntrinsicSum Q e a h ∧
        RayLaw Q e o (fun v u => K v x u) x e b c d ∧
        hs_read Q e o true e x e o q s ∧ IntrinsicSum Q q s e ∧
        am_mul Q e o h s e ∧ am_mul Q e o h q a ∧
        PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
        PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
        ro_positive Q e o m ∧ am_mul Q e o z m e ∧
        rball Q e o y ∧ ap_value Q e o y y q ∧ L y y z ∧
        am_mul Q e o m b B ∧ am_mul Q e o m c C ∧ am_mul Q e o m d D ∧
        hs_cube Q e o s m ∧ hs_cube Q e o q D ∧
        (∃ u v i j, am_mul Q e o s s u ∧ am_mul Q e o q q v ∧
          am_mul Q e o q u i ∧ am_mul Q e o s v j ∧
          am_mul Q e o t i B ∧ am_mul Q e o t j C) ∧
        RayValue Q e o e m B C D e ∧
        ((SameRow Q m D ∧ SameRow Q B C) ↔ Critical Q e o s) ∧
        (Critical Q e o s ↔ SameRow Q a e) ∧
        ∃ h', IntrinsicSum Q q h' s ∧
          (Critical Q e o s ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L h' I F R)) ∧
      (∀ j n l z, rc_count Q e o j → rc_count Q e o n → ZLabel Q e o j l → ZLabel Q e o n z →
        (SameRow Q l z ↔ SameRow Q j n)) ∧
      ∀ j, SectionOrder Q e o K j → rc_count Q e o j ∧
        ∃ h c l, IntrinsicSum Q j e h ∧ ProjectionCensus Q e o j h c ∧
          IntrinsicSum Q l e c ∧ ZLabel Q e o j l ∧ rc_count Q e o l ∧
          (∀ h, rc_count Q e o h → ∃ i a, SameRow Q h i ∧ ZCoeff Q e o l i a) ∧
          (∀ i h a b, ZCoeff Q e o l i a → ZCoeff Q e o l h b → SameRow Q i h → SameRow Q a b) ∧
          (∀ i a, ZCoeff Q e o l i a → (¬ SameRow Q a o ↔ ShellProjection Q e o j i)) ∧
          ∀ z, (∃ i k a, SameRow Q j i ∧ ZCoeff Q e o z i a ∧ ¬ SameRow Q a o ∧
            ZFlux Q e o z i k a o) ↔ SameRow Q z l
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
  have oe := (ro_pos_iff w).mp (ro_unit w)
  have er := roc_next w two
  have rt := roc_next w three
  have tk := roc_next w four
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  refine ⟨r,t,k,f,two,three,four,oe,er,rt,tk,⟨i,n,p,hi,en,ip⟩,
    fun _ => particle_spectrum w kc two three,?_,particle_reference w kc two three,?_,?_,
    fun _ pair => ap_unique w pair (ap_scalar w am_unit),
    fun _ _ hit => particle_reversal w kc lp two three hit,
    fun _ _ _ _ hj hn first second => particle_label_rows w hj hn first second,?_⟩
  · intro mode
    have rk := ro_trans w rt tk
    have ek := ro_trans w er rk
    rcases particle_cutoff w kc two three mode with ko|ke|kr|kt
    · exact ro_strict w (ro_trans w oe ek) (am_rev ko)
    · exact ro_strict w ek (am_rev ke)
    · exact ro_strict w rk (am_rev kr)
    exact ro_strict w tk (am_rev kt)
  · intro x
    exact ⟨particle_column Q e o _ x,
      (particle_span w kc two three (particle_column Q e o _ x) x).1⟩
  · intro F' sec
    exact ⟨particle_span w kc two three sec,
      fun _ _ _ _ _ _ _ _ _ a b => particle_law_unique w kc two three sec a b,
      fun _ _ _ _ _ _ _ _ h j k => particle_samples w kc two three sec h j k,
      fun _ live => particle_gain_iff w kc two three sec live,
      fun _ turn => particle_components w kc two three sec turn⟩
  intro j mode
  obtain ⟨_,_,⟨x,z,fx,_⟩,power⟩ := mode
  obtain ⟨_,_,pow,_⟩ := power e x x z am_one_left fx
  have cj := rpow_count pow
  obtain ⟨h,c,l,jh,census,le,label,cl,_⟩ := particle_census w cj
  exact ⟨cj,h,c,l,jh,census,le,label,cl,particle_terminal w cj label⟩

#print axioms particle_mode_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
