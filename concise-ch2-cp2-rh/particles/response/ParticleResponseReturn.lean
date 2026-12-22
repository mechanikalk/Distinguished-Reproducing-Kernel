import ParticleComparison
import ParticleCalibration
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

/-- Determine the measured weight on the compact radial observations,
    then classify the proportional responses of its formal divergence.
    The action is a mathematical construction. No assertion about
    physical evolution or an external particle list enters the proof. -/
theorem particle_response_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k h p g A B C, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      am_mul Q e o t h e ∧ IntrinsicSum Q h h p ∧ IntrinsicSum Q e g o ∧ Aligned Q e g ∧ Aligned Q e o ∧
      (∀ j, SectionOrder Q e o K j ↔ SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (∀ a, rc_count Q e o a → ∃ x q s m B C D, DegreeRow Q e o K x a q s m B C D) ∧
      (∀ x, ∃ a q s m B C D, DegreeRow Q e o K x a q s m B C D ∧
        ((SameRow Q m D ∧ SameRow Q B C) ↔ Critical Q e o s) ∧
        (Critical Q e o s ↔ SameRow Q a e) ∧
        ∃ h', IntrinsicSum Q q h' s ∧
          (Critical Q e o s ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L h' I F R)) ∧
      (∀ x a q s m B C D, DegreeRow Q e o K x a q s m B C D → ∃ h b c y u S j, IntrinsicSum Q e a h ∧ am_mul Q e o s s b ∧
        am_mul Q e o h b s ∧ am_mul Q e o h h c ∧
        ChartBack Q e o true x x x y ∧ ChartMetric Q e o true x x y x ∧
        am_mul Q e o c x y ∧ ap_value Q e o y x u ∧ am_mul Q e o a c u ∧
        (∃ v, am_mul Q e o b b v ∧ am_mul Q e o u v S) ∧
        am_mul Q e o q s S ∧ am_mul Q e o q S j ∧ am_mul Q e o t j C ∧
        (∀ T, am_mul Q e o t T C ↔ SameRow Q T j) ∧
        ∀ q' s' T, hs_read Q e o true e x e o q' s' → (am_mul Q e o q' s' T ↔ SameRow Q T S)) ∧
      (∀ I J N W A E F G, (∀ a, SectionOrder Q e o K a → ∃ x q s m B C D z,
          DegreeRow Q e o K x a q s m B C D ∧ Blend Q e o m B C D I J N W z ∧ Blend Q e o m B C D A E F G z) →
        SameRow Q I A ∧ SameRow Q J E ∧ SameRow Q N F ∧ SameRow Q W G) ∧
      (∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
        ∃ I J N W, Aligned Q e I ∧ Aligned Q e J ∧ Aligned Q e N ∧ Aligned Q e W ∧
          DegreeCoordinates Q e o h p a b c d I J N W ∧
          ∀ x u q s m B C D z, DegreeRow Q e o K x u q s m B C D →
            (Blend Q e o m B C D I J N W z ↔ RayValue Q e o q a b c d z)) ∧
      (∀ I J N W, Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
        ∃ a b c d, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
          DegreeCoordinates Q e o h p a b c d I J N W ∧
          ∀ x u q s m B C D z, DegreeRow Q e o K x u q s m B C D →
            (Blend Q e o m B C D I J N W z ↔ RayValue Q e o q a b c d z)) ∧
      ZLabel Q e o o o ∧ ZLabel Q e o e A ∧ ZLabel Q e o r B ∧ ZLabel Q e o t C ∧
      SameRow Q A t ∧ ro_less Q e o o A ∧ ro_less Q e o A B ∧ ro_less Q e o B C ∧
      (∀ l, (∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) ↔
        SameRow Q l o ∨ SameRow Q l A ∨ SameRow Q l B ∨ SameRow Q l C) ∧
      (¬ SameRow Q o A) ∧ (¬ SameRow Q o B) ∧ (¬ SameRow Q o C) ∧
      (¬ SameRow Q A B) ∧ (¬ SameRow Q A C) ∧ (¬ SameRow Q B C) ∧
      ContractionLaw Q e o K o o e g ∧
      ∀ i j U V, Aligned Q e i → Aligned Q e j → Aligned Q e U → Aligned Q e V →
        ContractionLaw Q e o K i j U V →
        SameRow Q i o ∧ SameRow Q j o ∧ SameRow Q U e ∧ SameRow Q V g ∧
        (∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
          ∃ A E F G, FluxAction Q e o U V r t k a b c d A E F G ∧
            Aligned Q e A ∧ Aligned Q e E ∧ Aligned Q e F ∧ Aligned Q e G ∧
            ∀ i j n l, FluxAction Q e o U V r t k a b c d i j n l →
              SameRow Q i A ∧ SameRow Q j E ∧ SameRow Q n F ∧ SameRow Q l G) ∧
        RadialMode Q e o K U V r t k o e o o o ∧
        (∀ l, (∃ a b c d, RadialMode Q e o K U V r t k l a b c d) ↔
          ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) ∧
        (∀ l, (∃ b c d, RadialMode Q e o K U V r t k l e b c d) ↔
          ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) ∧
        (∀ l a b c d, RadialMode Q e o K U V r t k l a b c d →
          ((¬ SameRow Q a o) ∧ ∃ B C D, RadialMode Q e o K U V r t k l e B C D ∧
            am_mul Q e o a B b ∧ am_mul Q e o a C c ∧ am_mul Q e o a D d) ∧
          ∀ A E F G, FluxAction Q e o U V r t k a b c d A E F G →
            ∀ q y z, RayValue Q e o q a b c d y → RayValue Q e o q A E F G z → am_mul Q e o l y z) ∧
        ∀ l z b c d B C D, RadialMode Q e o K U V r t k l e b c d →
          RadialMode Q e o K U V r t k z e B C D →
          (SameRow Q l z ↔ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) ∧
          (SameRow Q b B → SameRow Q l z)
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
  have rg := az_diff_axis w am_unit (am_null w) neg
  obtain ⟨A,B,C,blank,unit',middle,top,eq,pa,pb,pc,range⟩ := particle_labels w kc two three four
  obtain ⟨front,back⟩ := particle_change w kc lp two three third twice
  refine ⟨r,t,k,h,p,g,A,B,C,two,three,four,third,twice,neg,rg,am_null w,
    fun _ => particle_spectrum w kc two three,
    fun _ count => particle_row_count w kc lp two three count,particle_calibration w kc lp two three,
    fun _ _ _ _ _ _ _ _ row => particle_contraction w kc lp two three row,
    fun _ _ _ _ _ _ _ _ same => particle_distinguish w kc lp two three same,
    front,back,blank,unit',middle,top,eq,pa,pb,pc,range,
    ro_strict w pa,ro_strict w (ro_trans w pa pb),ro_strict w (ro_trans w pa (ro_trans w pb pc)),
    ro_strict w pb,ro_strict w (ro_trans w pb pc),ro_strict w pc,particle_weight w kc lp two three neg,?_⟩
  intro i j U V ri rj ru rv law
  obtain ⟨io,jo,ue,vg⟩ := particle_weight_unique w kc lp two three third twice neg ri rj ru rv law
  have inv := (ag_rows w am_refl vg am_refl).mpr neg
  exact ⟨io,jo,ue,vg,particle_comparison w kc lp two three four third twice ue inv ru rv⟩

#print axioms particle_response_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
