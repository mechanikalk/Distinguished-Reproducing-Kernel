import ParticleTenComplete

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

/-- One and the same order controls the admissible coefficients,
    the thermal projection counts and the normalized exchange label. -/
theorem particle_rank_census (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    ∀ j, SectionOrder Q e o K j →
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
        Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧ ReportSlots Q e o r t j a b c d := by
  intro j order
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨m,c,l,jm,census,lc,label,_,unique,_⟩ := particle_census w cj
  obtain ⟨_,mm,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cj jm))) m
  have same := ((thermal_census_shape w cj (an_swap w jm) mm).mp census).2
  have mc := am_move w mm am_refl am_refl (am_rev same)
  obtain ⟨I,J,N,W,unit,mode⟩ :=
    (particle_exchange_spectrum w kc lp two three four third twice neg rt).2.mpr ⟨j,order,label⟩
  exact ⟨m,c,l,I,J,N,W,jm,census,mc,lc,label,unit,mode,unique,
    fun _ => particle_slot_index w kc two three four order,
    fun _ => particle_chart_complete w kc two three four order,
    fun _ _ _ _ => particle_slot_iff w kc two three four order⟩

#print axioms particle_rank_census
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
