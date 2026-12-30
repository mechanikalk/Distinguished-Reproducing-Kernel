import ParticleOperatorCounts
import ParticleOperatorScalar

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

/-- Which minimal families arise by multiplication, and which
    normalized exchange measurements determine an operator on
    the entire compact span? Both questions use the same unit. -/
theorem particle_operator_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k U,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧ am_mul Q e o r t U ∧
      TransferTest Q e o K r t t r e ∧ ReportRates Q e o K r t U t U k k t ∧
      (∃ F' G' H', PowerSpace Q e o K e F' ∧ PowerSpace Q e o K r G' ∧
      PowerSpace Q e o K t H' ∧ F' e e ∧ G' e e ∧ H' e e ∧ F' o o ∧ G' o o ∧ H' o o ∧
      SectionProduct Q e o F' F' G' ∧ SectionProduct Q e o F' G' H') ∧
      (VariableAtom Q e o K L (PowerSpace Q e o K e) ∧ ¬ ProductMember Q e o K L (PowerSpace Q e o K e)) ∧
      (∀ 𝒮, (VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ (∀ F', 𝒮 F' ↔ PowerSpace Q e o K e F')) ∧
      (∀ 𝓣, SharedOperator Q e o K L 𝓣 ↔
        ∃ I J N W, Aligned Q e I ∧ Aligned Q e J ∧ Aligned Q e N ∧ Aligned Q e W ∧
      (∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')) ∧
      (∀ I J N W, Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
        SharedOperator Q e o K L (WeightedSections Q e o K I J N W)) ∧
      (∀ 𝓣 𝒮, SharedOperator Q e o K L 𝓣 → SharedAtom Q e o K L 𝒮 →
        ∃ l, Aligned Q e l ∧
        (∀ F' G' x y z, 𝒮 F' → 𝓣 F' G' → F' x y → G' x z → am_mul Q e o l y z) ∧
        ∀ u, (∀ F' G' x y z, 𝒮 F' → 𝓣 F' G' → F' x y → G' x z → am_mul Q e o u y z) →
          SameRow Q u l) ∧
      (∀ 𝓣 𝓤, SharedOperator Q e o K L 𝓣 → SharedOperator Q e o K L 𝓤 →
        ((∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G') ↔ ∀ a, SectionOrder Q e o K a →
      ∃ x z, ap_value Q e o x x a ∧ OperatorRead Q e o K 𝓣 x z ∧ OperatorRead Q e o K 𝓤 x z)) ∧
      (∀ l, (∃ 𝓣, OperatorMode Q e o K L U t k l 𝓣) ↔ ∃ 𝒮 a b, SharedAtom Q e o K L 𝒮 ∧ SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b) ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 → ∃ a b l 𝓣,
        SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b ∧ OperatorMode Q e o K L U t k l 𝓣 ∧
        ((VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ SameRow Q l t)) ∧
      (∀ 𝓣 𝓤 l z, OperatorMode Q e o K L U t k l 𝓣 → OperatorMode Q e o K L U t k z 𝓤 →
        ((∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G') ↔ SameRow Q l z)) ∧
      (∃ A B C, SameRow Q A t ∧ ro_less Q e o o A ∧ ro_less Q e o A B ∧ ro_less Q e o B C ∧
        ∀ l, (∃ 𝓣, OperatorMode Q e o K L U t k l 𝓣) ↔ SameRow Q l o ∨ SameRow Q l A ∨ SameRow Q l B ∨ SameRow Q l C) ∧
      ∃ 𝓣, OperatorMode Q e o K L U t k t 𝓣 ∧
        ∀ 𝓤, OperatorMode Q e o K L U t k t 𝓤 → ∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G'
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
  exact ⟨r,t,k,U,two,three,four,rt,
    (particle_transfer_test w kc lp two three).mpr ⟨am_refl,am_refl,am_refl⟩,
    (particle_report_rates w kc lp two three four rt).mpr ⟨am_refl,am_refl,am_refl,am_refl,am_refl,am_refl⟩,
    particle_column_products w kc lp two three third,
    (particle_primitive w kc lp two three four third).mpr (fun _ => Iff.rfl),
    fun _ => particle_primitive w kc lp two three four third,
    fun _ => particle_operator_class w kc lp two three four,
    fun _ _ _ _ => particle_weighted_operator w kc lp two three,
    fun _ _ => particle_operator_scalar w kc lp two three four,
    fun _ _ => particle_operator_tomography w kc lp two three four,
    particle_operator_modes w kc lp two three four third twice neg rt,
    particle_operator_primitive w kc lp two three four third twice neg rt,
    fun _ _ _ _ => particle_operator_distinct w kc lp two three four third twice neg rt,
    particle_operator_labels w kc lp two three four third twice neg rt⟩

#print axioms particle_operator_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
