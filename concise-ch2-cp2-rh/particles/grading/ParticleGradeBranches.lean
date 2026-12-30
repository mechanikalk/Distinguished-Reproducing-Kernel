import ParticleGradeSelection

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

/-- Both outcomes are realized. The label zero fixes every
    section. Across all changing witnesses both the label and the
    complete graph of the operator are unique. -/
theorem particle_grade_branches (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    (∃ 𝓤, ExchangeReading Q e o K L U t k o 𝓤 ∧ ProductRule Q e o K L 𝓤 ∧
        ∀ F' G', 𝓤 F' G' → Equivalent F' G') ∧
    ∃ 𝓣, OperatorMode Q e o K L U t k t 𝓣 ∧ (ExchangeReading Q e o K L U t k t 𝓣 ∧ ProductRule Q e o K L 𝓣 ∧ ChangesSection Q 𝓣) ∧
      ∀ 𝓤 l, (ExchangeReading Q e o K L U t k l 𝓤 ∧ ProductRule Q e o K L 𝓤 ∧ ChangesSection Q 𝓤) →
        SameRow Q l t ∧ (∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G') := by
  obtain ⟨⟨_,_,_,_,_,_,_,all⟩,𝓣,normal,_⟩ := particle_operator_labels w kc lp two three four third twice neg rt
  obtain ⟨𝓤,zero⟩ := (all o).mpr (.inl am_refl)
  obtain ⟨read,rule⟩ := (particle_grade_selection w kc lp two three four third twice neg rt).mpr ⟨zero,.inl am_refl⟩
  have fixed : ∀ F' G', 𝓤 F' G' → Equivalent F' G' := by
    intro F' G' out x y
    obtain ⟨sec,sec'⟩ := zero.1.2.1 _ _ out
    have same : ∀ {u v}, F' x u → G' x v → SameRow Q u v := by
      intro u v fu gv
      obtain ⟨a,ua⟩ := (an_group w).reversible.onto u v
      rcases ro_cases w a with ao | na
      · exact (rc_add_zero w ao).mp ua
      have ne : ¬ SameRow Q u v := fun uv => na ((an_group w).cancel ua
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) u).2 (am_rev uv))
      exact False.elim ((particle_grade_change w kc lp two three four third twice neg rt zero).mp
        ⟨F',G',x,u,v,out,fu,gv,ne⟩ am_refl)
    obtain ⟨_,fx⟩ := (particle_span w kc two three sec x).1
    obtain ⟨_,gx⟩ := (particle_span w kc two three sec' x).1
    exact ⟨fun fy => particle_section_rows w kc sec' gx (am_rev (same fy gx)),
      fun gy => particle_section_rows w kc sec fx (same fx gy)⟩
  refine ⟨⟨𝓤,read,rule,fixed⟩,𝓣,normal,(particle_grade_changing w kc lp two three four third twice neg rt).mpr ⟨normal,am_refl⟩,?_⟩
  intro 𝓤 l test
  obtain ⟨other,lt⟩ := (particle_grade_changing w kc lp two three four third twice neg rt).mp test
  exact ⟨lt,(particle_operator_distinct w kc lp two three four third twice neg rt normal other).mpr (am_rev lt)⟩

/-- Match the independent product test on families to the test
    on operators through actual thermal report counts. -/
theorem particle_grade_primitive (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (normal : OperatorMode Q e o K L U t k t 𝓣) :
    ∀ 𝒮, SharedAtom Q e o K L 𝒮 →
        ∃ a b l 𝓤, SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b ∧
          OperatorMode Q e o K L U t k l 𝓤 ∧
          ((VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ (∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G')) := by
  intro 𝒮 atom
  obtain ⟨a,b,l,𝓤,counts,lb,mode,primitive⟩ := particle_operator_primitive w kc lp two three four third twice neg rt 𝒮 atom
  have eq := particle_operator_distinct w kc lp two three four third twice neg rt normal mode
  exact ⟨a,b,l,𝓤,counts,lb,mode,primitive.trans ⟨fun lt => eq.mpr (am_rev lt),
    fun same => am_rev (eq.mp same)⟩⟩

#print axioms particle_grade_branches
#print axioms particle_grade_primitive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
