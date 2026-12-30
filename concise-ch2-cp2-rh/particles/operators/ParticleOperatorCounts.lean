import ParticleOperatorPowers
import ParticleOperatorLift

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

/-- Identify the response of the family singled out by products
    without consulting any response in the product test. -/
theorem particle_operator_primitive (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    ∀ 𝒮, SharedAtom Q e o K L 𝒮 → ∃ a b l 𝓣,
        SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b ∧ OperatorMode Q e o K L U t k l 𝓣 ∧
        ((VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ SameRow Q l t) := by
  intro 𝒮 atom
  obtain ⟨j,m,c,l,I,J,N,W,order,same,_,_,lc,label,unit,mode,census,_⟩ :=
    particle_sector_census w kc lp two three four third twice neg rt atom
  obtain ⟨A,_,_,_,one,_,_,atThree,_⟩ := particle_labels w kc two three four
  have cj := ((particle_order_range w kc two three four).mp order).1
  have matchLabel := particle_label_rows w cj (count_one w) label one
  have matchFamily := particle_sector_equal (n:=e) w kc two three order
  have primitive := particle_primitive (𝒮:=𝒮) w kc lp two three four third
  refine ⟨m,c,l,_,(census m c).mpr ⟨am_refl,am_refl⟩,lc,
    (particle_operator_lift w kc lp two three four unit mode).1,?_⟩
  constructor
  · intro test
    have eq := primitive.mp test
    have je := matchFamily.mp (fun F' => (same F').symm.trans (eq F'))
    exact am_trans (matchLabel.mpr je) atThree
  intro lt
  have je := matchLabel.mp (am_trans lt (am_rev atThree))
  exact primitive.mpr (fun F' => (same F').trans (matchFamily.mpr je F'))

/-- Every admitted label has a lift. The four labels are ordered
    and exhaustive, and the unit-order family has a unique lift. -/
theorem particle_operator_labels (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    (∃ A B C, SameRow Q A t ∧ ro_less Q e o o A ∧ ro_less Q e o A B ∧ ro_less Q e o B C ∧
        ∀ l, (∃ 𝓣, OperatorMode Q e o K L U t k l 𝓣) ↔ SameRow Q l o ∨ SameRow Q l A ∨ SameRow Q l B ∨ SameRow Q l C) ∧
    ∃ 𝓣, OperatorMode Q e o K L U t k t 𝓣 ∧
        ∀ 𝓤, OperatorMode Q e o K L U t k t 𝓤 → ∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G' := by
  obtain ⟨A,B,C,_,_,_,_,atThree,oa,ab,bc,range⟩ := particle_labels w kc two three four
  have all : ∀ l, (∃ 𝓣, OperatorMode Q e o K L U t k l 𝓣) ↔
      SameRow Q l o ∨ SameRow Q l A ∨ SameRow Q l B ∨ SameRow Q l C := by
    intro l
    have spec := (particle_exchange_spectrum (l:=l) w kc lp two three four third twice neg rt).2
    constructor
    · rintro ⟨_,_,I,J,N,W,unit,mode,_⟩
      exact (range l).mp (spec.mp ⟨I,J,N,W,unit,mode⟩)
    intro found
    obtain ⟨_,_,_,_,unit,mode⟩ := spec.mpr ((range l).mpr found)
    exact ⟨_,(particle_operator_lift w kc lp two three four unit mode).1⟩
  obtain ⟨𝓣,hit⟩ := (all t).mpr (.inr (.inl (am_rev atThree)))
  exact ⟨⟨A,B,C,atThree,oa,ab,bc,all⟩,𝓣,hit,
    fun _ other => (particle_operator_distinct w kc lp two three four third twice neg rt hit other).mpr am_refl⟩

#print axioms particle_operator_primitive
#print axioms particle_operator_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
