import ParticleOperatorClass
import ParticleOperatorRead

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

/-- Agreement on one diagonal observation on each attained
    shell forces agreement of all four multipliers. -/
theorem particle_operator_probes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (op : SharedOperator Q e o K L 𝓣) (op' : SharedOperator Q e o K L 𝓤)
    (first : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (second : ∀ F' G', 𝓤 F' G' ↔ WeightedSections Q e o K A E F G F' G')
    (common : ∀ a, SectionOrder Q e o K a →
      ∃ x z, ap_value Q e o x x a ∧ OperatorRead Q e o K 𝓣 x z ∧ OperatorRead Q e o K 𝓤 x z) :
    SameRow Q I A ∧ SameRow Q J E ∧ SameRow Q N F ∧ SameRow Q W G := by
  apply particle_distinguish w kc lp two three
  intro a order
  obtain ⟨x,z,xx,left,right⟩ := common a order
  obtain ⟨q,s,m,B,C,D,row⟩ := particle_row_at w kc lp two three xx
  exact ⟨x,q,s,m,B,C,D,z,row,((particle_operator_read w kc lp two three op first row).2 z).mp left,
    ((particle_operator_read w kc lp two three op' second row).2 z).mp right⟩

/-- The four comparisons are sufficient and necessary. The inputs
    are real column evaluations, with the original diagonal retained. -/
theorem particle_operator_tomography (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣) (op' : SharedOperator Q e o K L 𝓤) :
    (∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G') ↔
    ∀ a, SectionOrder Q e o K a →
      ∃ x z, ap_value Q e o x x a ∧ OperatorRead Q e o K 𝓣 x z ∧ OperatorRead Q e o K 𝓤 x z := by
  obtain ⟨_,_,_,_,_,_,_,_,first⟩ := (particle_operator_class w kc lp two three four).mp op
  obtain ⟨_,_,_,_,_,_,_,_,second⟩ := (particle_operator_class w kc lp two three four).mp op'
  constructor
  · intro eq a order
    have ca := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨x,_,_,_,_,_,_,row⟩ := particle_row_count w kc lp two three ca
    obtain ⟨z,hit⟩ := (particle_operator_read w kc lp two three op first row).1
    refine ⟨x,z,row.1,hit,?_⟩
    obtain ⟨H',y,v,out,hy,col,vz⟩ := hit
    exact ⟨H',y,v,(eq _ _).mp out,hy,col,vz⟩
  intro common
  exact particle_operator_rows w first second
    (particle_operator_probes w kc lp two three op op' first second common)

/-- The four scalar rows representing any invariant operator
    are unique, even for the everywhere blank output. -/
theorem particle_operator_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣)
    (first : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (second : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K A E F G F' G') :
    SameRow Q I A ∧ SameRow Q J E ∧ SameRow Q N F ∧ SameRow Q W G :=
  particle_operator_probes w kc lp two three op op first second
    ((particle_operator_tomography w kc lp two three four op op).mp (fun _ _ => Iff.rfl))

#print axioms particle_operator_probes
#print axioms particle_operator_tomography
#print axioms particle_operator_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
