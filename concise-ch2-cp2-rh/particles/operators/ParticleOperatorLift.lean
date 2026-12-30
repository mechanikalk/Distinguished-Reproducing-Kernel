import ParticleOperatorProbe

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

/-- Test an operator on the original columns. Its measured
    diagonals must agree with a normalized exchange response.
    No action on a homogeneous section is prescribed. -/
def OperatorMode (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U t k l : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) : Prop :=
  SharedOperator Q e o K L 𝓣 ∧
    ∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W ∧
    ∀ x a q s m B C D, DegreeRow Q e o K x a q s m B C D →
      ∀ z, OperatorRead Q e o K 𝓣 x z ↔ Blend Q e o m B C D I J N W z

/-- Lift a response to an operator, and recover the full graph of
    any operator that passes the same diagonal test. -/
theorem particle_operator_lift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (unit : SameRow Q I e) (mode : ExchangeMode Q e o K U t U k k t l I J N W) :
    OperatorMode Q e o K L U t k l (WeightedSections Q e o K I J N W) ∧
    ∀ 𝓣, SharedOperator Q e o K L 𝓣 → (∀ x a q s m B C D, DegreeRow Q e o K x a q s m B C D →
      ∀ z, OperatorRead Q e o K 𝓣 x z ↔ Blend Q e o m B C D I J N W z) →
      ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G' := by
  have op := particle_weighted_operator w kc lp two three mode.1 mode.2.1 mode.2.2.1 mode.2.2.2.1
  have read : ∀ x a q s m B C D, DegreeRow Q e o K x a q s m B C D →
      ∀ z, OperatorRead Q e o K (WeightedSections Q e o K I J N W) x z ↔ Blend Q e o m B C D I J N W z := by
    intro x a q s m B C D row
    exact (particle_operator_read w kc lp two three op (fun _ _ => Iff.rfl) row).2
  refine ⟨⟨op,I,J,N,W,unit,mode,read⟩,?_⟩
  intro 𝓣 other test
  apply (particle_operator_tomography w kc lp two three four other op).mpr
  intro a order
  have ca := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨x,q,s,m,B,C,D,row⟩ := particle_row_count w kc lp two three ca
  obtain ⟨z,hit⟩ := (particle_operator_read w kc lp two three op (fun _ _ => Iff.rfl) row).1
  exact ⟨x,z,row.1,(test _ _ _ _ _ _ _ _ row z).mpr ((read _ _ _ _ _ _ _ _ row z).mp hit),hit⟩

/-- The paired count is exactly one more than the label of
    the corresponding lifted response. -/
theorem particle_operator_modes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    ∀ l, (∃ 𝓣, OperatorMode Q e o K L U t k l 𝓣) ↔ ∃ 𝒮 a b, SharedAtom Q e o K L 𝒮 ∧ SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b := by
  intro l
  have count := particle_sector_modes w kc lp two three four third twice neg rt l
  constructor
  · rintro ⟨_,_,I,J,N,W,unit,mode,_⟩
    exact count.mp ⟨I,J,N,W,unit,mode⟩
  intro seen
  obtain ⟨_,_,_,_,unit,mode⟩ := count.mpr seen
  exact ⟨_,(particle_operator_lift w kc lp two three four unit mode).1⟩

/-- Equality of labels detects equality on every section, in both
    directions. In particular there is no unobserved freedom off
    the diagonal once the normalized response is fixed. -/
theorem particle_operator_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (left : OperatorMode Q e o K L U t k l 𝓣) (right : OperatorMode Q e o K L U t k z 𝓤) :
    (∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G') ↔ SameRow Q l z := by
  obtain ⟨op,I,J,N,W,ie,m,read⟩ := left
  obtain ⟨op',A,E,F,G,ae,n,read'⟩ := right
  have first := (particle_operator_lift w kc lp two three four ie m).2 _ op read
  have second := (particle_operator_lift w kc lp two three four ae n).2 _ op' read'
  obtain ⟨pair,rest⟩ := particle_exchange_separate w kc lp two three four third twice neg rt ie ae m n
  constructor
  · intro same
    have other : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K A E F G F' G' :=
      fun _ _ => (same _ _).trans (second _ _)
    exact pair.mpr (particle_operator_unique w kc lp two three four op first other).2.1
  intro lz
  exact particle_operator_rows w first second ⟨am_trans ie (am_rev ae),pair.mp lz,rest lz⟩

#print axioms OperatorMode
#print axioms particle_operator_lift
#print axioms particle_operator_modes
#print axioms particle_operator_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
