import RHObliqueWitness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Read the oblique operator for every live affine pair. In particular
    the mixed entry of the two deletion columns is three. Both outcomes
    below use the very same table, unit, and chosen turn. -/
def DeletionOperatorLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  OperatorLaws Q e o f i K L ∧ ReciprocalLaws Q e o f i K L ∧
  (∀ x y, ¬ hs_form Q e o true (e,x) (e,y) o →
    let R := Oblique Q e o true (e,x) (e,y)
    (∃ q t, hs_read Q e o true e x e y q t ∧ ObliqueReading Q e o f (e,x) (e,y) q t) ∧
    (FormAdjoint Q e o true R R ↔ ProjectorsCommute Q e o true (e,x) (e,y)) ∧
    (Contractive Q e o R ↔ ProjectorsCommute Q e o true (e,x) (e,y))) ∧
  PositiveExample Q e o f i ∧ NegativeExample Q e o f i

theorem deletion_operator_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : DeletionOperatorLaws Q e o f i K L := by
  have both := reciprocal_laws w pin k' l' hi
  exact ⟨operator_laws w pin k' l' hi,both,fun _ _ => oblique_unit_iff w pin,
    positive_example w pin both,negative_example w pin both⟩

theorem deletion_operator_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ DeletionOperatorLaws Q e o f i K L ∧
      hs_member K L (DeletionOperatorLaws Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := deletion_operator_laws w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem deletion_operator_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ DeletionOperatorLaws Q e o f i K L ∧
      hs_member K L (DeletionOperatorLaws Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,deletion_operator_from_datum h⟩

#print axioms DeletionOperatorLaws
#print axioms deletion_operator_laws
#print axioms deletion_operator_from_datum
#print axioms deletion_operator_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
