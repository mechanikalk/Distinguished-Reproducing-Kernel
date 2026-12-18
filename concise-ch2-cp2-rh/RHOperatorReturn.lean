import RHIndexLaws
import RHObliqueLaws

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

def OperatorLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  ProjectorLaws Q e o f i K L ∧ IndexLaws Q e o ∧
    (∀ sign (A B : X × X) d, hs_form Q e o sign A B d → ¬ SameRow Q d o →
      let R := Oblique Q e o sign A B
      hs_defined Q e R ∧ (∀ U V, Chain R R U V ↔ R U V) ∧
      (∀ t, CarrierTrace Q e o f R t ↔ t = e) ∧
      FormAdjoint Q e o sign R (Oblique Q e o sign B A) ∧
      (FormAdjoint Q e o sign R R ↔ SamePolar Q e o sign A.1 A.2 B.1 B.2)) ∧
    (∀ (A B : X × X) q t, hs_read Q e o true A.1 A.2 B.1 B.2 q t →
      ¬ hs_form Q e o true A B o → ObliqueReading Q e o f A B q t)

theorem operator_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : OperatorLaws Q e o f i K L :=
  ⟨projector_laws w pin k' l' hi,index_laws w pin,fun _ _ _ _ ab nd =>
    ⟨fun _ => oblique_total w ab nd,fun _ _ => oblique_idempotent w,
      fun _ => oblique_trace w pin ab nd,oblique_adjoint w,oblique_self w ab nd⟩,
    fun _ _ _ _ => oblique_reading w pin⟩

theorem operator_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ OperatorLaws Q e o f i K L ∧
      hs_member K L (OperatorLaws Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := operator_laws w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem operator_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ OperatorLaws Q e o f i K L ∧
      hs_member K L (OperatorLaws Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,operator_from_datum h⟩

#print axioms OperatorLaws
#print axioms operator_laws
#print axioms operator_from_datum
#print axioms operator_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
