import RHMarkerTransport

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


/-- Compare the two scales without postulating a motion, their equality,
    or a common action. Both existences and both directions are supplied. -/
def MarkerFactorLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  AutomorphyLaws Q e o K L ∧ TransverseLaws Q e o f i K L ∧
  ∀ h x y t s H J, EnergyMarker Q e o h x t H → EnergyMarker Q e o h y s J →
    (∃ R S i j p m, hs_defined Q e R ∧ hs_defined Q e S ∧
      hs_preserves Q e o true R ∧ hs_preserves Q e o false S ∧
      ChartLift Q e o R x y i ∧ ChartLift Q e o S x y j ∧
      NormAt Q e o i p ∧ NormAt Q e o j m) ∧
    (∀ sign R S i j p m, hs_preserves Q e o sign R → hs_preserves Q e o sign S →
      ChartLift Q e o R x y i → ChartLift Q e o S x y j →
      NormAt Q e o i p → NormAt Q e o j m → p = m) ∧
    ∀ R S i j p m, hs_preserves Q e o true R → hs_preserves Q e o false S →
      ChartLift Q e o R x y i → ChartLift Q e o S x y j →
      NormAt Q e o i p → NormAt Q e o j m →
    ((∃ l, IntrinsicSum Q p l m ∧ ro_real_square Q e o l) ↔
      ∃ a, IntrinsicSum Q J a H ∧ ro_real_square Q e o a) ∧
    (p = m ↔ H = J) ∧ (p = m ↔ PairedMove Q e o x y) ∧
    (p = m ↔ p = e ∧ m = e) ∧
    ∀ sign, p = m ↔ DensityMatch Q e o f sign x y y

theorem marker_factor_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : MarkerFactorLaws Q e o f i K L := by
  refine ⟨automorphy_laws w pin k' l',transverse_laws w pin k' l' hi,?_⟩
  intro h x y t s H J first second
  exact ⟨marker_motions w first second,fun _ _ _ _ _ _ _ => marker_factor_unique w pin second,
    fun _ _ _ _ _ _ => marker_transport w pin k' l' first second⟩

theorem marker_factor_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ MarkerFactorLaws Q e o f i K L ∧
      hs_member K L (MarkerFactorLaws Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := marker_factor_laws w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem marker_factor_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ MarkerFactorLaws Q e o f i K L ∧
      hs_member K L (MarkerFactorLaws Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,marker_factor_from_datum h⟩

#print axioms MarkerFactorLaws
#print axioms marker_factor_laws
#print axioms marker_factor_from_datum
#print axioms marker_factor_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
