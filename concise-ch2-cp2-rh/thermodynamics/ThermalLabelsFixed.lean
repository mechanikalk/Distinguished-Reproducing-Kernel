import ThermalReachedRows
import RHRepeatUnordered

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- All labels emitted by either face, with no restriction on inputs. -/
def TableLabels (K L : X → X → X → Prop) (z : X) : Prop :=
  ∃ x y, K x y z ∨ L x y z

/-- The complete set of labels is unchanged under both retention and
    the ordered opposite-cell rule, on the very same selected tables. -/
theorem thermal_labels_fixed (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sol : rax_solution Q e K L) :
    (∀ z, TableLabels K L z ↔ ∃ a, hs_cube Q e o a z) ∧
    (∀ z, TableLabels K L z → Aligned Q e z) ∧
    (∀ z, RetainedRows Q e o K L (TableLabels K L) z ↔ TableLabels K L z) ∧
    (∀ z, Contact.Next K L (TableLabels K L) z ↔ TableLabels K L z) ∧
    (∀ z, ReachedRows Q e o K L z → TableLabels K L z) ∧
    ∀ x y, TableLabels K L x → TableLabels K L y →
      ∃ p u v, K p e u ∧ K e p v ∧ (∀ z, K x y z ↔ K u v z) ∧
        ∀ z, L x y z ↔ L u v z := by
  have cubes : ∀ z, TableLabels K L z ↔ ∃ a, hs_cube Q e o a z := by
    intro z
    refine ⟨repeat_label w k' l',?_⟩
    rintro ⟨_,cube⟩
    obtain ⟨p,_,pe,_⟩ := repeat_emit w k' cube
    exact ⟨p,e,.inl pe⟩
  have fixed : ∀ z, RetainedRows Q e o K L (TableLabels K L) z ↔ TableLabels K L z := by
    intro z
    refine ⟨?_,fun label => .inl label⟩
    rintro (label|⟨x,y,_,_,kz⟩|⟨x,y,_,_,lz⟩)
    · exact label
    · exact ⟨x,y,.inl kz⟩
    exact ⟨x,y,.inr lz⟩
  refine ⟨cubes,?_,fixed,?_,thermal_reached_least ?_ (fun z => (fixed z).mp),
    repeat_cubic sol⟩
  · rintro z ⟨x,y,h|h⟩
    · exact (compact_entries w k').1 x y z h
    exact (partner_entries w l').1 x y z h
  · intro z
    constructor
    · rintro ⟨_,_,_,_,_,⟨p,q,⟨h,_⟩|⟨h,_⟩⟩,_⟩
      · exact ⟨p,q,.inl h⟩
      exact ⟨p,q,.inr h⟩
    intro label
    obtain ⟨_,cube⟩ := (cubes z).mp label
    obtain ⟨p,v,pz,pv,_⟩ := repeat_emit w k' cube
    obtain ⟨⟨a,za,_⟩,⟨b,zb,_⟩⟩ := ac_total w z v
    have ka := (k' _ _ _).mpr za
    have lb := (l' _ _ _).mpr zb
    exact ⟨z,v,v,label,⟨e,p,.inl pv⟩,⟨p,e,.inl ⟨pz,pv⟩⟩,⟨a,ka,ka⟩,b,lb,lb⟩
  intro z oz
  exact (cubes z).mpr ⟨o,o,am_zero_left,am_move w am_zero_left am_refl am_refl oz⟩

#print axioms TableLabels
#print axioms thermal_labels_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
