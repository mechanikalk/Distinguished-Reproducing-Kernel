import SignedAltReport
import SignedFieldCol

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Movement still fails with the other three tests present. -/
theorem hs_alt_static :
    ∃ (Q : Option (Bool × Bool) → Option (Bool × Bool) → Prop), ∃ e o f R,
      hs_local_plane Q e o f R ∧ hs_interchange Q e ∧
      (∃ S x y, hs_sections Q S ∧ S x y) ∧
      ¬ (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) := by
  obtain ⟨Q,e,o,f,R,s,test,fail⟩ := hs_col_missing
  have p := hs_local_forget s
  obtain ⟨_,_,ek⟩ := hs_col_axis p (hs_shift_marks p).1
  obtain ⟨S,sec,⟨x,y,hit⟩,_⟩ := hs_alt_sections p.1 ek s.2.2.1
  exact ⟨Q,e,o,f,R,p,test,⟨S,x,y,sec,hit⟩,fail⟩

/-- Even commutation, the comparison and motion together do not
    supply the shared input on a live axis of the field example. -/
theorem hs_alt_no_column :
    ∃ (X : Type) (Q : X → X → Prop), ∃ e o f R,
      hs_local_plane Q e o f R ∧
      (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
      (∃ S x y, hs_sections Q S ∧ S x y) ∧ hs_pair_order Q ∧
      (∀ k, ¬ Origin Q k → ¬ hs_interchange Q k) ∧ ¬ ∃ i K L, rax_solution Q i K L := by
  obtain ⟨_,⟨R,s⟩,move,none,fail⟩ := hs_field_col_missing
  have p := hs_local_forget s
  obtain ⟨_,_,ek⟩ := hs_col_axis p (hs_shift_marks p).1
  obtain ⟨S,sec,⟨x,y,hit⟩,_⟩ := hs_alt_sections p.1 ek s.2.2.1
  have hom := (hs_col_free p).mp ((hs_col_collective p).mp move)
  exact ⟨_,_,_,_,_,R,p,move,⟨S,x,y,sec,hit⟩,hs_alt_order p hom sec hit,none,fail⟩

theorem hs_alt_example :
    ∃ (X : Type) (Q : X → X → Prop), ∃ e o f R k S x y,
      hs_local_plane Q e o f R ∧
      (∀ x, ∃ G a b, hs_col_action Q G ∧ G x a ∧ ¬ hs_col Q x a b) ∧
      ¬ Origin Q k ∧ hs_interchange Q k ∧ hs_sections Q S ∧ S x y := by
  obtain ⟨X,Q,i,_,_,K,L,g,_⟩ := hs_example
  obtain ⟨⟨e,o,f,R,s⟩,move,⟨k,nk,test⟩,S,x,y,sec,hit⟩ := hs_alt_joint.mpr ⟨i,K,L,g.2.1⟩
  exact ⟨X,Q,e,o,f,R,k,S,x,y,s,move,nk,test,sec,hit⟩

#print axioms hs_alt_static
#print axioms hs_alt_no_column
#print axioms hs_alt_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
