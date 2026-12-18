import RHStabilityTransport
import RHBiClosure


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

theorem locality_member (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ o f, Origin Q o ∧
      hs_member K L (BiGeometry Q e o f ∧ StabilityRestriction Q e o K L ∧
        StabilityTransport Q e o K L) := by
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨o,f,ra_origin w,(hs_member_rule s _).mp
    ⟨bi_geometry w,locality_restriction w,?_⟩⟩
  intro ι I H Y₁ Y₂ Z₁ Z₂ R S phase cross law other move change ball sum
  exact locality_transport w pin k l law other move change ball sum phase cross

/-- The scalar naming condition is needed for the normalized amplitudes.
    Both branches are read on a single selected pair with one origin. -/
theorem locality_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ f i, T f i → (∀ t, Contact.A T e t → ¬ T f t) →
    ∀ d k t p s q x y, T d e → T k e →
      Contact.Agree T f t p → Contact.Agree T f s q → Contact.Agree T f x y →
      Contact.Agree T e t s → Contact.Agree T e p q →
      Contact.Match T d t e x → Contact.Match T d s k x →
      (Contact.Match T d p e y ↔ Contact.Match T d q k y)) :
    let K := PathCompact Q e
    let L := PathPartner Q e
    rax_solution Q e K L ∧ ∃ o f, Origin Q o ∧
      hs_member K L (BiGeometry Q e o f ∧ StabilityRestriction Q e o K L ∧
        StabilityTransport Q e o K L) := by
  obtain ⟨_,_,_,pin⟩ := (table_marked (Q:=Q) (e:=e)).mpr h
  have s := (table_select (Q:=Q) (e:=e) h).1
  exact ⟨s,locality_member s pin⟩

theorem locality_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop),
      rax_solution Q e K L ∧ Origin Q o ∧
      hs_member K L (BiGeometry Q e o f ∧ StabilityRestriction Q e o K L ∧
        StabilityTransport Q e o K L) ∧
      BiGeometry Q e o f ∧ StabilityRestriction Q e o K L ∧ StabilityTransport Q e o K L := by
  obtain ⟨X,Q,e,_,h⟩ := table_exists
  obtain ⟨s,o,f,z,m⟩ := locality_select (Q:=Q) (e:=e) h
  exact ⟨X,Q,e,o,f,PathCompact Q e,PathPartner Q e,s,z,m,hs_member_read m⟩

#print axioms locality_member
#print axioms locality_select
#print axioms locality_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
