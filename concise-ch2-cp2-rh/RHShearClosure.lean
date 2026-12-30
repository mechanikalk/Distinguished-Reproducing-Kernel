import RHShearUnits
import RHShearControls

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Even for the original observation test, the cubic graph
    characterizes every candidate pair. If one proposes independent
    degree rows, both must be the row of the threefold unit sum. -/
theorem shear_equation (h : Concise.ContactInput.datum Q) :
    let T := ContactLevel Q
    let step (x y p z : X) := ∃ a, ContactProduct T x y p a ∧ IntrinsicSum T p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    let B (x y p z : X) := (T x y ∧ Origin T z) ∨
      (¬ T x y ∧ ∃ b n, Origin T b ∧ IntrinsicSum T x n b ∧ C n y z p)
    (∃ i, T i i) ∧ ∀ i, T i i →
    (∀ U V, Concise.ContactInput.observe Q i U V ↔
      (∀ x y z, U x y z ↔ C x y i z) ∧ (∀ x y z, V x y z ↔ B x y i z)) ∧
    ∃ o b c, Origin Q o ∧ IntrinsicSum Q i i b ∧ IntrinsicSum Q b i c ∧
      ∀ a d, Concise.ContactInput.observe Q i (rgc_eval Q i o a) (rgc_partner Q i o d) ↔
        SameRow Q a c ∧ SameRow Q d c := by
  intro T step C B
  obtain ⟨_,_,e,_,joint⟩ := shear_input h
  obtain ⟨_,_,units,tables,_⟩ := shear_selection h
  refine ⟨⟨e,(shear_common joint).2.1⟩,?_⟩
  intro i ii
  obtain ⟨K,L,s⟩ := (units i).mpr ii
  obtain ⟨o,b,c,blank,dbl,triple,_,eq,powers,_⟩ := hs_exact_equations s
  obtain ⟨_,first,second⟩ := (tables i K L).mp s
  refine ⟨?_,o,b,c,blank,dbl,triple,powers⟩
  intro U V
  apply (eq U V).trans
  exact and_congr
    ⟨fun a x y z => (a x y z).trans (first x y z),
      fun a x y z => (a x y z).trans (first x y z).symm⟩
    ⟨fun a x y z => (a x y z).trans (second x y z),
      fun a x y z => (a x y z).trans (second x y z).symm⟩

/-- Construct an instance and store the original datum, the local
    return criterion, the selection, and the rule for reading proofs. -/
theorem shear_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧ DistinctAxis Q e ∧
    hs_member K L (Concise.ContactInput.datum Q ∧
    (let T := ContactLevel Q
    let S (x y : X) := ∃ b n, Origin T b ∧ IntrinsicSum T y n b ∧ T x n
    Concise.ContactInput.datum Q ↔
    (Equivalent Q T ∨ Equivalent Q S) ∧ ¬ Equivalent T S ∧
    Equivalent (ContactLevel S) T ∧
    ∃ e, DistinctAxis T e ∧ (∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    ∃ R f, hs_perp_motion T R ∧ R f e ∧
    ∀ z, ContactArea T e f e z ↔
      ∀ u v k l i j, ContactColumn T e f u i → ContactColumn T e f v j →
        ∃ t, ContactMinor T u v k l z t ∧ ContactMinor T i j k l e t) ∧
    (let T := ContactLevel Q
    let step (x y p z : X) := ∃ a, ContactProduct T x y p a ∧ IntrinsicSum T p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    let B (x y p z : X) := (T x y ∧ Origin T z) ∨
      (¬ T x y ∧ ∃ b n, Origin T b ∧ IntrinsicSum T x n b ∧ C n y z p)
    (∃ i, T i i) ∧ ∀ i, T i i →
    (∀ U V, Concise.ContactInput.observe Q i U V ↔
      (∀ x y z, U x y z ↔ C x y i z) ∧ (∀ x y z, V x y z ↔ B x y i z)) ∧
    ∃ o b c, Origin Q o ∧ IntrinsicSum Q i i b ∧ IntrinsicSum Q b i c ∧
      ∀ a d, Concise.ContactInput.observe Q i (rgc_eval Q i o a) (rgc_partner Q i o d) ↔
        SameRow Q a c ∧ SameRow Q d c) ∧
    (let T := ContactLevel Q
    (∃ e K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧
      (∀ i, T i i ↔ ∃ R, Bridge Q Q R ∧ TableAction K R ∧ TableAction L R ∧ R e i) ∧
      ∃ a U V, T a a ∧ DistinctAxis Q a ∧ ¬ Contact.Row Q e a ∧
        rax_solution Q a U V ∧
        ¬ ((∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z))) ∧
    ∀ e, T e e → ∃ o b c, Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      (∀ u v i j, Concise.ContactInput.observe Q e
      (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
        SameRow Q u e ∧ SameRow Q v e ∧ SameRow Q i c ∧ SameRow Q j c) ∧
      (DistinctAxis Q e → ∀ u v i j, Concise.ContactInput.observe Q e
      (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
        u = e ∧ v = e ∧ i = c ∧ j = c)) ∧ (∀ Z, Z ↔ hs_member K L Z)) := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  exact ⟨X,Q,e,K,L,h,s,pin,(hs_member_rule s _).mp
    ⟨h,shear_return,shear_equation h,shear_units h,hs_member_rule s⟩⟩

#print axioms shear_equation
#print axioms shear_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
