import RHRecoveryTests
import RHShearClosure
import RHCancelDatum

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop}

/-- No frame, shift, turn, kernel, or choice of exponent is supplied.
    The same tests select the two graphs at every diagonal contact.
    Equality of names is needed only in the final implication. -/
theorem recovery_select (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    let step (x y p z : X) := ∃ a, ContactProduct Q x y p a ∧ IntrinsicSum Q p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    let B (x y p z : X) := (Q x y ∧ Origin Q z) ∨
      (¬ Q x y ∧ ∃ b n, Origin Q b ∧ IntrinsicSum Q x n b ∧ C n y z p)
    Q e e ∧
    (∀ i, Q i i →
      (∀ U V, Concise.ContactInput.observe Q i U V ↔
        (∀ x y z, U x y z ↔ C x y i z) ∧ (∀ x y z, V x y z ↔ B x y i z)) ∧
      ∃ o b c, Origin Q o ∧ IntrinsicSum Q i i b ∧ IntrinsicSum Q b i c ∧
        ∀ a d, Concise.ContactInput.observe Q i (rgc_eval Q i o a) (rgc_partner Q i o d) ↔
          SameRow Q a c ∧ SameRow Q d c) ∧
    (DistinctAxis Q e → Concise.ContactInput.datum Q) := by
  intro step C B
  obtain ⟨loop,K,L,s⟩ := recovery_tests.mpr h
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨units,tables⟩ := shear_tables (shear_supply w loop) (.inl (cancel_point s))
  refine ⟨loop,?_,fun pin => hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩⟩
  intro i ii
  obtain ⟨U,V,r⟩ := (units i).mpr ii
  obtain ⟨o,b,c,blank,dbl,triple,_,eq,powers,_⟩ := hs_exact_equations r
  obtain ⟨_,first,second⟩ := (tables i U V).mp r
  refine ⟨?_,o,b,c,blank,dbl,triple,powers⟩
  intro A B
  apply (eq A B).trans
  exact and_congr
    ⟨fun a x y z => (a x y z).trans (first x y z),
      fun a x y z => (a x y z).trans (first x y z).symm⟩
    ⟨fun a x y z => (a x y z).trans (second x y z),
      fun a x y z => (a x y z).trans (second x y z).symm⟩

#print axioms recovery_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
