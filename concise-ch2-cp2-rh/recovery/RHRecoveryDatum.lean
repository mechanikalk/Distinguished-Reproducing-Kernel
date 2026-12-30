import RHRecoveryTests
import RHShearDatum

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

/-- For the original two presentations retain the side and the literal
    naming condition. The local comparisons supply the frame, all the
    required motions and the exact return test in the archived input. -/
theorem recovery_datum :
    let T := ContactLevel Q
    let S (x y : X) := ∃ b n, Origin T b ∧ IntrinsicSum T y n b ∧ T x n
    Concise.ContactInput.datum Q ↔
    (Equivalent Q T ∨ Equivalent Q S) ∧ ∃ e, DistinctAxis T e ∧
    (∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    ∃ f, T f f ∧
    (∀ k x y, Contact.Agree T k x y ↔
      ∃ u, LocalStep T e f x u ∧ ∀ v, LocalStep T e f y v → Contact.Agree T k u v) ∧
    (∀ k x, (Contact.A T k x ∧ Contact.Agree T k x k) ↔
      ∃ u, TestAt T f e x u ∧ TestAt T f e k u) := by
  intro T S
  constructor
  · intro h
    obtain ⟨either,off,e,pin,joint⟩ := shear_input h
    have test := shear_direction joint (.inr (fun b n u z nu edge => off ⟨n,b,u,z,nu,edge⟩))
    exact ⟨either,e,pin,recovery_tests.mp (contact_direction_iff.mp test)⟩
  rintro ⟨either,e,pin,cells,f,ff,step,point⟩
  have test := (recovery_motion cells ff step point).2.2.2.2
  obtain ⟨o,g,M,D,P,w⟩ := contact_chart test
  have side : Equivalent T Q ∨ Equivalent (po_flip T o) Q :=
    either.imp (fun d => d.reverse)
      (fun d x y => (bare_opposite w (fun _ _ => Iff.rfl) x y).trans (d x y).symm)
  obtain ⟨_,v⟩ := shear_transfer w side
  exact op_prior.mp (rw_comparison.mpr ⟨e,⟨o,g,_,D,P,v⟩,
    fun {_ _} a b => bare_change w pin side a b⟩)

#print axioms recovery_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
