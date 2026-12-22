import OPForkTail

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- For h=j+1 marks, either a unit occurs or the minimum has
    2^h roots and 2^j even roots. Delete just the least even row
    and every remaining input meets all marks without a new one. -/
theorem op_fork_contact {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i)
    (je : IntrinsicSum Q j e h)
    (pow : rpow_at Q e o d h k) (prev : rpow_at Q e o d j i) (le : IntrinsicSum Q l e i) :
    (∃ p, S p ∧ OPNestRead Q e o d b p e) ∨
      ∃ m B u z, OPContactMinimum Q e o d b S m ∧
        OPRowProduct Q e o B h m ∧ (∀ c, B c → OPContactFactor Q e o d b S c) ∧
        OPRowProduct Q e o (OPForkRoot Q e o m) k u ∧
        OPRowProduct Q e o (fun x => OPForkRoot Q e o m x ∧ CountDvd Q e o d x) i z ∧
        ∃ x R v, OPForkRoot Q e o m x ∧ CountDvd Q e o d x ∧
          OPRowProduct Q e o R l v ∧
          (∀ y, R y ↔ (OPForkRoot Q e o m y ∧ CountDvd Q e o d y) ∧ ¬ SameRow Q y x) ∧
          ∀ y, R y → Smaller Q e o x y ∧
            ∃ a n, am_mul Q e o y y a ∧ IntrinsicSum Q a e n ∧ CountDvd Q e o m n ∧
              OPDivisorContact Q e o d b S n ∧ OPForkHistory Q e o d y n := by
  rcases op_contact_minimum w two prod pick apart with unit|⟨m,B,first,rows,all⟩
  · exact .inl unit
  obtain ⟨ne,_,u,z,roots,evens⟩ := op_fork_factors w two rows all je (rpow_count prev) pow prev
  have ni := op_pow_live w (roc_live w (count_one w) two) prev
  exact .inr ⟨m,B,u,z,first,rows,all,roots,evens,
    op_fork_tail w two first.1 ne first.2.2.1 evens ni le⟩

#print axioms op_fork_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
