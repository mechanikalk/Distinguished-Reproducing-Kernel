import OPContactBound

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


/-- The least prime seen by one marked cofactor. -/
def OPContactFactor (Q : X → X → Prop) (e o d b : X) (S : X → Prop) (c : X) : Prop :=
  CountPrime Q e o c ∧ ∃ p q, S p ∧ OPNestRead Q e o d b p q ∧ CountDvd Q e o c q ∧
    ∀ r, CountPrime Q e o r → CountDvd Q e o r q → Within Q e o c r

/-- The first positive count with a prime in common with every
    cofactor. A zero count is excluded throughout the comparison. -/
def OPContactMinimum (Q : X → X → Prop) (e o d b : X) (S : X → Prop) (y : X) : Prop :=
  rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ OPDivisorContact Q e o d b S y ∧
    ∀ z, rc_count Q e o z → (¬ SameRow Q z o) → OPDivisorContact Q e o d b S z →
      Within Q e o y z

variable {S R : X → Prop}

theorem op_contact_cut (w : rw_marked Q e o f M D P)
    (drop : ∀ a, R a ↔ S a ∧ ¬ SameRow Q a p)
    (apart : ∀ a r, R a → OPNestRead Q e o d b a r → CountCoprime Q e o q r)
    (hit : OPDivisorContact Q e o d b S z) (hc : CountPrime Q e o c)
    (cq : CountDvd Q e o c q) (hy : rc_count Q e o y) (cy : am_mul Q e o c y z) :
    OPDivisorContact Q e o d b R y := by
  intro a r ra ar
  obtain ⟨g,hg,gr,gz⟩ := hit a r ((drop a).mp ra).1 ar
  have miss : ¬ CountDvd Q e o g c := fun gc =>
    hg.2.2.1 (apart a r ra ar g hg.1 (cd_trans w gc cq) gr)
  exact ⟨g,hg,gr,(count_euclid w hg hc.1 hy cy gz).resolve_left miss⟩

#print axioms OPContactFactor
#print axioms OPContactMinimum
#print axioms op_contact_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
