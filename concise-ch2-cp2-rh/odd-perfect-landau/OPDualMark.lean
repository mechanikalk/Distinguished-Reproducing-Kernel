import OPDualCube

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

variable {K L : X → X → X → Prop} {A B : X → X → Prop}

/-- Starting from the mark of the unit, apply the same motion twice.
    Compare the resulting row with the compact diagonal. -/
def OPCompactMark (Q : X → X → Prop) (K : X → X → X → Prop)
    (x p : X) (A : X → X → Prop) : Prop :=
  ∃ b c v, A p b ∧ A b c ∧ K x x v ∧ SameRow Q c v

/-- Read the reflected cell on the partner. Three applications
    of the same motion must take its output back to the unit. -/
def OPPartnerMark (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (x : X) (A : X → X → Prop) : Prop :=
  ∃ y r a b c, IntrinsicSum Q x y o ∧ L y x r ∧ A r a ∧ A a b ∧ A b c ∧ SameRow Q c e

theorem op_compact_mark (w : rw_marked Q e o f M D P)
    (read : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (pair : pmv_pair Q A B) (ep : A e p) (hp : rc_count Q e o p)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n a) (na : am_mul Q e o n a u)
    (hit : ac_compact Q e o x x u) :
    OPCompactMark Q K x p A ↔ SameRow Q p n := by
  constructor
  · rintro ⟨b,c,v,pb,bc,kv,cv⟩
    have pp : am_mul Q e o p p b := am_of (am_exact w pair) ep pb
    have pc : am_mul Q e o p b c := am_of (am_exact w pair) ep bc
    exact op_dual_cube w hp hn pp pc nn na
      (am_trans cv (ac_compact_unique w ((read x x v).mp kv) hit))
  intro pn
  obtain ⟨b,pb⟩ := pair.1.1 p
  obtain ⟨c,bc⟩ := pair.1.1 b
  have ba := am_congr w (am_of (am_exact w pair) ep pb) nn pn pn
  exact ⟨b,c,u,pb,bc,(read x x u).mpr hit,am_congr w (am_of (am_exact w pair) ep bc) na pn ba⟩

#print axioms OPCompactMark
#print axioms OPPartnerMark
#print axioms op_compact_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
