import OPRootLine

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

/-- Read successive rows a=q^i, v=p^i. On each row take a
    weight whose two readings coincide. Keep both the sum
    of the weights and the sum of the v readings. -/
def OPRootTrace (Q : X → X → Prop) (e o q z p b m x y : X) : Prop :=
  ∀ R : X → X → X → Prop,
    (∀ i t u, SameRow Q i o → SameRow Q t o → SameRow Q u o → R i t u) →
    (∀ i j a v u t x h y, R i t h → IntrinsicSum Q i e j →
      rpow_at Q e o q i a → rpow_at Q e o p i v → OPRootLine Q e o a z b v u →
      IntrinsicSum Q t u x → IntrinsicSum Q h v y → R j x y) →
    R m x y

theorem op_root_push (trace : OPRootTrace Q e o q z p b i t h)
    (ie : IntrinsicSum Q i e j) (qi : rpow_at Q e o q i a) (pi' : rpow_at Q e o p i v)
    (line : OPRootLine Q e o a z b v u)
    (tu : IntrinsicSum Q t u x) (hv : IntrinsicSum Q h v y) :
    OPRootTrace Q e o q z p b j x y :=
  fun R base step => step i j a v u t x h y (trace R base step) ie qi pi' line tu hv

theorem op_root_counts (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (trace : OPRootTrace Q e o q z p b m x y) :
    rc_count Q e o m ∧ rc_count Q e o x ∧ rc_count Q e o y := by
  refine trace (fun i t h => rc_count Q e o i ∧ rc_count Q e o t ∧ rc_count Q e o h) ?_ ?_
  · exact fun _ _ _ io to' ho => ⟨rc_null io,rc_null to',rc_null ho⟩
  exact fun _ _ _ _ _ _ _ _ _ prev ie _ pv line tu hv =>
    ⟨rc_succ prev.1 ie,count_add w prev.2.1 line.1 tu,
      count_add w prev.2.2 (op_period_power_count w hp pv) hv⟩

#print axioms OPRootTrace
#print axioms op_root_push
#print axioms op_root_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
