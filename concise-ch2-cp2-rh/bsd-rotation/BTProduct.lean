import BTDecide
import BTShare
import BTFull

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
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- A product passes precisely when both coefficients give the
    same answer. If both answers are negative use both halves
    of the full scan, with no assumption about missed residues. -/
theorem bt_product (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (pq : ¬ SameRow Q p q)
    (spin : BTSpin Q e o p h)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x)
    (hy : rc_count Q e o y) (py : ¬ CountDvd Q e o p y)
    (xy : am_mul Q e o x y z) :
    BTMark Q e o q p z ↔ (BTMark Q e o q p x ↔ BTMark Q e o q p y) := by
  have share := bt_share w hi prime two en nn hp pn pq spin hx px hy py xy
  refine ⟨share.2,?_⟩
  intro same
  rcases bt_alternative w hi prime two en nn hp pn pq spin hx px with mx|miss
  · exact (share.1 mx).mp (same.mp mx)
  have pz := fun div => (count_euclid w hp hx hy xy div).elim px py
  have hz := count_mul w hx hy xy
  rcases bt_alternative w hi prime two en nn hp pn pq spin hz pz with yes|no
  · exact yes
  exact (bt_full w two hp hx px hy xy
    (fun rx => miss ((bt_mark w hi prime two en nn hp pn pq spin hx px).mpr rx))
    (fun ry => miss (same.mpr ((bt_mark w hi prime two en nn hp pn pq spin hy py).mpr ry)))
    (fun rz => no ((bt_mark w hi prime two en nn hp pn pq spin hz pz).mpr rz))).elim

#print axioms bt_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
