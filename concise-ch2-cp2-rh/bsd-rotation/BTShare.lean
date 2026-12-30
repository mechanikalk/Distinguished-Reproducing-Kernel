import BTMark
import BTMultiply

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

/-- The coefficient test across two parameters sees their product.
    These implications come from changing the rows used as square roots. -/
theorem bt_share (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (pq : ¬ SameRow Q p q)
    (spin : BTSpin Q e o p h)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x)
    (hy : rc_count Q e o y) (py : ¬ CountDvd Q e o p y)
    (xy : am_mul Q e o x y z) :
    (BTMark Q e o q p x → (BTMark Q e o q p y ↔ BTMark Q e o q p z)) ∧
    (BTMark Q e o q p z → (BTMark Q e o q p x ↔ BTMark Q e o q p y)) := by
  have pz := fun div => (count_euclid w hp hx hy xy div).elim px py
  have left := bt_mark w hi prime two en nn hp pn pq spin hx px
  have right := bt_mark w hi prime two en nn hp pn pq spin hy py
  have out := bt_mark w hi prime two en nn hp pn pq spin (count_mul w hx hy xy) pz
  exact ⟨fun mx => right.trans ((bt_multiply w hp hx px hy (left.mp mx) xy).trans out.symm),
    fun mz => left.trans ((bt_same w hp hx px hy py xy (out.mp mz)).trans right.symm)⟩

/-- A rational square which is a count has a count root.
    This single witness answers the coefficient question at every rotation. -/
theorem bt_pass (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (pq : ¬ SameRow Q p q)
    (spin : BTSpin Q e o p h)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x) (sq : BPSquare Q e o x) :
    BTMark Q e o q p x := by
  obtain ⟨r,hr,rr⟩ := bh_root w hx sq
  exact (bt_mark w hi prime two en nn hp pn pq spin hx px).mpr
    ⟨r,x,hr,rr,residue_refl w hx hp.1 hp.2.1⟩

/-- At any retained prime the same test applies to every divisor
    of the product of distances. -/
theorem bt_miss (w : rw_marked Q e o f M D P)
    (three : CountPrime Q e o q) (hp : CountPrime Q e o p) (pq : ¬ SameRow Q p q)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) :
    ¬ CountDvd Q e o p J := by
  intro div
  have pA := (count_euclid w hp (count_mul w three.1 hd qd) hd Ad div).resolve_right pd
  obtain ⟨l,hl,pl⟩ := (count_euclid w hp three.1 hd qd pA).resolve_right pd
  have le := (three.2.2.2 p l hp.1 hl pl).resolve_left hp.2.2.1
  exact pq (am_congr w (am_one_right w (cd_axis w hp.1)) pl am_refl (am_rev le))

#print axioms bt_share
#print axioms bt_pass
#print axioms bt_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
