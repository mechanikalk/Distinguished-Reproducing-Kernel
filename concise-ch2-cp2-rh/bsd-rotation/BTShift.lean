import BTProduct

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

/-- Compare the answers at one index of the two coefficient sequences
    before and after multiplying the family parameter by g. -/
def BTShift (Q : X → X → Prop) (e o q p d g : X) : Prop :=
  ∃ a, am_mul Q e o g d a ∧ (BTMark Q e o q p d ↔ BTMark Q e o q p a)

theorem bt_shift (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (pq : ¬ SameRow Q p q)
    (spin : BTSpin Q e o p h)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d)
    (hg : rc_count Q e o g) (pg : ¬ CountDvd Q e o p g) :
    BTShift Q e o q p d g ↔ BTMark Q e o q p g := by
  constructor
  · rintro ⟨a,gd,same⟩
    have test := bt_product w hi prime two en nn hp pn pq spin hg pg hd pd gd
    rcases bt_alternative w hi prime two en nn hp pn pq spin hg pg with yes|no
    · exact yes
    have miss := fun hit => no ((test.mp (same.mp hit)).mpr hit)
    exact (miss (same.mpr (test.mpr ⟨fun h => (no h).elim,fun h => (miss h).elim⟩))).elim
  intro yes
  obtain ⟨a,_,gd⟩ := cd_mul w hg hd
  exact ⟨a,gd,(bt_share w hi prime two en nn hp pn pq spin hg pg hd pd gd).1 yes⟩

/-- Compare two changes of the same curve on the same prime.
    Whether they agree depends only on the product of the changes. -/
theorem bt_pair (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (pq : ¬ SameRow Q p q)
    (spin : BTSpin Q e o p h)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x)
    (hy : rc_count Q e o y) (py : ¬ CountDvd Q e o p y)
    (xy : am_mul Q e o x y z) :
    BTShift Q e o q p d z ↔ (BTShift Q e o q p d x ↔ BTShift Q e o q p d y) := by
  have pz := fun div => (count_euclid w hp hx hy xy div).elim px py
  have l := bt_shift w hi prime two en nn hp pn pq spin hd pd hx px
  have r := bt_shift w hi prime two en nn hp pn pq spin hd pd hy py
  have a := bt_shift w hi prime two en nn hp pn pq spin hd pd (count_mul w hx hy xy) pz
  have both := bt_product w hi prime two en nn hp pn pq spin hx px hy py xy
  exact (a.trans both).trans ⟨fun h => l.trans (h.trans r.symm),
    fun h => l.symm.trans (h.trans r)⟩

#print axioms BTShift
#print axioms bt_shift
#print axioms bt_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
