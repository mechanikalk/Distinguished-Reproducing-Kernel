import BTMark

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

theorem bt_alternative (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (pq : ¬ SameRow Q p q)
    (spin : BTSpin Q e o p h)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d) :
    BTMark Q e o q p d ∨ ¬ BTMark Q e o q p d := by
  obtain ⟨l,hl,dd⟩ := cd_mul w hd hd
  obtain ⟨c,_,dl⟩ := cd_mul w hd hl
  have cube : hs_cube Q e o d c := ⟨l,dd,dl⟩
  have counts := by_counts w hi prime two en nn hd cube
  obtain ⟨_,_,_,N,_,_,_,_,total,hN,_⟩ := (counts.2.2 p hp).2.1
  have test := (bt_mark w hi prime two en nn hp pn pq spin hd pd).trans
    (bt_decide w two en hp pn spin hd pd cube total).symm
  rcases cd_decide w (count_prime_three w two (an_swap w en)).1 hN with yes|no
  · exact .inl (test.mpr yes)
  exact .inr (fun pass => no (test.mp pass))

#print axioms bt_alternative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
