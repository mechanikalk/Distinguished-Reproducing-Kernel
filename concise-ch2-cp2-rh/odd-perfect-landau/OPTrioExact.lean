import OPTrioShared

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


/-- All common divisors of a cofactor and three auxiliary norms
    are exactly the divisors of the least prime of the cofactor. -/
def OPTrioExact (Q : X → X → Prop) (e o q a j k r : X) : Prop :=
  CountPrime Q e o r ∧ CountDvd Q e o r q ∧
    (∀ i, CountPrime Q e o i → CountDvd Q e o i q → Within Q e o r i) ∧
    ∀ u, rc_count Q e o u →
      ((CountDvd Q e o u q ∧ CountDvd Q e o u a ∧ CountDvd Q e o u j ∧ CountDvd Q e o u k) ↔
        CountDvd Q e o u r)

/-- The same triple recovers the least prime one copy at a time
    for every marked cofactor. The choice of triple precedes p. -/
theorem op_trio_exact {S B : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o B h m)
    (all : ∀ a, B a → OPContactFactor Q e o d b S a)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i)
    (low : ∀ a, B a → Within Q e o c a) (hit : OPDivisorContact Q e o d b S m)
    (om : ¬ CountDvd Q e o d m) (hx : rc_count Q e o x) (hz : rc_count Q e o z)
    (zx : IntrinsicSum Q z x m) (xx : am_mul Q e o x x i) (ie : IntrinsicSum Q i e a)
    (zz : am_mul Q e o z z l) (le : IntrinsicSum Q l e k)
    (ma : CountDvd Q e o m a) (mj : CountDvd Q e o m j) (mk : CountDvd Q e o m k)
    (small : ∀ i, CountPrime Q e o i → (¬ CountDvd Q e o i m) → CountDvd Q e o i a →
      CountDvd Q e o i j → CountDvd Q e o i k → Smaller Q e o i c)
    (sp : S p) (pq : OPNestRead Q e o d b p q) :
    ∃ r, CountDvd Q e o r m ∧ OPTrioExact Q e o q a j k r := by
  obtain ⟨r,hr,rq,rm⟩ := hit p q sp pq
  have least := (op_trio_shared w two prod all apart low sp pq hr rq rm).2
  have only := fun i => op_trio_select (i := i) w two prod all apart low sp pq hr rq rm small
  have sq := (op_trio_simple w prod (fun i bi => (all i bi).1) hr rm).2
  have nq : ¬ SameRow Q q o := by
    intro qo
    obtain ⟨y,g,n,hy,_,_,_,yy,ge,py⟩ := pq.2.2
    exact roc_live w (count_mul w hy hy yy) ge ((am_zero w py).mpr (.inr qo))
  refine ⟨r,rm,hr,rq,least,fun _ hu => op_trio_divisor w hr nq rq (cd_trans w rm ma)
    (cd_trans w rm mj) (cd_trans w rm mk) only ?_ hu⟩
  intro v rr
  exact op_trio_power w two hr rr om rm (sq v rr) hx hz (an_swap w zx) xx ie zz le

#print axioms OPTrioExact
#print axioms op_trio_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
