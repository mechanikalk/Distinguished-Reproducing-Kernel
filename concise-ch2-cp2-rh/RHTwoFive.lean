import RHPrimeFive
import RHDefectPair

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

/-- Closure under multiplication by the base, starting at the base. -/
def PositivePower (Q : X → X → Prop) (e o n a : X) : Prop :=
  ∀ F : X → Prop, F n → (∀ x y, F x → am_mul Q e o n x y → F y) → F a

/-- A divisor of 2 coming from the first prime divides every positive
    power of 2 and no positive power of 5. -/
theorem powers_apart (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (four : IntrinsicSum Q n n d) (five : IntrinsicSum Q d e m)
    (hx : PositivePower Q e o n x) (hy : PositivePower Q e o m y) :
    ¬ SameRow Q x y := by
  obtain ⟨u,pu,nu⟩ := pn
  have dn : Divides Q e o i p n := ⟨u,gaussian_star w hi hp.1 pu,nu⟩
  have hn := gaussian_add w (unit_one w hi).1 (unit_one w hi).1 two
  have hd := gaussian_add w hn hn four
  have hm := gaussian_add w hd (unit_one w hi).1 five
  have lin := multiples_linear w hi p
  have md : ¬ Divides Q e o i p m := by
    intro dm
    have dd := lin.1 dn dn four
    exact prime_misses_unit w hi hp (unit_one w hi)
      (linear_remainder w lin dm dd (unit_one w hi).1
        (am_one_right w (gaussian_axis w hd)) five)
  have px := hx (Divides Q e o i p) dn (fun _ _ dx xy => lin.2 hn dx xy)
  have py := hy (fun a => Gaussian Q e o i a ∧ ¬ Divides Q e o i p a) ⟨hm,md⟩
    (fun _ _ h xy => ⟨gaussian_mul w hi hm h.1 xy,
      fun dv => (prime_divides_product w pin hi hp hm h.1 xy dv).elim md h.2⟩)
  obtain ⟨a,ha,pa⟩ := px
  exact fun eq => py.2 ⟨a,ha,am_move w pa am_refl am_refl eq⟩

/-- The two primes and their multiplicative independence hold on the
    same recovered frame in either orientation. -/
theorem two_five (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) :
    ∃ p q n m d, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i q ∧
      IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧
      PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
      NormAt Q e o p n ∧ NormAt Q e o q m ∧
      (∀ x y, PositivePower Q e o n x → PositivePower Q e o m y → ¬ SameRow Q x y) := by
  obtain ⟨p,l,ei,ee,pn,atom⟩ := first_atom w hi
  obtain ⟨q,n,m,d,two,ni,four,five,qm,hq⟩ := prime_five w hi
  have eq : l=n := pin (rw_exact pin (am_star_axis w (rc_self w (rc_succ (count_one w) two))))
    ((an_group w).single ee two)
  subst l
  have hp := (prime_iff_atom w hi).mpr atom
  exact ⟨p,q,n,m,d,ei,two,ni,four,five,hp,hq,pn,qm,
    fun _ _ => powers_apart w pin hi hp pn two four five⟩

#print axioms powers_apart
#print axioms two_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
