import OPPrimeScale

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

/-- For an odd prime multiplier S, a fourth power of S in the
    complement m puts S³ in the reading of p^k. The return of
    the full power reading at S then places S² in the length. -/
theorem op_prime_scale_order {S L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (_three : IntrinsicSum Q d e t) (_four : IntrinsicSum Q t e l)
    (hS : CountPrime Q e o S) (sd : ¬ CountDvd Q e o S d) (ds : ¬ CountDvd Q e o d S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) (sa : am_mul Q e o S a u)
    (ke : IntrinsicSum Q k e L) (ss : am_mul Q e o S S r)
    (rr : am_mul Q e o r r x) (xm : CountDvd Q e o x m) : CountDvd Q e o r L := by
  obtain ⟨sm,_,_,_,_,h,b,z,first,sb,mm⟩ :=
    op_prime_multiplier w two hS sd ds read odd perfect hp pow base am free sa
  obtain ⟨v,hv,sr⟩ := cd_mul w hS.1 (count_mul w hS.1 hS.1 ss)
  have vb := op_unscale w hS.2.1 hv (op_reassociate w ss sr rr) sb (cd_add w xm xm mm)
  exact op_sept_length_order w two hp pow first ke hS ds sm base sa ss sr vb

#print axioms op_prime_scale_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
