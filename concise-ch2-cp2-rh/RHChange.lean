import RHSplit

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

/-- Changing the turn preserves both the scalar and its lattice inverse. -/
theorem unit_change (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hj : Turn Q e o j)
    (hx : LatticeUnit Q e o i x) : LatticeUnit Q e o j x := by
  obtain ⟨gx,y,gy,xy⟩ := hx
  exact ⟨gaussian_change w hi hj gx,y,gaussian_change w hi hj gy,xy⟩

/-- The same quotient witnesses divisibility in either orientation. -/
theorem divides_change (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hj : Turn Q e o j)
    (ab : Divides Q e o i a b) : Divides Q e o j a b := by
  obtain ⟨u,hu,au⟩ := ab
  exact ⟨u,gaussian_change w hi hj hu,au⟩

/-- Transport a proposed factorization back to the first orientation
    and return its unit factor in the second. -/
theorem prime_change (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hj : Turn Q e o j)
    (prime : PrimeEquation Q e o i q) : PrimeEquation Q e o j q := by
  obtain ⟨hq,nq,nu,split⟩ := (prime_iff_atom w hi).mp prime
  apply (prime_iff_atom w hj).mpr
  refine ⟨gaussian_change w hi hj hq,nq,fun u => nu (unit_change w hj hi u),?_⟩
  intro x y hx hy xy
  rcases split x y (gaussian_change w hj hi hx) (gaussian_change w hj hi hy) xy with ux|uy
  · exact .inl (unit_change w hi hj ux)
  exact .inr (unit_change w hi hj uy)

#print axioms unit_change
#print axioms divides_change
#print axioms prime_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
