import RHPrimeCells

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f i : X}

/-- The first prime has norm two. A prime factor of three cannot
    have that norm, since subtracting its product with its adjoint
    from three would make the unit a multiple of that prime. -/
theorem distinct_primes (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) :
    ∃ p q n m, PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
      NormAt Q e o p n ∧ NormAt Q e o q m ∧ ¬ SameRow Q n m := by
  obtain ⟨p,n,_,two,pn,atom⟩ := first_atom w hi
  obtain ⟨a,three⟩ := (an_group w).reversible.toProbeSum.total n e
  have hn := rc_succ (count_one w) two
  have ha := rc_succ hn three
  have nonunit : ¬ LatticeUnit Q e o i a := by
    intro unit
    obtain ⟨b,ab,prod⟩ := unit_norm w hi unit
    have sq := am_move w prod am_refl (am_star_congr w ab (rc_self w ha) am_refl) am_refl
    have one := (factor_one w ha ha sq).1
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact roc_live w (count_one w) two (rc_injective w three zero one)
  obtain ⟨q,hq,qa⟩ := prime_factor w pin hi (gaussian_real w hi (.inl ha))
    (roc_live w hn three) nonunit
  obtain ⟨m,qm,_⟩ := gaussian_norm w hi hq.1
  refine ⟨p,q,n,m,(prime_iff_atom w hi).mpr atom,hq,pn,qm,?_⟩
  intro same
  obtain ⟨t,qt,prod⟩ := qm
  have qn := am_move w prod am_refl am_refl (am_rev same)
  exact prime_misses_unit w hi hq (unit_one w hi)
    (linear_remainder w (multiples_linear w hi q) qa (divides_self w hi hq.1)
      (gaussian_star w hi hq.1 qt) qn three)

#print axioms distinct_primes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
