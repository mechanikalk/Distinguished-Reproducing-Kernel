import AbcLiftResidue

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

/-- Missing a prime gives a zero tally, also when other primes
    have unrestricted multiplicity. -/
theorem abc_lift_miss (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (miss : ¬ CountDvd Q e o p q) : CountMultiplicity Q e o p q o := by
  obtain ⟨i,ti⟩ := tally_exists w (hit_weight w p) hq nq
  exact tally_move w ti am_refl ((hs_row_cases w i o).resolve_right
    (fun ni => miss ((multiplicity_support w hp ti).mpr ni)))

theorem abc_lift_once (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (nq : ¬ SameRow Q q o)
    (pq : CountDvd Q e o p q)
    (single : ∀ u, am_mul Q e o p p u → ¬ CountDvd Q e o u q) :
    CountMultiplicity Q e o p q e := by
  obtain ⟨x,hx,px⟩ := pq
  have nx := fun xo => nq ((am_zero w px).mpr (.inr xo))
  obtain ⟨u,_,pp⟩ := cd_mul w hp.1 hp.1
  have miss := abc_lift_miss w hp hx nx (fun p' =>
    single u pp (abc_dvd_product w (cd_self w hp.1) p' pp px))
  have hit : PrimeHit Q e o p p e := .inl ⟨am_refl,am_refl⟩
  exact tally_push w hp hit miss px ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1

/-- One prime step adds exactly the contribution of its degree at
    every prime of the original sum. -/
theorem abc_lift_addend (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e l)
    (pd : CountPrime Q e o d) (odd : ¬ CountDvd Q e o l d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y) (xy : IntrinsicSum Q x y z)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (cq : am_mul Q e o c q z)
    (hp : CountPrime Q e o p) (pc : CountDvd Q e o p c) :
    ∃ j, CountMultiplicity Q e o p d j ∧ CountMultiplicity Q e o p q j := by
  obtain ⟨seen,single⟩ := abc_lift_prime w point two pd odd ad bd xy hq cq hp pc
  have degree := multiplicity_power w pd (rpow_one w (cd_axis w pd.1)) p
  rcases hs_row_cases w d p with dp|ne
  · exact ⟨e,degree.1 dp,abc_lift_once w hp nq (seen.mpr (am_rev dp)) single⟩
  exact ⟨o,degree.2 ne,abc_lift_miss w hp hq nq (fun pq => ne (am_rev (seen.mp pq)))⟩

#print axioms abc_lift_miss
#print axioms abc_lift_once
#print axioms abc_lift_addend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
