import AbcOccurrenceData
import AbcOccurrencePower
import AbcOccurrencePrime

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n r u g h : X}

/-- The generator equals the repeated part precisely when no prime
    dividing n divides its own multiplicity and no prime absent from n
    occurs as an exponent of a perfect power representation of n. -/
theorem abc_occurrence_exact (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (data : AbcOccurrenceData Q e o n r u g h) :
    SameRow Q g u ↔ ∀ p, CountPrime Q e o p →
      (CountDvd Q e o p n → ∀ j, CountMultiplicity Q e o p n j → ¬ CountDvd Q e o p j) ∧
      ((¬ CountDvd Q e o p n) → ¬ ∃ x, rc_count Q e o x ∧ rpow_at Q e o x p n) := by
  obtain ⟨rad,hu,nu,_,_,_,_,factor,nh,uh,_⟩ := data
  have unit := am_cancel w nu uh (am_one_right w (cd_axis w hu))
  constructor
  · intro gu p hp
    have miss : ¬ CountDvd Q e o p h := by
      rintro ⟨a,ha,pa⟩
      exact hp.2.2.1 (factor_one w hp.1 ha (am_move w pa am_refl am_refl (unit.mpr gu))).1
    constructor
    · intro pn j tj div
      exact miss (((abc_occurrence_prime w hn nn rad factor hp tj).1 pn).mpr div)
    intro absent power
    obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hn nn
    exact miss (((abc_occurrence_prime w hn nn rad factor hp tj).2 absent).mpr
      ((abc_occurrence_power w hn nn hp.1 hp.2.1).mpr power))
  intro tests
  refine unit.mp ((hs_row_cases w h e).resolve_right ?_)
  intro ne
  obtain ⟨p,hp,ph⟩ := count_prime_factor w factor.1 nh ne
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hn nn
  have prime := abc_occurrence_prime w hn nn rad factor hp tj
  rcases cd_decide w hp.1 hn with pn|absent
  · exact (tests p hp).1 pn j tj ((prime.1 pn).mp ph)
  exact (tests p hp).2 absent ((abc_occurrence_power w hn nn hp.1 hp.2.1).mp
    ((prime.2 absent).mp ph))

#print axioms abc_occurrence_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
