import AbcFoldLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c p j T : X}

/-- A common divisor of a and b is nonzero because a is nonzero.
    If it were a nonunit, its prime factor would meet both images. -/
theorem abc_direct_coprime (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o)
    (sep : ∀ p, CountPrime Q e o p → CountDvd Q e o p a → ¬ CountDvd Q e o p b) :
    CountCoprime Q e o a b := by
  intro d hd da db
  refine (hs_row_cases w d e).resolve_right ?_
  intro ne
  have nd : ¬ SameRow Q d o := by
    obtain ⟨_,_,dk⟩ := da
    exact fun dz => na ((am_zero w dk).mpr (.inl dz))
  obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
  exact sep p hp (cd_trans w pd da) (cd_trans w pd db)

/-- For coprime positive factors the full prime power must occur on
    one side. At exponent zero either factor supplies the unit. -/
theorem abc_direct_join (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (ab : am_mul Q e o a b c) (cop : CountCoprime Q e o a b)
    (hp : CountPrime Q e o p) (pj : rpow_at Q e o p j T) :
    CountDvd Q e o T c ↔ CountDvd Q e o T a ∨ CountDvd Q e o T b := by
  have ba := aq_comm w ab (cd_axis w hb)
  constructor
  · intro tc
    rcases cd_decide w hp.1 ha with pa|miss
    · have pb : ¬ CountDvd Q e o p b := fun hit => hp.2.2.1 (cop p hp.1 pa hit)
      exact .inl ((abc_fold_witness_strip w hp hb nb pb ha na ba pj).mpr tc)
    exact .inr ((abc_fold_witness_strip w hp ha na miss hb nb ab pj).mpr tc)
  rintro (ta|tb)
  · exact cd_trans w ta ⟨b,hb,ab⟩
  exact cd_trans w tb ⟨a,ha,ba⟩

#print axioms abc_direct_coprime
#print axioms abc_direct_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
