import AbcDirectData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d m n p q r s x y z U V D' X' Y Z M' S Q' : X}

theorem abc_direct_prime_move (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pq : SameRow Q p q) : CountPrime Q e o q :=
  ⟨count_move w hp.1 pq,fun qo => hp.2.1 (am_trans pq qo),
    fun qe => hp.2.2.1 (am_trans pq qe),fun i j hi hj ij =>
      hp.2.2.2 i j hi hj (am_move w ij am_refl am_refl (am_rev pq))⟩

/-- Away from zero and the unit, a prime factor tests primality by
    row agreement. Divisibility tests whether the degree hits b. -/
theorem abc_direct_decide (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hb : rc_count Q e o b) :
    (CountPrime Q e o d ∧ ¬ CountDvd Q e o d b) ∨
      ¬ (CountPrime Q e o d ∧ ¬ CountDvd Q e o d b) := by
  rcases cd_decide w hd hb with db|miss
  · exact .inr (fun hit => hit.2 db)
  rcases hs_row_cases w d o with dz|nd
  · exact .inr (fun hit => hit.1.2.1 dz)
  rcases hs_row_cases w d e with de|ne
  · exact .inr (fun hit => hit.1.2.2.1 de)
  obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
  rcases hs_row_cases w d p with dp|apart
  · exact .inl ⟨abc_direct_prime_move w hp (am_rev dp),miss⟩
  exact .inr (fun hit => apart (abc_prime_equal w hit.1 hp pd))

/-- The same degree row gives the same multiplier, even when the
    powered sums and their factors use different representatives. -/
theorem abc_direct_same (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r)
    (first : AbcDirectData Q e o a b c d x y z m s q U)
    (other : AbcDirectData Q e o a b c D' X' Y Z M' S Q' V)
    (dD : SameRow Q d D') : SameRow Q U V := by
  obtain ⟨aX,cZ,rest⟩ := other.1
  have step : AbcDirectStep Q e o a b c d X' Y Z V :=
    ⟨rpow_move w aX am_refl (am_rev dD) am_refl,
      rpow_move w cZ am_refl (am_rev dD) am_refl,rest⟩
  exact (abc_direct_unique w base.2.2.2.1 first.2.1.2.2.2.1 first.1 step).2.2.2

#print axioms abc_direct_prime_move
#print axioms abc_direct_decide
#print axioms abc_direct_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
