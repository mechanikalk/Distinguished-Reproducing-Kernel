import AbcFoldPeriod
import AbcFoldPower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i m n p r s x y z : X}

/-- Every prime through H meets the new product. If it misses both
    original endpoints, both powers return to the unit modulo that
    prime, placing their difference in its image. -/
theorem abc_fold_hit (w : rw_marked Q e o f M D P) {H : X}
    (point : AbcPoint Q e o a b c n r) (nd : ¬ SameRow Q d o)
    (all : AbcFoldPeriod Q e o H d) (data : AbcFoldPower Q e o a b c n r d x y z m s)
    (hp : CountPrime Q e o p) (small : Within Q e o p H) : CountDvd Q e o p m := by
  obtain ⟨ax,cz,out,_⟩ := data
  have hc := (abc_positive w point).1
  obtain ⟨hx,hy,_,_,_,xy,⟨_,prod,final⟩,_⟩ := out
  refine (abc_support_product w hx hy (count_add w hx hy xy) prod final hp).mpr ?_
  rcases cd_decide w hp.1 point.1 with pa|missA
  · exact .inl (cd_trans w pa (abc_fold_divides w point.1 nd ax))
  rcases cd_decide w hp.1 hc with pc|missC
  · exact .inr (.inr (cd_trans w pc (abc_fold_divides w hc nd cz)))
  have unit {u : X} (miss : ¬ CountDvd Q e o p u) : CountCoprime Q e o p u := by
    rintro g hg ⟨q,hq,gq⟩ gu
    rcases hp.2.2.2 g q hg hq gq with ge|qe
    · exact ge
    have gp := am_congr w (am_one_right w (cd_axis w hg)) gq am_refl (am_rev qe)
    exact (miss (cd_move w gu gp am_refl)).elim
  have xe := all p a x hp.1 hp.2.1 small point.1 (unit missA) ax
  have ze := all p c z hp.1 hp.2.1 small hc (unit missC) cz
  exact .inr (.inl (residue_gap_dvd w hp.1 hy xy (residue_trans w hp.1 xe (residue_symm ze))))

/-- When every prime through H divides a, each positive modulus
    through H is coprime to both remaining rows of the triple. -/
theorem abc_fold_units (w : rw_marked Q e o f M D P) {H : X}
    (point : AbcPoint Q e o a b c n r)
    (all : ∀ p, CountPrime Q e o p → Within Q e o p H → CountDvd Q e o p a)
    (ni : ¬ SameRow Q i o) (small : Within Q e o i H) :
    CountCoprime Q e o i b ∧ CountCoprime Q e o i c := by
  obtain ⟨ha,hb,_,_,ab,sum,_⟩ := point
  have test {u : X} (au : CountCoprime Q e o a u) : CountCoprime Q e o i u := by
    intro g hg gi gu
    refine (hs_row_cases w g e).resolve_right ?_
    intro ne
    have ng : ¬ SameRow Q g o := by
      obtain ⟨_,_,gt⟩ := gi
      exact fun go => ni ((am_zero w gt).mpr (.inl go))
    obtain ⟨q,hq,qg⟩ := count_prime_factor w hg ng ne
    have qi := divisor_within w hq.1 ni (cd_trans w qg gi)
    have qa := all q hq (within_trans w qi small)
    exact hq.2.2.1 (au q hq.1 qa (cd_trans w qg gu))
  exact ⟨test ab,test (abc_support_coprime w ha hb sum ab).1⟩

#print axioms abc_fold_hit
#print axioms abc_fold_units
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
