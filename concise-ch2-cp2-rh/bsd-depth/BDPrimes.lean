import CountInfinitude
import CountRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i b : X}

/-- A prime divisor N of m² + 1 gives a turn root and hence a
    Gaussian prime of norm N. Taking m divisible by all live counts
    through b forces that very norm to exceed b. -/
theorem bd_primes (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hb : rc_count Q e o b) :
    ∃ p N, PrimeEquation Q e o i p ∧ NormAt Q e o p N ∧
      CountPrime Q e o N ∧ Smaller Q e o b N := by
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w hb
  obtain ⟨a,ha,mm⟩ := cd_mul w hm hm
  have grp := an_group w
  obtain ⟨x,ae⟩ := grp.reversible.toProbeSum.total a e
  have zero := (grp.reversible.toProbeSum.zero (ra_origin w) e).1
  have ne : ¬ SameRow Q x e := fun xe => aq_live w mm nm nm (rc_injective w ae zero xe)
  obtain ⟨N,hN,Nx⟩ := count_prime_factor w (rc_succ ha ae) (roc_live w ha ae) ne
  have root : TurnRoot Q e o N := ⟨m,a,x,hm,mm,ae,Nx⟩
  obtain ⟨p,hp,pN⟩ := (gaussian_split_norm w hi hN).mp (root_split w hi hN root)
  refine ⟨p,N,count_prime_norm w hi hN hp pN,pN,hN,?_⟩
  have above : ¬ Within Q e o N b := by
    intro bound
    have Nm := all N hN.1 hN.2.1 bound
    have Na := cd_trans w Nm (show CountDvd Q e o m a from ⟨m,hm,mm⟩)
    obtain ⟨k,hk,Nk⟩ := cd_diff w hN.1 (count_one w) Na Nx ae
    exact hN.2.2.1 (factor_one w hN.1 hk Nk).1
  rcases rc_distance w hb hN.1 with ⟨d,hd,bd|Nd⟩
  · refine ⟨d,hd,?_,bd⟩
    intro do'
    have bN := (rc_add_zero w do').mp bd
    exact above ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev bN)⟩
  exact (above ⟨d,hd,Nd⟩).elim

#print axioms bd_primes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
