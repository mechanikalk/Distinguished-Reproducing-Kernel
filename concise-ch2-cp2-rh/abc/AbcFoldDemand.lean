import AbcFoldBound
import AbcFoldReturn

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

variable {H N J : X}

/-- Only repetitions above Na/v are tested. The comparison on
    that range uses the old primes and the height of the upper root. -/
def AbcFoldDemand (Q : X → X → Prop) (e o H d l N : X) : Prop :=
  ∀ x y z m t v a U V B L R C, AbcFoldTrial Q e o H d x y z m t →
    AbcFoldRecord Q e o H d x y z m t v a U →
    am_mul Q e o v U V → am_mul Q e o N a B → Smaller Q e o B V →
    rpow_at Q e o V l L → rpow_at Q e o a l R → am_mul Q e o R z C → Within Q e o L C

theorem abc_fold_demand (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hH : rc_count Q e o H)
    (hN : rc_count Q e o N) (jl : IntrinsicSum Q j e l)
    (tail : AbcFoldTail Q e o H d j N) : AbcFoldDemand Q e o H d l N := by
  intro x y z m t v a U V B L R C trial data vU Na large Vl al Rz
  have high := abc_fold_above w hd nd hH data hN vU Na large
  obtain ⟨S,dl,_⟩ := abc_power w hd nd (rpow_count Vl)
  exact (abc_fold_repeats w hd nd hH data vU jl Vl al Rz dl).1
    (tail x y z m t trial high)

/-- The two thresholds are computed before seeing the trial. -/
theorem abc_fold_recover (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dd : am_mul Q e o d d H)
    (hj : rc_count Q e o j) (jj : IntrinsicSum Q j j h) (hJ : IntrinsicSum Q h e J)
    (Jl : IntrinsicSum Q J e l) (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (test : AbcFoldDemand Q e o H d l N) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ AbcFoldTail Q e o H d j T := by
  have hH := count_mul w hd hd dd
  have hl := rc_succ (rc_succ (count_add w hj hj jj) hJ) Jl
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,jk⟩ := plus j e
  obtain ⟨L,hL,Nd⟩ := cd_mul w hN hd
  have nL := aq_live w Nd nN nd
  obtain ⟨I,Lj,_⟩ := abc_power w hL nL hj
  obtain ⟨G,Lk,hG,nG,_⟩ := abc_power w hL nL (rc_succ hj jk)
  obtain ⟨S,dl,hS,_,_⟩ := abc_power w hd nd hl
  obtain ⟨T,GS⟩ := plus G S
  refine ⟨T,count_add w hG hS GS,abc_add_live w hG hS nG GS,?_⟩
  intro x y z m t trial high
  obtain ⟨v,a,U,data⟩ := abc_fold_record w hd nd dd trial
  obtain ⟨hz,nz,ht,_,hv,nv,ha,na,hU,nU⟩ := abc_fold_counts w hH data
  obtain ⟨V,hV,vU⟩ := cd_mul w hv hU
  obtain ⟨B,hB,Na⟩ := cd_mul w hN ha
  rcases abc_order w hV hB with small|large
  · exact abc_fold_bounded_tail w hd nd hH data hN nN vU Na small Nd hj Lj jk Lk
      (abc_smooth_above w hG hz ⟨S,hS,GS⟩ high)
  obtain ⟨A,Vl,_⟩ := abc_power w hV (aq_live w vU nv nU) hl
  obtain ⟨R,al,hR,_⟩ := abc_power w ha na hl
  obtain ⟨C,_,Rz⟩ := cd_mul w hR hz
  have AC := test x y z m t v a U V B A R C trial data vU Na large Vl al Rz
  have bound := (abc_fold_repeats w hd nd hH data vU Jl Vl al Rz dl).2 AC
  exact abc_fold_slack_tail w hz nz ht hS jj hJ
    (abc_smooth_above w hS hz ⟨G,hG,an_swap w GS⟩ high) bound

#print axioms AbcFoldDemand
#print axioms abc_fold_demand
#print axioms abc_fold_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
