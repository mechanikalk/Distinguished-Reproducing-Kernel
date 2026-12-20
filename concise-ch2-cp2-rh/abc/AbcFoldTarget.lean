import AbcFoldDemand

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

/-- For unbounded degrees d use the single exponent 2(j+1),
    with j supplied by the transfer from index d. -/
def AbcFoldTarget (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ d H t j F h J l N, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ Within Q e o k d ∧
      am_mul Q e o d d H ∧ rc_count Q e o t ∧ (¬ SameRow Q t o) ∧
      AbcFoldPeriod Q e o H t ∧
      (∀ i, rc_count Q e o i → (AbcFoldPeriod Q e o H i ↔ CountDvd Q e o t i)) ∧
      rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o F ∧ (¬ SameRow Q F o) ∧
      AbcFoldCost Q e o t d d j F ∧ IntrinsicSum Q j j h ∧ IntrinsicSum Q h e J ∧
      IntrinsicSum Q J e l ∧ rc_count Q e o N ∧ (¬ SameRow Q N o) ∧
      AbcFoldDemand Q e o H d l N

theorem abc_fold_target (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcFoldTarget Q e o := by
  constructor
  · intro all k hk nk
    obtain ⟨H,hH,kk⟩ := cd_mul w hk hk
    obtain ⟨B,base,cut,_⟩ := abc_fold_base w hH
    obtain ⟨t,ht,nt,per,first⟩ := abc_fold_minimum w hH
    obtain ⟨j,F,hj,nj,hF,nF,cost⟩ := abc_fold_cost w ht nt hk nk hk nk
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨h,jj⟩ := plus j j
    obtain ⟨J,hJ⟩ := plus h e
    obtain ⟨l,Jl⟩ := plus J e
    obtain ⟨N,hN,nN,tail⟩ := abc_fold_tail w hH base cut all (rc_succ (count_add w hj hj jj) hJ)
    exact ⟨k,H,t,j,F,h,J,l,N,hk,nk,abc_within_self w k,kk,ht,nt,per,first,hj,nj,hF,nF,
      cost,jj,hJ,Jl,hN,nN,abc_fold_demand w hk nk hH hN Jl (tail k)⟩
  intro test
  refine (abc_fold_diagonal w).mpr ?_
  intro k hk nk
  obtain ⟨d,H,t,j,F,h,J,l,N,hd,nd,kd,dd,ht,nt,per,first,hj,nj,hF,nF,cost,jj,hJ,Jl,hN,nN,
    demand⟩ := test k hk nk
  obtain ⟨T,hT,nT,tail⟩ := abc_fold_recover w hd nd dd hj jj hJ Jl hN nN demand
  exact ⟨d,H,t,j,F,T,hd,nd,kd,dd,ht,nt,per,first,hj,nj,hF,nF,cost,hT,nT,tail⟩

#print axioms AbcFoldTarget
#print axioms abc_fold_target
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
