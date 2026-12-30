import AbcFoldSource
import AbcFoldTarget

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

variable {H N : X}

/-- Compare the count from the two residue tests with primes of the
    root product. No prime support of the powered sum occurs here. -/
def AbcFoldPrimeTest (Q : X → X → Prop) (e o H d l N : X) : Prop :=
  ∀ u g v n x z a U V B L R C, AbcFoldSource Q e o H d u g v n x z →
    AbcFoldRough Q e o H n a → AbcFoldReading Q e o u v n x z U →
    am_mul Q e o v U V → am_mul Q e o N a B → Smaller Q e o B V →
    rpow_at Q e o V l L → rpow_at Q e o a l R → am_mul Q e o R z C → Within Q e o L C

theorem abc_fold_test_iff (w : rw_marked Q e o f M D P)
    (hd : CountPrime Q e o d) (dd : am_mul Q e o d d H) :
    AbcFoldDemand Q e o H d l N ↔ AbcFoldPrimeTest Q e o H d l N := by
  constructor
  · intro test u g v n x z a U V B L R C src ra reading vU Na large Vl al Rz
    obtain ⟨W,_,uniq,_,X',Y,Z,m,t,trial,zZ,data⟩ := abc_fold_present w hd dd src ra
    have vW := am_move w vU am_refl (am_rev (uniq U reading)) am_refl
    exact test X' Y Z m t v a W V B L R C trial data vW Na large Vl al
      (am_move w Rz am_refl zZ am_refl)
  intro test x y z m t v a U V B L R C _ data vU Na large Vl al Rz
  obtain ⟨u,g,n,r,_,_,_,_,base,out,ux,vz,all,hE,nE,dE,gq,unit,cop,ra,rb,_,hU,bU⟩ := data
  have read := (abc_fold_reading w base out hd dd ux vz all hE nE dE gq unit cop rb hU bU).1
  obtain ⟨hu,hg,nu,ng,disj,ug,prod,_⟩ := base
  have src : AbcFoldSource Q e o H d u g v n x z := by
    refine ⟨hu,hg,nu,ng,disj,ug,prod,ux,vz,?_⟩
    intro i hi ni low
    obtain ⟨ue,ve,_⟩ := all i hi ni low
    exact ⟨ue,ve⟩
  exact test u g v n x z a U V B L R C src ra read vU Na large Vl al Rz

def AbcFoldPrimes (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ d H t j F h J l N, CountPrime Q e o d ∧ Smaller Q e o k d ∧
      am_mul Q e o d d H ∧ rc_count Q e o t ∧ (¬ SameRow Q t o) ∧
      AbcFoldPeriod Q e o H t ∧
      (∀ i, rc_count Q e o i → (AbcFoldPeriod Q e o H i ↔ CountDvd Q e o t i)) ∧
      rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o F ∧ (¬ SameRow Q F o) ∧
      AbcFoldCost Q e o t d d j F ∧ IntrinsicSum Q j j h ∧ IntrinsicSum Q h e J ∧
      IntrinsicSum Q J e l ∧ rc_count Q e o N ∧ (¬ SameRow Q N o) ∧
      AbcFoldPrimeTest Q e o H d l N

theorem abc_fold_primes (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcFoldPrimes Q e o := by
  constructor
  · intro all k hk _
    obtain ⟨d,hd,kd⟩ := count_primes_unbounded w hk
    obtain ⟨H,hH,dd⟩ := cd_mul w hd.1 hd.1
    obtain ⟨B,base,cut,_⟩ := abc_fold_base w hH
    obtain ⟨t,ht,nt,per,first⟩ := abc_fold_minimum w hH
    obtain ⟨j,F,hj,nj,hF,nF,cost⟩ := abc_fold_cost w ht nt hd.1 hd.2.1 hd.1 hd.2.1
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨h,jj⟩ := plus j j
    obtain ⟨J,hJ⟩ := plus h e
    obtain ⟨l,Jl⟩ := plus J e
    obtain ⟨N,hN,nN,tail⟩ := abc_fold_tail w hH base cut all (rc_succ (count_add w hj hj jj) hJ)
    have demand := abc_fold_demand w hd.1 hd.2.1 hH hN Jl (tail d)
    exact ⟨d,H,t,j,F,h,J,l,N,hd,kd,dd,ht,nt,per,first,hj,nj,hF,nF,cost,jj,hJ,Jl,hN,nN,
      (abc_fold_test_iff w hd dd).mp demand⟩
  intro test
  refine (abc_fold_target w).mpr ?_
  intro k hk nk
  obtain ⟨d,H,t,j,F,h,J,l,N,hd,⟨i,hi,_,ki⟩,dd,ht,nt,per,first,hj,nj,hF,nF,cost,jj,hJ,Jl,hN,nN,
    prime⟩ := test k hk nk
  exact ⟨d,H,t,j,F,h,J,l,N,hd.1,hd.2.1,⟨i,hi,ki⟩,dd,ht,nt,per,first,hj,nj,hF,nF,cost,jj,hJ,Jl,hN,nN,
    (abc_fold_test_iff w hd dd).mpr prime⟩

#print axioms AbcFoldPrimeTest
#print axioms abc_fold_test_iff
#print axioms AbcFoldPrimes
#print axioms abc_fold_primes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
