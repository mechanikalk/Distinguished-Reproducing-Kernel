import OPCapTransfer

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


/-- The threshold and the same cap for every offending full
    power can be chosen before the hypothetical endpoint. -/
theorem op_cap_beyond {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K) :
    ∃ H D' U N, IntrinsicSum Q K K H ∧ rc_count Q e o D' ∧
      (∀ v, OPResidueBand Q e o H v → OPCapAt Q e o d v D') ∧
      am_mul Q e o D' D' U ∧ am_mul Q e o H U N ∧ rc_count Q e o N ∧
      ∀ n c s p j a y z, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → Smaller Q e o N n → CountPrime Q e o p →
      rpow_at Q e o p j a → (¬ SameRow Q j o) → CountDvd Q e o a n →
      am_mul Q e o a a y → am_mul Q e o K y z → Smaller Q e o z n := by
  obtain ⟨H,kk⟩ := (an_group w).reversible.toProbeSum.total K K
  have hH := count_add w hK hK kk
  obtain ⟨D',hd,cap⟩ := op_cap_band w two hH
  obtain ⟨U,hu,dd⟩ := cd_mul w hd hd
  obtain ⟨N,hn,hn'⟩ := cd_mul w hH hu
  refine ⟨H,D',U,N,kk,hd,cap,dd,hn',hn,?_⟩
  intro n c s p j a y z read odd perfect high hp pow nj an aa ky
  have ha := op_period_power_count w hp.1 pow
  refine (op_bound w (count_read_counts w read.2).1 (count_mul w hK (count_mul w ha ha aa) ky)).resolve_left ?_
  intro nz
  obtain ⟨k,A,h,b,m,i,u,v,r,Y,x,full,nk,_,am,free,base,hv,nv,_,va,_,_,vh,sq,prod,nx⟩ :=
    op_cap_transfer w two hK kk read odd perfect hp pow nj an aa ky nz
  have ad := cap v ⟨hv,nv,vh⟩ n c s p k A m i u read odd perfect hp full nk am free base va
  exact read_no_back w high (within_trans w nx (op_within_mul w hH (op_mul_limits w hd (op_period_power_count w hp.1 full) ad ad sq dd)
    prod hn'))

#print axioms op_cap_beyond
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
