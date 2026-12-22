import AbcRayAxes
import AbcRayPrime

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

variable {A B C V W : X}

/-- If p divides the squared height, it divides both the height
    root and the sum of the two powers, and misses the even leg.
    This gives the same return modulus at every prime. -/
theorem abc_ray_predecessor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dt : rpow_at Q e o d t q) (dq : am_mul Q e o d q V)
    (axes : AbcRayAxes Q e o q A C) (first : AbcFirstPoint Q e o d j A B C)
    (hp : CountPrime Q e o p) (pc : CountDvd Q e o p C) :
    ∃ m, rc_count Q e o m ∧ IntrinsicSum Q m e p ∧ CountDvd Q e o V m := by
  obtain ⟨u,z,a,b,x,y,hu,hz,uu,zz,ha,hb,ax,by',yu,zu⟩ := axes
  obtain ⟨even,n,r,pt,_⟩ := first
  have cop := (abc_support_coprime w pt.1 pt.2.1 pt.2.2.2.2.2.1 pt.2.2.2.2.1).1
  have miss : ¬ CountDvd Q e o p A := fun pa => hp.2.2.1 (cop p hp.1 pa pc)
  have odd : ¬ CountDvd Q e o p d := fun pd => miss (cd_trans w pd even)
  have pz := (count_euclid w hp hz hz zz pc).elim (fun h => h) (fun h => h)
  have np : ¬ CountDvd Q e o p y :=
    fun py => miss (cd_trans w (cd_diff w hp.1 hu py pz yu) ⟨u,hu,uu⟩)
  obtain ⟨s,z2⟩ := (an_group w).reversible.toProbeSum.total z z
  have xy := az_rotate w yu (an_swap w zu) z2
  exact abc_ray_prime w two dt dq ha hb ax by' (an_swap w xy) hp odd (cd_add w pz pz z2) np

/-- The actual modulus may double several more times. Track a
    fixed divisor of it throughout the entire outer branch. -/
def AbcRayTrack (Q : X → X → Prop) (e o d V A C : X) : Prop :=
  ∃ t q W, rpow_at Q e o d t q ∧ am_mul Q e o d q W ∧
    CountDvd Q e o V W ∧ AbcRayAxes Q e o q A C

/-- Every prime of the large forced divisor is inherited from
    an outer step. All its divisors, with every multiplicity,
    therefore have the unit residue at the original modulus. -/
theorem abc_ray_divisors (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dt : rpow_at Q e o d t q) (dq : am_mul Q e o d q V)
    (axes : AbcRayAxes Q e o q A C) (source : AbcFirstSource Q e o d A C B)
    (nB : ¬ SameRow Q B o) :
    ∀ b, rc_count Q e o b → CountDvd Q e o b B → CongruentCount Q e o V b e := by
  have pd := abc_leg_two_prime w two
  have hV := count_mul w pd.1 (abc_power_count w pd.1 dt) dq
  have nV := aq_live w dq pd.2.1 (abc_power_live w pd.1 pd.2.1 dt)
  have initial : AbcRayTrack Q e o d V A C := ⟨t,q,V,dt,dq,cd_self w hV,axes⟩
  have step : ∀ i h y r s E G, AbcRayTrack Q e o d V i h →
      IntrinsicSum Q i h y → am_mul Q e o y y G → am_mul Q e o i h r →
      am_mul Q e o d r s → am_mul Q e o d s E → AbcRayTrack Q e o d V E G := by
    rintro i h y r s E G ⟨j,u,W,dj,du,VW,old⟩ ih yy prod dr ds
    obtain ⟨l,jl⟩ := (an_group w).reversible.toProbeSum.total j e
    have dl := rpow_succ dj jl du
    have hW := abc_power_count w pd.1 dl
    obtain ⟨L,_,dW⟩ := cd_mul w pd.1 hW
    exact ⟨l,W,L,dl,dW,cd_trans w VW ⟨d,pd.1,aq_comm w dW (cd_axis w hW)⟩,
      abc_ray_double w two du old ih yy prod dr ds⟩
  intro b
  refine abc_fresh_divisors w nB hV nV ?_
  intro p hp pB
  obtain ⟨_,_,_,_,first,⟨_,_,_,power,mul,VW,next⟩,ph⟩ :=
    source (AbcRayTrack Q e o d V) initial step p hp pB
  obtain ⟨m,hm,me,Wm⟩ := abc_ray_predecessor w two power mul next first hp ph
  exact ⟨m,hm,me,cd_trans w VW Wm⟩

#print axioms abc_ray_predecessor
#print axioms AbcRayTrack
#print axioms abc_ray_divisors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
