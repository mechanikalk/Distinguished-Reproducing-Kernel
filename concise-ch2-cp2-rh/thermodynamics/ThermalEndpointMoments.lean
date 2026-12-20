import ThermalMomentChange
import ThermalMixedReadings
import ThermalPoolComparison

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Compare the two outer endpoints on their actual measured mass
    fractions. The form and spread moments move in opposite directions.
    Each moment separately determines the fractions at fixed total. -/
def EndpointMoments (Q : X → X → Prop) (e o y z w₁ w₂ m₁ m₂ : X) : Prop :=
  ∃ h k t s T A B i j l n, MixedReadings Q e o y z h k t s ∧
    PoolReports Q e o w₁ w₂ m₁ m₂ A B ∧ IntrinsicSum Q m₁ m₂ T ∧ IntrinsicSum Q A B T ∧
    am_mul Q e o T i m₁ ∧ am_mul Q e o T j m₂ ∧ am_mul Q e o T l A ∧ am_mul Q e o T n B ∧
    ro_positive Q e o i ∧ ro_positive Q e o j ∧ ro_positive Q e o l ∧ ro_positive Q e o n ∧
    IntrinsicSum Q i j e ∧ IntrinsicSum Q l n e ∧
    MomentChange Q e o h k i j l n ∧ MomentChange Q e o s t n l j i ∧
    ∃ x v, am_mul Q e o l x i ∧ am_mul Q e o j v n ∧ PoolGain Q e o i j x v

/-- The moments and the strict entropy comparison use the very same
    two fractions before and after combining the measurements. -/
theorem thermal_endpoint_moments (w : rw_marked Q e o f M D P)
    (yy : ap_value Q e o y y r) (zz : ap_value Q e o z z a) (ra : ro_less Q e o r a)
    (pb : ro_positive Q e o b) (pc : ro_positive Q e o c)
    (cmp : PoolComparison Q e o u v b c) :
    EndpointMoments Q e o y z u v b c := by
  obtain ⟨h,k,t,s,mix⟩ := thermal_mixed_readings w yy zz ra
  have keep := mix
  obtain ⟨hy,kz,_,_,_,ks,hk,st,_⟩ := keep
  obtain ⟨W,T,F,A,B,_,bc,_,_,_,uf,vf,AB,Ab,cB,_,_,_,_,
    i,j,l,n,x,g,pi,pj,pl,pn,ij,ln,ti,tj,tl,tn,lx,jg,_,_,_,_,gain⟩ := cmp
  have pt := ro_rise w pb.1 pc bc
  have li := (ro_dilate w pt tl ti).mpr Ab
  have jn := (ro_dilate w pt tj tn).mpr cB
  have ps := inverse_positive w (compact_positive w kz) ks
  exact ⟨h,k,t,s,T,A,B,i,j,l,n,mix,⟨T,F,bc,AB,uf,vf⟩,bc,AB,ti,tj,tl,tn,pi,pj,pl,pn,ij,ln,
    thermal_moment_change w (compact_positive w hy).1 hk ij ln jn,
    thermal_moment_change w ps.1 st (an_swap w ln) (an_swap w ij) li,x,g,lx,jg,gain⟩

#print axioms EndpointMoments
#print axioms thermal_endpoint_moments
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
