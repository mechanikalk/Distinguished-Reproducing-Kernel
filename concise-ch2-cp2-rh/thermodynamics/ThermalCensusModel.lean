import ThermalCensusReturn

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

/-- In one closed solution the unit shell has two single readings
    and four ordered pairs. A positive retained stage simultaneously
    witnesses cooling and cubic growth of the peak. -/
theorem thermal_census_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s c : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ am_mul Q e o r r c ∧
    ProjectionCensus Q e o e r c ∧
    (∀ i, (∃ a b, ShellReports Q e o e a b ∧ ProjectionIndex Q e o r a b i) ↔
      rc_count Q e o i ∧ ro_less Q e o i c) ∧
    ∃ U' x m y p d n h C S t l, RetentionAfter Q e o K L (SameRow Q o) e U' ∧
      RadiusPeak Q e o U' x m ∧ NearestContact Q e o U' y p ∧
      ProjectionCensus Q e o m h C ∧ PeakRatio Q e o K L r s p S ∧
      ro_positive Q e o S ∧ IntrinsicSum Q S S t ∧ am_mul Q e o t t l ∧
      am_mul Q e o C l e ∧ hs_cube Q e o C n ∧ ro_less Q e o m n ∧
      RadiusPeak Q e o (RetainedRows Q e o K L U') d n := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_census_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,two,three,_,ce,ne,⟨c,rr,census⟩,_,_,supply,evaluate⟩ := part
  obtain ⟨U',run⟩ := supply e ce ne
  obtain ⟨x,m,y,p,peak,near,_,_,_,_,_,d,n,H,C,_,S,_,t,l,_,next,mn,count,_,_,_,cold,ps,
    _,ss,_,_,tl,cl,cube,_⟩ := evaluate e U' ne run
  exact ⟨X,Q,e,o,K,L,r,s,c,ee,origin,solution,two,three,rr,census,census.2.2.2,
    U',x,m,y,p,d,n,H,C,S,t,l,run,peak,near,count,cold,ps,ss,tl,cl,cube,mn,next⟩

#print axioms thermal_census_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
