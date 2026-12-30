import ThermalColdLaw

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

/-- In one realization the zero-temperature point, an attained
    positive threshold and a finite contact with entropy below the
    unit are all observed at the same unit. -/
theorem thermal_cold_law_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s c T x W p q A G N l u B n S i F R a b v : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ am_mul Q e o r r c ∧
      ModeGeometry Q e o K L r s o e e o o o o e ∧ EntropyBand Q e o o e o o ∧
      (∀ y, (∀ i j, EntropyBand Q e o o e i j → RadialLe Q e o i y ∧ RadialLe Q e o y j) ↔
        SameRow Q y o) ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ am_mul Q e o c p e ∧
      ro_positive Q e o T ∧ ro_less Q e o T p ∧ EntropyBand Q e o A N l u ∧
      ro_less Q e o p l ∧ RadialLe Q e o l u ∧ ro_less Q e o u e ∧
      am_mul Q e o e c B ∧ IntrinsicSum Q B e n ∧ rc_count Q e o n ∧
      ContactModes Q e o K L r s n S i F R ∧ EntropyBand Q e o F R a b ∧
      ro_positive Q e o S ∧ ro_less Q e o S i ∧ ro_less Q e o i a ∧
      RadialLe Q e o a b ∧ am_mul Q e o e b v ∧ ro_less Q e o v e := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_cold_law (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,c,two,three,_,four,ce,ne,pe,le,zero,point,atZero,_,control,_,tail,_⟩ := part
  obtain ⟨_,_,_,_,_,_,only⟩ := atZero _ _ _ _ _ _ _ _ zero am_refl
  obtain ⟨T,x,W,p,q,A,G,N,pt,_,geo,cp,all⟩ := control e pe
  obtain ⟨l,u,direct,_,tp,pl,lu,ue,_⟩ := all _ _ _ _ _ _ _ _ geo pt (le T)
  obtain ⟨B,n,ec,be,cn,_,after⟩ := tail e ce ne
  obtain ⟨⟨S,i,F,R,obs⟩,test⟩ := after n cn (le n)
  obtain ⟨a,b,v,band,_,ps,si,ia,ab,eb,ve⟩ := test S i F R obs
  exact ⟨X,Q,e,o,K,L,r,s,c,T,x,W,p,q,A,G,N,l,u,B,n,S,i,F,R,a,b,v,ee,origin,solution,
    two,three,four,zero,point,only,geo,cp,pt,tp,direct,pl,lu,ue,ec,be,cn,
    obs,band,ps,si,ia,ab,eb,ve⟩

#print axioms thermal_cold_law_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
