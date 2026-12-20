import ThermalCensusWeight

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

/-- The closed model has a positive measured interval with a
    nonintegral weight. Both counts and their cumulative curvature
    identity hold in the very same solution. -/
theorem thermal_census_weight_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s a b Y B x h p d c j t v z H W : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ am_mul Q e o r a e ∧ am_mul Q e o s b a ∧
    ap_value Q e o x x e ∧ ShellRow Q e o K L x h p d c j ∧
    IntrinsicSum Q e e h ∧ am_mul Q e o h h c ∧ ProjectionCensus Q e o e h c ∧
    ProjectionTotals Q e o e t v ∧ am_mul Q e o s v z ∧ IntrinsicSum Q t z j ∧
    IntrinsicSum Q h e H ∧ ro_positive Q e o W ∧ ShellWeight Q e o K L Y B h d j H W ∧
    IntrinsicSum Q W b c ∧ (¬ rc_count Q e o W) ∧
    ∃ A N f l j g, EntropyBand Q e o A N l j ∧ IntrinsicSum Q A f l ∧
      IntrinsicSum Q b b g ∧ IntrinsicSum Q g f r := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_census_weight (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,Y,B,a,b,two,three,_,_,_,_,_,_,_,ra,sb,_,_,ce,pe,entropy,all,read⟩ := part
  obtain ⟨x,h,p,d,c,j,A,F,xx,row,first⟩ := all e pe.1
  obtain ⟨eh,hh,totals,_,H,_,_,_,_,_,_,_,_,_,he,_,⟨W,pw,weight,_,wb,never⟩,_⟩ :=
    read e x h p d c j A F xx row first
  obtain ⟨count,t,v,z,total,_,_,sv,tz,_⟩ := totals ce
  obtain ⟨_,_,_,_,_,_,D',N',_,_,f,l,j',g,_,df,_,band,bb,gf,_⟩ :=
    entropy e e ce pe.2 am_one_left
  exact ⟨X,Q,e,o,K,L,r,s,a,b,Y,B,x,h,p,d,c,j,t,v,z,H,W,ee,origin,solution,two,three,ra,sb,
    xx,row,eh,hh,count,total,sv,tz,he,pw,weight,wb,never ce,D',N',f,l,j',g,band,df,bb,gf⟩

#print axioms thermal_census_weight_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
