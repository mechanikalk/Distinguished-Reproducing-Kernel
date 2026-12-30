import ThermalFeedbackReturn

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

/-- Concrete simultaneous witnesses. The two cell reports coincide,
    the crossed tests differ from them, the fitted contact ratio falls
    and the entropy intervals separate, all on the same tables. -/
theorem thermal_feedback_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (d u t s x z y v m p n q S S' A N a b A' N' a' b' : X),
      Q e e ∧ rax_solution Q e K L ∧ CommonLabelReturn Q o ∧ DirectionalEntryReturn Q ∧
      IntrinsicSum Q e e t ∧ IntrinsicSum Q t e s ∧ hs_cube Q e o t d ∧
      am_mul Q e o d u e ∧ Q d u ∧ ¬ Q o u ∧ ¬ (∀ i, Contact.A Q i u) ∧
      K e e d ∧ L e e o ∧ K d o e ∧ L d o e ∧ ¬ SameRow Q e o ∧
      K x z d ∧ L x z o ∧ K y v d ∧ L y v o ∧ ¬ L x v o ∧ ¬ L y z o ∧
      ap_value Q e o x x m ∧ ap_value Q e o z z p ∧
      ap_value Q e o y y n ∧ ap_value Q e o v v q ∧
      PeakRatio Q e o K L t s p S ∧ PeakRatio Q e o K L t s q S' ∧ ro_less Q e o S' S ∧
      EntropyBand Q e o A N a b ∧ EntropyBand Q e o A' N' a' b' ∧ ro_less Q e o b a' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,_,solution,part,_⟩ := (thermal_feedback_return (polar_recover sol ee)).2 e ee
  obtain ⟨_,ret,dirs,_,_,_,ce,d,u,_,_,t,two,cube,_,_,du,_,kd,lo,back,again,ne,
    hit,miss,proper,_,_,s,three,start⟩ := part
  obtain ⟨_,x,m,z,p,_,S,_,_,_,_,A,N,_,_,b,a,_,top,near,kx,lx,_,_,low,_,band,step⟩ :=
    start e ce ne
  obtain ⟨_,_,y,n,v,q,_,S',_,_,_,_,A',N',_,_,b',a',_,_,_,high,least,ky,ly,cross,other,
    _,_,low',_,band',gap,_,fall,_⟩ := step e ce ne
  exact ⟨X,Q,e,o,K,L,d,u,t,s,x,z,y,v,m,p,n,q,S,S',A,N,a,b,A',N',a',b',ee,solution,ret,dirs,
    two,three,cube,du,hit,miss,proper,kd,lo,back,again,ne,kx,lx,ky,ly,cross,other,
    top.2.1,near.2.1,high.2.1,least.2.1,low,low',fall,band,band',gap⟩

#print axioms thermal_feedback_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
