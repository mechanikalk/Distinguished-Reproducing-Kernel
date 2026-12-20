import ThermalPartitionReturn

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

/-- The count pairs (3,1) and (4,1) on the closed solution have
    actual finite totals and a strictly positive joint interval width. -/
theorem thermal_partition_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s c u G₁ G₂ : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q s e c ∧
      IntrinsicSum Q e u o ∧ am_mul Q e o s G₁ u ∧ am_mul Q e o r G₂ u ∧
      ∃ T Z₁ x W p q A G N S Z₂ y z i j B H R,
        am_mul Q e o s T e ∧ ro_positive Q e o T ∧
        ShellTotal Q e o K L s e G₁ G₂ Z₁ ∧ ro_positive Q e o Z₁ ∧
        (∀ l, ShellTotal Q e o K L s e G₁ G₂ l ↔ SameRow Q l Z₁) ∧
        ModeGeometry Q e o K L r s T x W p q A G N ∧
        am_mul Q e o c S e ∧ ro_positive Q e o S ∧
        ShellTotal Q e o K L c e G₁ G₂ Z₂ ∧ ro_positive Q e o Z₂ ∧
        (∀ l, ShellTotal Q e o K L c e G₁ G₂ l ↔ SameRow Q l Z₂) ∧
        ModeGeometry Q e o K L r s S y z i j B H R ∧
        ro_less Q e o S T ∧
        ∃ h d F C Z Y E I U V J l t X₁ X₂ b L₁ L₂ j' u' a' c' v' k',
          IntrinsicSum Q S h T ∧ ro_positive Q e o h ∧ IntrinsicSum Q B d A ∧ ro_positive Q e o d ∧
          am_mul Q e o F R N ∧ am_mul Q e o S C T ∧ am_mul Q e o C C Z ∧ am_mul Q e o Z F Y ∧
          am_mul Q e o Y H G ∧ am_mul Q e o Y Z₂ Z₁ ∧
          IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧
          am_mul Q e o T E U ∧ am_mul Q e o S I V ∧ IntrinsicSum Q V J U ∧ ro_positive Q e o J ∧
          RadialBand Q e o Y l t ∧ IntrinsicSum Q d l X₁ ∧ IntrinsicSum Q d t X₂ ∧
          EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J ∧
          am_mul Q e o T S b ∧ am_mul Q e o b l L₁ ∧ am_mul Q e o b t L₂ ∧
          am_mul Q e o h V L₁ ∧ am_mul Q e o h U L₂ ∧
          ro_positive Q e o j' ∧ IntrinsicSum Q l j' t ∧ IntrinsicSum Q X₁ j' X₂ ∧
          am_mul Q e o b j' u' ∧ am_mul Q e o h J u' ∧
          am_mul Q e o x y a' ∧ am_mul Q e o W z c' ∧ IntrinsicSum Q a' c' v' ∧
          ro_positive Q e o v' ∧ am_mul Q e o h v' J ∧ am_mul Q e o h h k' ∧ am_mul Q e o k' v' u' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_partition_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,_,u,G₁,G₂,c,two,three,_,_,eu,sg,rw,four,ce,ne,cs,cc,rs,rc,lt,sample⟩ := part
  obtain ⟨T,Z₁,x,W,p,q,A,G,N,S,Z₂,y,z,i,j,B,H,R,st,pt,hot,pz,only,first,
    cS,ps,cold,pz',other,second,compare⟩ := sample s e r cs ce ne two rs c e r cc ce ne two rc
  have step := lt T S st cS ps
  exact ⟨X,Q,e,o,K,L,r,s,c,u,G₁,G₂,ee,origin,solution,two,three,four,eu,sg,rw,
    T,Z₁,x,W,p,q,A,G,N,S,Z₂,y,z,i,j,B,H,R,st,pt,hot,pz,only,first,
    cS,ps,cold,pz',other,second,step,compare step⟩

#print axioms thermal_partition_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
