import ThermalTallyReturn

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

/-- The two actual counts admit a common calibration on the closed
    model. Leaving either disparity at zero fails, while comparing
    the two endpoint readings gives a positive interval. -/
theorem thermal_tally_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s x p d c j T U V W A F a b Y B g G N I R : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e s c ∧
      ShellRow Q e o K L x r p d c j ∧
      PartitionTally Q e o e T U ∧ PartitionTally Q e o s V W ∧
      ScaleAnchor Q e o s d c j T U V W A F a b ∧
      am_mul Q e o r a e ∧ am_mul Q e o s b a ∧
      (∀ f n i, ¬ ScaleAnchor Q e o s d c j T U V W f n o i) ∧
      (∀ f n i, ¬ ScaleAnchor Q e o s d c j T U V W f n i o) ∧
      ro_positive Q e o g ∧ ShellWeight Q e o K L Y B e e o r g ∧
      TallyReading Q e o s d c j T U V W e e o G N ∧
      TallyReading Q e o s d c j T U V W d c j I R ∧ IntrinsicSum Q G g I := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_tally_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,_,_,Y,B,x,p,d,c,j,T,U,V,W,A,F,a,b,two,three,es,_,_,_,_,row,_,_,
    one,next,ref,ra,sb,pa,pb,er,base,unique,_,_,_,interval⟩ := part
  have only := (unique T U V W one next).2
  obtain ⟨⟨g,pg,weight,_⟩,test⟩ := interval _ _ _ _ _ _ _ _ _ _ _ _ base row er
  obtain ⟨G,N,I,R,left,right,sum⟩ := (test g).mp weight
  exact ⟨X,Q,e,o,K,L,r,s,x,p,d,c,j,T,U,V,W,A,F,a,b,Y,B,g,G,N,I,R,ee,origin,solution,
    two,three,es,row,one,next,ref,ra,sb,
    fun _ _ _ bad => pa.2 (am_rev (only _ _ _ _ bad).2.2.1),
    fun _ _ _ bad => pb.2 (am_rev (only _ _ _ _ bad).2.2.2),pg,weight,left,right,sum⟩

#print axioms thermal_tally_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
