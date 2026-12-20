import ThermalSuccessorReturn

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

/-- On the closed solution both diagonal readings alone reproduce the
    first change in the singleton shell. Neither report keeps an old
    row. The full observations at one and two also realize the ratio
    equation, separated entropy intervals and both energy increases. -/
theorem thermal_successor_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s k : X),
      Q e e ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      IntrinsicSum Q r s k ∧
      (let E' := RetainedRows Q e o K L (SameRow Q o)
       ∃ a x y d u p c t,
         IntrinsicSum Q a a e ∧ SingleBlank Q e o L E' a ∧
         E' x ∧ MatchedRows Q e o K L E' y ∧ K x x d ∧ L y y d ∧
         hs_cube Q e o a u ∧ am_mul Q e o u u p ∧ RadialCell Q e o c t p ∧
         ro_positive Q e o t ∧ ro_less Q e o t a ∧
         SingleBlank Q e o L (RetainedRows Q e o K L E') t ∧
         SingleBlank Q e o L (K x x) t ∧ SingleBlank Q e o L (L y y) t ∧
         (∀ b, E' b → ¬ K x x b) ∧ (∀ b, E' b → ¬ L y y b)) ∧
      ∃ (E' H' : X → Prop) (x z m p T S A N U V l h : X)
        (y v n q T' S' A' N' U' V' l' h' : X) (a u b : X),
        RetainedObservation Q e o K L r s k e E' x z m p T S A N U V l h ∧
        RetainedObservation Q e o K L r s k r H' y v n q T' S' A' N' U' V' l' h' ∧
        IntrinsicSum Q S S a ∧ hs_cube Q e o a u ∧ am_mul Q e o u u b ∧ am_mul Q e o b T' S' ∧
        EntropyBand Q e o A N l h ∧ EntropyBand Q e o A' N' l' h' ∧ ro_less Q e o h l' ∧
        ro_less Q e o T T' ∧ ro_less Q e o S' S ∧ ro_less Q e o U U' ∧ ro_less Q e o V V' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,_,solution,part,_⟩ := (thermal_successor_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,k,two,three,five,_,_,advance,_,_,_,_,⟨a,_,aa,initial,_⟩,ce,ne,cr,nr,start,compare⟩ := part
  refine ⟨X,Q,e,o,K,L,r,s,k,ee,solution,two,three,five,?_,?_⟩
  · obtain ⟨x,_,d,_,u,p,c,t,y,top,xd,my,ly,_,_,_,_,_,au,uu,_,_,cell,pt,lt,full,left,right,noK,noL,_⟩ :=
      advance _ a initial
    exact ⟨a,x,y,d,u,p,c,t,aa,initial,top.1,my,xd,ly,au,uu,cell,pt,lt,full,left,right,noK,noL⟩
  obtain ⟨E',x,z,m,p,T,S,A,N,U,V,l,h,one⟩ := start e ce ne
  obtain ⟨H',y,v,n,q,T',S',A',N',U',V',l',h',other⟩ := start r cr nr
  obtain ⟨adj,_,grow⟩ := compare e E' x z m p T S A N U V l h one
    r H' y v n q T' S' A' N' U' V' l' h' other
  obtain ⟨g,b,j,ss,cube,sq,eq⟩ := adj.mp two
  exact ⟨E',H',x,z,m,p,T,S,A,N,U,V,l,h,y,v,n,q,T',S',A',N',U',V',l',h',
    g,b,j,one,other,ss,cube,sq,eq,grow two⟩

#print axioms thermal_successor_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
