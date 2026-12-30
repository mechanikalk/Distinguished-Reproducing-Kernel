import ThermalOrderReturn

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

/-- Two positive counts measured separately in the closed solution.
    The diagonal label recognizes ties. The contact test, both crossed
    readings and the direct entropy intervals distinguish the stages. -/
theorem thermal_order_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s k : X) (E' H' : X → Prop) (x z m p T S A N U V l h : X)
      (y v n q T' S' A' N' U' V' l' h' : X) (a b g t u B J : X),
      Q e e ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      IntrinsicSum Q r s k ∧ ro_less Q e o e r ∧
      RetainedObservation Q e o K L r s k e E' x z m p T S A N U V l h ∧
      RetainedObservation Q e o K L r s k r H' y v n q T' S' A' N' U' V' l' h' ∧
      L x z o ∧ L y v o ∧ (¬ ∃ d, E' d ∧ Q d v) ∧
      (¬ ∃ d f, E' d ∧ L d v f ∧ L e e f) ∧ (∃ d, H' d ∧ ¬ E' d) ∧
      K x v a ∧ K y z b ∧ L x v g ∧ L y z t ∧ ¬ L e e g ∧
      ro_less Q e o a b ∧ ro_positive Q e o g ∧
      am_mul Q e o x v u ∧ hs_cube Q e o u B ∧ ro_positive Q e o B ∧
      am_mul Q e o B b a ∧ am_mul Q e o B g J ∧ IntrinsicSum Q J t o ∧
      EntropyBand Q e o A N l h ∧ EntropyBand Q e o A' N' l' h' ∧ ro_less Q e o h l' ∧
      ro_less Q e o N N' ∧ ro_less Q e o T T' ∧ ro_less Q e o S' S ∧
      ro_less Q e o U U' ∧ ro_less Q e o V V' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,_,solution,part,_⟩ := (thermal_order_return (polar_recover sol ee)).2 e ee
  obtain ⟨_,r,s,k,two,three,five,ce,ne,cr,nr,er,start,compare⟩ := part
  obtain ⟨E',x,z,m,p,T,S,A,N,U,V,l,h,first⟩ := start e ce ne
  obtain ⟨H',y,v,n,q,T',S',A',N',U',V',l',h',other⟩ := start r cr nr
  have left := compare e E' x z m p T S A N U V l h first
  have right := compare r H' y v n q T' S' A' N' U' V' l' h' other
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tie,_⟩ := left e E' x z m p T S A N U V l h first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tie',_⟩ := right r H' y v n q T' S' A' N' U' V' l' h' other
  obtain ⟨raw,inc,label,band,band',gap,nn,tt,ss,uu,vv,_,⟨a,b,g,t,ka,kb,lg,lt⟩,cells⟩ :=
    left r H' y v n q T' S' A' N' U' V' l' h' other
  obtain ⟨_,ab,pg,u,B,J,xv,cube,pos,scale,prod,opp⟩ := cells a b g t ka kb lg lt
  have miss : ¬ L e e g := by
    intro hit
    exact label.mp er ⟨x,g,first.2.1.1,lg,hit⟩
  exact ⟨X,Q,e,o,K,L,r,s,k,E',H',x,z,m,p,T,S,A,N,U,V,l,h,
    y,v,n,q,T',S',A',N',U',V',l',h',a,b,g,t,u,B,J,ee,solution,two,three,five,er,first,other,
    tie.mp am_refl,tie'.mp am_refl,raw.mp er,label.mp er,(inc.mp er).2,ka,kb,lg,lt,miss,
    ab.mp er,pg.mp er,xv,cube,pos,scale,prod,opp,band,band',gap.mp er,nn.mp er,tt.mp er,
    ss.mp er,uu.mp er,vv.mp er⟩

#print axioms thermal_order_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
