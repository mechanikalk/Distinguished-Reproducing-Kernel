import ParticleResponseReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The four responses coexist on one measured carrier. Even the
    first coefficients of the normalized profiles distinguish them. -/
theorem particle_response_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k g A B C a b c d i j n p v : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ ContractionLaw Q e o K o o e g ∧
      ZLabel Q e o e A ∧ ZLabel Q e o r B ∧ ZLabel Q e o t C ∧
      ro_less Q e o o A ∧ ro_less Q e o A B ∧ ro_less Q e o B C ∧
      RadialMode Q e o K e g r t k o e o o o ∧
      RadialMode Q e o K e g r t k A e a b c ∧
      RadialMode Q e o K e g r t k B e d i j ∧
      RadialMode Q e o K e g r t k C e n p v ∧
      (¬ SameRow Q o a) ∧ (¬ SameRow Q o d) ∧ (¬ SameRow Q o n) ∧
      (¬ SameRow Q a d) ∧ (¬ SameRow Q a n) ∧ (¬ SameRow Q d n) ∧
      ∀ l, (∃ x y u z, RadialMode Q e o K e g r t k l x y u z) ↔
        SameRow Q l o ∨ SameRow Q l A ∨ SameRow Q l B ∨ SameRow Q l C := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_response_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,_,_,g,A,B,C,two,three,four,_,_,neg,rg,ro,_,_,_,_,_,_,_,
    _,eA,rB,tC,_,oa,ab,bc,range,na,nb,nc,nab,nac,nbc,law,measure⟩ := result
  obtain ⟨_,_,_,_,_,constant,any,normalized,_,unique⟩ := measure o o e g ro ro am_unit rg law
  obtain ⟨a,b,c,first⟩ := (normalized A).mpr ((range A).mpr (.inr (.inl am_refl)))
  obtain ⟨d,i,j,second⟩ := (normalized B).mpr ((range B).mpr (.inr (.inr (.inl am_refl))))
  obtain ⟨n,p,v,last⟩ := (normalized C).mpr ((range C).mpr (.inr (.inr (.inr am_refl))))
  exact ⟨X,Q,e,o,K,L,r,t,k,g,A,B,C,a,b,c,d,i,j,n,p,v,ee,origin,solution,two,three,four,neg,law,
    eA,rB,tC,oa,ab,bc,constant,first,second,last,
    fun eq => na ((unique _ _ _ _ _ _ _ _ constant first).2 eq),
    fun eq => nb ((unique _ _ _ _ _ _ _ _ constant second).2 eq),
    fun eq => nc ((unique _ _ _ _ _ _ _ _ constant last).2 eq),
    fun eq => nab ((unique _ _ _ _ _ _ _ _ first second).2 eq),
    fun eq => nac ((unique _ _ _ _ _ _ _ _ first last).2 eq),
    fun eq => nbc ((unique _ _ _ _ _ _ _ _ second last).2 eq),
    fun l => (any l).trans (range l)⟩

#print axioms particle_response_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
