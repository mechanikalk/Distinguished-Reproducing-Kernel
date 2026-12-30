import ParticleModeReturn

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

/-- One closed instance exhibits all four orders, excludes the
    next, realizes the critical reversal, and reaches a terminal
    nonblank coefficient for the highest order. -/
theorem particle_mode_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k m B C D s z h c l i p a q h' : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      ro_less Q e o o e ∧ ro_less Q e o e r ∧ ro_less Q e o r t ∧ ro_less Q e o t k ∧
      SectionOrder Q e o K o ∧ SectionOrder Q e o K e ∧
      SectionOrder Q e o K r ∧ SectionOrder Q e o K t ∧ ¬ SectionOrder Q e o K k ∧
      K e e z ∧ am_mul Q e o z m e ∧ RayValue Q e o e m B C D e ∧
      hs_cube Q e o s m ∧ Critical Q e o s ∧ SameRow Q m D ∧ SameRow Q B C ∧
      hs_read Q e o true e e e o q s ∧ IntrinsicSum Q q h' s ∧
      (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L h' I F R) ∧
      ProjectionCensus Q e o t h c ∧ IntrinsicSum Q l e c ∧
      SameRow Q t i ∧ ShellProjection Q e o t i ∧
      ZCoeff Q e o l i a ∧ ¬ SameRow Q a o ∧ ZFlux Q e o l i p a o := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_mode_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,_,two,three,four,oe,er,rt,tk,_,orders,cut,_,cols,_,unit,each,_,runs⟩ := result
  have top := (orders t).mpr (.inr (.inr (.inr am_refl)))
  obtain ⟨_,h,c,l,_,census,le,_,_,_,_,supp,last⟩ := runs t top
  obtain ⟨i,p,a,ti,path,live,flux⟩ := (last l).mpr am_refl
  obtain ⟨z,hit⟩ := (cols e).2
  obtain ⟨u,_,_,_,_,q,s,m,_,B,C,D,xx,_,_,read,_,_,_,_,_,_,zm,_,_,_,_,_,_,sm,_,_,total,
    reverse,critical,h',qh,joined⟩ := each e z hit
  have line := critical.mpr (unit u xx)
  have both := reverse.mpr line
  exact ⟨X,Q,e,o,K,L,r,t,k,m,B,C,D,s,z,h,c,l,i,p,a,q,h',ee,origin,solution,two,three,four,
    oe,er,rt,tk,(orders o).mpr (.inl am_refl),(orders e).mpr (.inr (.inl am_refl)),
    (orders r).mpr (.inr (.inr (.inl am_refl))),top,cut,hit,zm,total,sm,line,both.1,both.2,
    read,qh,joined.mp line,census,le,ti,(supp i a path).mp live,path,live,flux⟩

#print axioms particle_mode_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
