import ParticleExchangeReturn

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

/-- All four normalized exchange modes coexist at the same unit.
    Their second readings already distinguish them pairwise. -/
theorem particle_exchange_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k U V A B C i₀ j₀ n₀ w₀ i₁ j₁ n₁ w₁ i₂ j₂ n₂ w₂ i₃ j₃ n₃ w₃ : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      TransferTest Q e o K r t t r e ∧ ReportRates Q e o K r t U t U k k t ∧
      ReportEdge Q e o e r U t U ∧ ReportEdge Q e o r t U k V ∧ ReportEdge Q e o t k k t V ∧
      ro_less Q e o o A ∧ ro_less Q e o A B ∧ ro_less Q e o B C ∧
      SameRow Q i₀ e ∧ ExchangeMode Q e o K U t U k k t o i₀ j₀ n₀ w₀ ∧
      SameRow Q i₁ e ∧ ExchangeMode Q e o K U t U k k t A i₁ j₁ n₁ w₁ ∧
      SameRow Q i₂ e ∧ ExchangeMode Q e o K U t U k k t B i₂ j₂ n₂ w₂ ∧
      SameRow Q i₃ e ∧ ExchangeMode Q e o K U t U k k t C i₃ j₃ n₃ w₃ ∧
      (¬ SameRow Q j₀ j₁) ∧ (¬ SameRow Q j₀ j₂) ∧ (¬ SameRow Q j₀ j₃) ∧
      (¬ SameRow Q j₁ j₂) ∧ (¬ SameRow Q j₁ j₃) ∧ (¬ SameRow Q j₂ j₃) ∧
      ∀ l, (∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W) ↔
        SameRow Q l o ∨ SameRow Q l A ∨ SameRow Q l B ∨ SameRow Q l C := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_exchange_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,U,V,_,_,_,A,B,C,two,three,four,_,_,_,_,_,_,_,_,_,_,test,_,rates,_,
    first,second,last,_,_,_,_,_,_,_,_,oa,ab,bc,na,nb,nc,nab,nac,nbc,all,sep⟩ := result
  obtain ⟨i₀,j₀,n₀,w₀,u₀,m₀⟩ := (all o).2.mpr (.inl am_refl)
  obtain ⟨i₁,j₁,n₁,w₁,u₁,m₁⟩ := (all A).2.mpr (.inr (.inl am_refl))
  obtain ⟨i₂,j₂,n₂,w₂,u₂,m₂⟩ := (all B).2.mpr (.inr (.inr (.inl am_refl)))
  obtain ⟨i₃,j₃,n₃,w₃,u₃,m₃⟩ := (all C).2.mpr (.inr (.inr (.inr am_refl)))
  exact ⟨X,Q,e,o,K,L,r,t,k,U,V,A,B,C,i₀,j₀,n₀,w₀,i₁,j₁,n₁,w₁,i₂,j₂,n₂,w₂,i₃,j₃,n₃,w₃,
    ee,origin,solution,two,three,four,test,rates,first,second,last,oa,ab,bc,u₀,m₀,u₁,m₁,u₂,m₂,u₃,m₃,
    fun eq => na ((sep _ _ _ _ _ _ _ _ _ _ u₀ u₁ m₀ m₁).1.mpr eq),
    fun eq => nb ((sep _ _ _ _ _ _ _ _ _ _ u₀ u₂ m₀ m₂).1.mpr eq),
    fun eq => nc ((sep _ _ _ _ _ _ _ _ _ _ u₀ u₃ m₀ m₃).1.mpr eq),
    fun eq => nab ((sep _ _ _ _ _ _ _ _ _ _ u₁ u₂ m₁ m₂).1.mpr eq),
    fun eq => nac ((sep _ _ _ _ _ _ _ _ _ _ u₁ u₃ m₁ m₃).1.mpr eq),
    fun eq => nbc ((sep _ _ _ _ _ _ _ _ _ _ u₂ u₃ m₂ m₃).1.mpr eq),
    fun l => (all l).2⟩

#print axioms particle_exchange_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
