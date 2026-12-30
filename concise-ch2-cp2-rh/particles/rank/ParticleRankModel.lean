import ParticleRankReturn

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

/-- In the closed model, the last cubic coefficient can change
    while the nine other readings all stay equal to the unit. -/
theorem particle_rank_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
      (r t k U : X) (F' G' : X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      TransferTest Q e o K r t t r e ∧ ReportRates Q e o K r t U t U k k t ∧
      SectionOrder Q e o K o ∧ SectionOrder Q e o K e ∧ SectionOrder Q e o K r ∧ SectionOrder Q e o K t ∧
      SectionSpan Q e o (fun _ => True) K F' ∧ SectionSpan Q e o (fun _ => True) K G' ∧
      SectionReadout Q e o f F' e e e e e e e e e e ∧
      SectionReadout Q e o f G' e e e e e e e e e o ∧ (¬ Equivalent F' G') ∧
      ∀ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉, PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ →
        ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionReadout Q e o f H' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_rank_return (polar_recover sol ee)).2 e ee
  obtain ⟨f,r,t,k,U,two,three,four,_,zero,live,_,_,_,orders,test,rates,_,_,_,_,_,_,_,make,read⟩ := result
  obtain ⟨F',sf,xf⟩ := make e e e e e e e e e e
    ⟨am_unit,am_unit,am_unit,am_unit,am_unit,am_unit,am_unit,am_unit,am_unit,am_unit⟩
  obtain ⟨G',sg,xg⟩ := make e e e e e e e e e o
    ⟨am_unit,am_unit,am_unit,am_unit,am_unit,am_unit,am_unit,am_unit,am_unit,zero⟩
  refine ⟨X,Q,e,o,f,K,L,r,t,k,U,F',G',ee,origin,solution,two,three,four,test,rates,
    (orders o).mpr (.inl am_refl),(orders e).mpr (.inr (.inl am_refl)),
    (orders r).mpr (.inr (.inr (.inl am_refl))),(orders t).mpr (.inr (.inr (.inr am_refl))),
    sf,sg,xf,xg,?_,make⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,compare⟩ := read F' sf
  intro same
  obtain ⟨_,_,_,_,_,_,_,_,_,one⟩ := (compare F' sf _ _ _ _ _ _ _ _ _ _ xf).mp (fun _ _ => Iff.rfl)
  obtain ⟨_,_,_,_,_,_,_,_,_,blank⟩ := (compare G' sg _ _ _ _ _ _ _ _ _ _ xg).mp same
  exact live (am_trans (am_rev one) blank)

#print axioms particle_rank_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
