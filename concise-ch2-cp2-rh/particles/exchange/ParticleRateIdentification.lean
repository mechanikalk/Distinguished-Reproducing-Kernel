import ParticleExchange
import ParticleRates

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

variable {D₁ D₂ U₃ D₃ V₁ V₂ V₃ H₁ H₂ H₃ : X}

theorem particle_exchange_move (w : rw_marked Q e o f M D₀ P)
    (same : SameRow Q V₁ U₁ ∧ SameRow Q H₁ D₁ ∧ SameRow Q V₂ U₂ ∧
      SameRow Q H₂ D₂ ∧ SameRow Q V₃ U₃ ∧ SameRow Q H₃ D₃)
    (action : ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ I J N W A E F G) :
    ExchangeAction Q e o V₁ H₁ V₂ H₂ V₃ H₃ I J N W A E F G := by
  have move : ∀ {u v a b z}, SameRow Q v u → ExchangeGap Q e o u a b z → ExchangeGap Q e o v a b z := by
    rintro u v a b z vu ⟨_,ay,uy⟩
    exact ⟨_,ay,am_move w uy (am_rev vu) am_refl am_refl⟩
  obtain ⟨up,down,next,back,last,rev⟩ := same
  obtain ⟨f₁,⟨_,_,f₂,f₃,xy⟩,⟨_,_,f₄,f₅,ij⟩,f₆⟩ := action
  exact ⟨move up f₁,⟨_,_,move down f₂,move next f₃,xy⟩,⟨_,_,move back f₄,move last f₅,ij⟩,move rev f₆⟩

/-- Agreement on three attained unit steps is equivalent to the
    measured rectangle rule, among all adjacent difference actions. -/
theorem particle_rate_identification (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (rt : am_mul Q e o r t U) :
    ∃ a b c d i j n m x y z l,
      ExchangeAction Q e o U t U k k t e o o o a b c d ∧
      ExchangeAction Q e o U t U k k t e e o o i j n m ∧
      ExchangeAction Q e o U t U k k t e e e o x y z l ∧
      ∀ U₁ D₁ U₂ D₂ U₃ D₃,
        ReportRates Q e o K r t U₁ D₁ U₂ D₂ U₃ D₃ ↔
          ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e o o o a b c d ∧
          ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e e o o i j n m ∧
          ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e e e o x y z l := by
  have rr := ad_axis w rt
  have rt' := an_sum_axis w rr am_unit three
  have rk := an_sum_axis w rt' am_unit four
  have ru := am_closed w rt rt'
  have ro := am_null w
  obtain ⟨a,b,c,d,one,_⟩ := particle_exchange w ru rt' ru rk rk rt' am_unit ro ro ro
  obtain ⟨i,j,n,m,second,_⟩ := particle_exchange w ru rt' ru rk rk rt' am_unit am_unit ro ro
  obtain ⟨x,y,z,l,last,_⟩ := particle_exchange w ru rt' ru rk rk rt' am_unit am_unit am_unit ro
  refine ⟨a,b,c,d,i,j,n,m,x,y,z,l,one,second,last,?_⟩
  intro U₁ D₁ U₂ D₂ U₃ D₃
  constructor
  · intro rates
    have eq := (particle_report_rates w kc lp two three four rt).mp rates
    exact ⟨particle_exchange_move w eq one,particle_exchange_move w eq second,particle_exchange_move w eq last⟩
  rintro ⟨f₁,f₂,f₃⟩
  exact (particle_report_rates w kc lp two three four rt).mpr
    (particle_exchange_unique w f₁ f₂ f₃ one second last)

#print axioms particle_exchange_move
#print axioms particle_rate_identification
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
