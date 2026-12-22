import ParticleFactorComplete
import ParticleFactorEven
import ParticleFactorAll
import ParticleFactorTransfer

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

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The third iterate reverses all inputs. Equality at those inputs
    removes both odd orders. The value at the origin was removed
    separately so the sole surviving order is two. -/
theorem particle_factor_centered (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') (center : H' o o)
    (test : SplitMotion Q K H' R') : PowerSpace Q e o K r H' := by
  have period := particle_factor_period w kc lp two three test
  have ck := test.1
  have move : SectionMove R' H' H' := test.2.1
  refine particle_factor_even w kc two three sh center ?_
  intro x y neg z
  obtain ⟨u,xu⟩ := ck.total x
  obtain ⟨v,uv⟩ := ck.total u
  obtain ⟨i,vi⟩ := ck.total v
  obtain ⟨j,ij⟩ := ck.total i
  obtain ⟨l,jl⟩ := ck.total j
  obtain ⟨m,lm⟩ := ck.total l
  have xi := (period x u v i j l m xu uv vi ij jl lm).1
  have vy := ck.respects am_refl ((hs_point_rows w kc lp i y).2.mp (an_unique w xi neg)) vi
  exact (move xu z).trans ((move uv z).trans (move vy z))

/-- Recover both primitive readings from a single live centered
    section. The input here includes neither an order nor a product. -/
theorem particle_factor_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (center : H' o o) (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    (∃ R', SplitMotion Q K H' R') ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
      SectionProduct Q e o F' G' T' ∧ (¬ SameRow Q a o) ∧ SectionRatio Q e o H' T' a := by
  constructor
  · rintro ⟨R',test⟩
    have ph := particle_factor_centered w kc lp two three sh center test
    obtain ⟨F',G',T',a,lf,lg,pt,prod,nz,ratio⟩ := particle_factor_all w kc lp two three ph live
    have pass := (particle_factor_multiple w kc two three sh pt.1 nz ratio R').mp test
    exact ⟨F',G',T',a,(particle_factor_iff w kc lp two three lf lg pt.1 prod).mp
      ⟨R',pass⟩,pt,prod,nz,ratio⟩
  rintro ⟨F',G',T',a,pair,pt,prod,nz,ratio⟩
  obtain ⟨u,v,ph⟩ := sixth_pair w
  obtain ⟨R',_,test,_⟩ := particle_factor_complete w kc lp two three pair pt.1 prod ph
  exact ⟨R',(particle_factor_multiple w kc two three sh pt.1 nz ratio R').mpr test⟩

#print axioms particle_factor_centered
#print axioms particle_factor_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
