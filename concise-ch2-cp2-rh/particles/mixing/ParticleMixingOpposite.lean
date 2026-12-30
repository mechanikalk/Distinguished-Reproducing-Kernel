import ParticleMixingMeasured

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The mixture really passes the original area and product tests.
    An arbitrary pointwise linear combination need not do so. -/
theorem particle_mixing_opposite (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (neg : IntrinsicSum Q e g o) (gi : am_mul Q e o g i u) (gk : am_mul Q e o g k v)
    (jz : am_mul Q e o j Z e) (ik : am_star Q e o i k)
    (size : ∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e)
    (pu : PowerSpace Q e o K r U') (cu : SectionChart Q e o f U' u j v o)
    (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    U' e u ∧ exactGraph U' := by
  intro cycle read exactGraph cycles equation
  obtain ⟨a,b,c,_,_,_,fit⟩ := (particle_block_complete w kc two three pu.1).2.2.1 pu.2
  obtain ⟨au,bj,cv,_⟩ := particle_chart_unique w kc two three pu.1
    ((particle_block_chart w (d:=o)).2.1 fit) cu
  have moved : PlaneFit Q e o U' (BlockTwo Q e o f) u j v o := by
    intro x A B C D block
    obtain ⟨q,xq,blend⟩ := fit x A B C D block
    exact ⟨q,xq,particle_blend_move w blend ⟨au,bj,cv,am_refl⟩⟩
  have uv := ac_star_product w (an_self w neg) ik gi gk
  have middle := (mixed U' u j v pu (am_star_axis w uv) (ad_axis w jz)
    (am_star_axis w (am_star_rev w uv)) moved j).mpr am_refl
  obtain ⟨eu,fv⟩ := particle_tripod_ends w kc pu moved
  obtain ⟨n,h,ip,tn,rh⟩ := size
  have up := particle_rephase_negative w neg ((an_left w neg).mp gi) ip
  obtain ⟨V',W',orbit⟩ := cycles U' pu
  exact ⟨eu,V',W',orbit,(equation U' V' W' orbit).mpr ⟨u,j,v,eu,fv,middle,jz,uv,n,h,up,tn,rh⟩⟩

#print axioms particle_mixing_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
