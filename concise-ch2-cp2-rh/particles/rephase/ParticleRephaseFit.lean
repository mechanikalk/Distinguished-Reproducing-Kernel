import ParticleTurnsReturn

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- On pulling back along a diagonal motion, the mixed coefficient
    is unchanged. The other two acquire the squared gains. -/
theorem particle_rephase_fit (w : rw_marked Q e o f M D₀ P)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (ck : TableAction K U')
    (ab : am_mul Q e o a b e)
    (fu : MotionGain Q e o U' F' a) (gu : MotionGain Q e o U' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mi : am_mul Q e o m i p) (nk : am_mul Q e o n k q)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (move : SectionMove U' A' H') :
    PlaneFit Q e o A' (BlockTwo Q e o f) p j q o := by
  rintro x A B C D ⟨u,v,_,_,_,_,⟨ru,rv,_,vf,sum⟩,⟨uu,uv,vv,_⟩,dz⟩
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨h,ye,_⟩ := ap_total w y e
  obtain ⟨l,yf,_⟩ := ap_total w y f
  obtain ⟨xe,xf⟩ := ap_coordinates w sum vf ru
  have au := fu x y u h xy ((first x u).mpr xe) ((first y h).mpr ye)
  have bv := gu x y v l xy ((second x v).mpr xf) ((second y l).mpr yf)
  obtain ⟨L₁,mA,_⟩ := am_total w (ad_axis w mi) A
  obtain ⟨L₂,nC,_⟩ := am_total w (ad_axis w nk) C
  have block := particle_tripod_block w ye yf (aq_quad w aa uu au au mA)
    (aq_quad w ab uv au bv am_one_left) (aq_quad w bb vv bv bv nC)
  obtain ⟨z,yz,t₁,t₂,t₃,t₄,r₁,r₂,li,bj,lk,zero,h₁,h₂,h₃⟩ := fit y L₁ B L₂ o block
  have Ap := particle_reassociate w (aq_comm w mA (am_closed w uu ru)) mi li
  have Cq := particle_reassociate w (aq_comm w nC (am_closed w vv rv)) nk lk
  exact ⟨z,(move xy z).mpr yz,t₁,t₂,t₃,t₄,r₁,r₂,Ap,bj,Cq,
    am_move w zero (am_rev dz) am_refl am_refl,h₁,h₂,h₃⟩

#print axioms particle_rephase_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
