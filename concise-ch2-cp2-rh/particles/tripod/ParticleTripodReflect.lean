import ParticleTripodPoint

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

/-- The existing transverse half-turn exchanges the two normalized
    solutions up to a common sign. It fixes the marked unit. -/
theorem particle_tripod_reflect (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V')
    (ra : Aligned Q e a) (rb : Aligned Q e b) (opp : IntrinsicSum Q a b o)
    (fu : PlaneFit Q e o U' (BlockTwo Q e o f) a e a o)
    (fv : PlaneFit Q e o V' (BlockTwo Q e o f) b e b o) :
    ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
        (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
          FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V') := by
  have rg := (an_axis w neg).1
  have gg := sign_unit w neg
  obtain ⟨Y',ck,cl,ee,carry⟩ := particle_transverse w kc lp (i:=g) ⟨g,an_self w neg,gg⟩
  refine ⟨Y',ck,cl,ee,carry,?_⟩
  have scaled := (particle_power_space w kc lp r).2.1.1 g _ rg pv
  intro x y xy z
  obtain ⟨u,v,point⟩ := particle_frame_at w x
  obtain ⟨d,gv,_⟩ := am_total w rg v
  obtain ⟨_,_,_,df,sum⟩ := carry x y u v d xy point gv
  obtain ⟨yu,yd⟩ := ap_coordinates w sum df point.1
  obtain ⟨ru,_,_,vf,coord⟩ := point
  obtain ⟨xu,xv⟩ := ap_coordinates w coord vf ru
  obtain ⟨i,uu,_⟩ := am_total w xu.1 u
  obtain ⟨j,uv,_⟩ := am_total w xu.1 v
  obtain ⟨k,vv,_⟩ := am_total w xv.1 v
  obtain ⟨l,gj,_⟩ := am_total w rg j
  have ud := raq_cross w gv uv gj
  have dd := aq_quad w gg vv gv gv am_one_left
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ik⟩ := add i k
  obtain ⟨q,ap,_⟩ := am_total w ra p
  obtain ⟨s,bp,_⟩ := am_total w rb p
  obtain ⟨m,qj⟩ := add q j
  obtain ⟨n,sl⟩ := add s l
  have hit := particle_tripod_read w kc pu ra fu (particle_tripod_block w xu xv uu uv vv) ik ap qj
  have other := particle_tripod_read w kc pv rb fv (particle_tripod_block w yu yd uu ud dd) ik bp sl
  have qs := ad_right w (an_group w) opp ap bp am_zero_left
  have mn := raq_neg_add w qs ((an_left w neg).mp gj) qj sl
  have back : SectionScale Q e o g V' y m := ⟨n,other,sign_mul w neg (an_swap w mn)⟩
  exact ⟨fun hz => particle_section_rows w kc scaled.1 back
      (particle_section_single w kc two three pu.1 hit hz),
    fun vz => particle_section_rows w kc pu.1 hit
      (particle_section_single w kc two three scaled.1 back vz)⟩

#print axioms particle_tripod_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
