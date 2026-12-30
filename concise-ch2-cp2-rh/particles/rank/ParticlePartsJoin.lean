import ParticleParts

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

/-- There is no compatibility condition left between the four
    orders. Any four sections having the respective scaling laws
    occur as the ray coefficients of their sum. -/
theorem particle_parts_join (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B')
    (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (pa : SectionPower Q e o A' o) (pb : SectionPower Q e o B' e)
    (pc : SectionPower Q e o C' r) (pd : SectionPower Q e o D' t) :
    ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ RayParts Q e o F' A' B' C' D' := by
  let F' := SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D')
  have sec : SectionSpan Q e o (fun _ => True) K F' :=
    fun _ col mul add eq =>
      add _ _ (add _ _ (aa _ col mul add eq) (cc _ col mul add eq))
        (add _ _ (bb _ col mul add eq) (dd _ col mul add eq))
  refine ⟨F',sec,?_⟩
  intro x a b c d ray
  obtain ⟨A,ax⟩ := (particle_span w kc two three aa x).1
  obtain ⟨B,bx⟩ := (particle_span w kc two three bb x).1
  obtain ⟨C,cx⟩ := (particle_span w kc two three cc x).1
  obtain ⟨D,dx⟩ := (particle_span w kc two three dd x).1
  have actual : RayLaw Q e o F' x A B C D := by
    intro s y z sx output
    have rs := ad_axis w sx
    obtain ⟨p,ss,_⟩ := am_total w rs s
    obtain ⟨q,sp,_⟩ := am_total w rs p
    have rise : ∀ {H : X → X → Prop} {j v u}, SectionPower Q e o H j → H x v →
        rpow_at Q e o s j u → ∃ z, H y z ∧ am_mul Q e o u v z := by
      intro H j v u power hv su
      obtain ⟨_,_,st,tv,hy⟩ := power _ _ _ _ sx hv
      exact ⟨_,hy,am_move w tv (rpow_unique w st su) am_refl am_refl⟩
    have sq := rpow_succ (rpow_one w rs) two ss
    obtain ⟨i,ay,ea⟩ := rise pa ax (rpow_zero rs)
    obtain ⟨j,by',sb⟩ := rise pb bx (rpow_one w rs)
    obtain ⟨n,cy,pc'⟩ := rise pc cx sq
    obtain ⟨m,dy,qd⟩ := rise pd dx (rpow_succ sq three sp)
    have add := (an_group w).reversible.toProbeSum.total
    obtain ⟨g,ic⟩ := add i n
    obtain ⟨h,jd⟩ := add j m
    obtain ⟨v,gh⟩ := add g h
    have hit : F' y v := ⟨g,h,⟨i,n,ay,cy,ic⟩,⟨j,m,by',dy,jd⟩,gh⟩
    have vz := particle_section_single w kc two three sec hit output
    exact (particle_blend_ray w ss sp).mp
      ⟨i,j,n,m,g,h,ea,sb,pc',qd,ic,jd,(ag_rows w am_refl am_refl vz).mp gh⟩
  obtain ⟨av,bv,cv,dv⟩ := particle_law_unique w kc two three sec actual ray
  exact ⟨particle_section_rows w kc aa ax av,particle_section_rows w kc bb bx bv,
    particle_section_rows w kc cc cx cv,particle_section_rows w kc dd dx dv⟩

#print axioms particle_parts_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
