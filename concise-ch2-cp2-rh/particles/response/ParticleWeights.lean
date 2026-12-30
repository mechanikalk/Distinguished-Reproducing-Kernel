import ParticleLinear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c m t u v z B C D I J N W Y Z : X}

/-- The same scalar m multiplies all four components. Their
    weighted sum is the scaled ray at a with coefficients
    I, tJ, tN and W. This factorization needs no division by m. -/
theorem particle_weighted_ray (w : rw_marked Q e o f M D₀ P)
    (aa : am_mul Q e o a a u) (au : am_mul Q e o a u v)
    (ta : am_mul Q e o t a b) (tu : am_mul Q e o t u c)
    (mb : am_mul Q e o m b B) (mc : am_mul Q e o m c C) (mv : am_mul Q e o m v D)
    (tb : am_mul Q e o t J Y) (tc : am_mul Q e o t N Z) :
    (∃ i j k l r s, am_mul Q e o m I i ∧ am_mul Q e o B J j ∧
      am_mul Q e o C N k ∧ am_mul Q e o D W l ∧
      IntrinsicSum Q i k r ∧ IntrinsicSum Q j l s ∧ IntrinsicSum Q r s z) ↔
    ∃ p, RayValue Q e o a I Y Z W p ∧ am_mul Q e o m p z := by
  have add := (an_group w).reversible.toProbeSum.total
  have ra := ad_axis w aa
  have ru := am_closed w aa ra
  have rm := ad_axis w mb
  obtain ⟨A,ay,_⟩ := am_total w ra Y
  obtain ⟨H,uz,_⟩ := am_total w ru Z
  obtain ⟨U,uw,_⟩ := am_total w ru W
  obtain ⟨V,av,_⟩ := am_total w ra U
  obtain ⟨R,ih⟩ := add I H
  obtain ⟨T,yt⟩ := add Y U
  obtain ⟨S,ats,_⟩ := am_total w ra T
  have avs := ag_distrib w yt ay av ats
  obtain ⟨p,sum⟩ := add R S
  have ray : RayValue Q e o a I Y Z W p := ⟨u,H,U,R,T,S,aa,uz,uw,ih,yt,ats,sum⟩
  obtain ⟨i,mi,_⟩ := am_total w rm I
  obtain ⟨j,mj,_⟩ := am_total w rm A
  obtain ⟨k,mk,_⟩ := am_total w rm H
  obtain ⟨l,ml,_⟩ := am_total w rm V
  have bj := am_compose w mb (am_compose w (aq_comm w ta ra) tb ay) mj
  have ck := am_compose w mc (am_compose w (aq_comm w tu ru) tc uz) mk
  have dl := am_compose w mv (am_compose w au uw av) ml
  obtain ⟨r,mr,_⟩ := am_total w rm R
  obtain ⟨s,ms,_⟩ := am_total w rm S
  have ik := ag_distrib w ih mi mk mr
  have jl := ag_distrib w avs mj ml ms
  constructor
  · rintro ⟨_,_,_,_,_,_,mi',bj',ck',dl',ik',jl',sum'⟩
    have rr := (an_group w).single ((ag_rows w (am_congr w mi mi' am_refl am_refl)
      (am_congr w ck ck' am_refl am_refl) am_refl).mp ik) ik'
    have ss := (an_group w).single ((ag_rows w (am_congr w bj bj' am_refl am_refl)
      (am_congr w dl dl' am_refl am_refl) am_refl).mp jl) jl'
    obtain ⟨_,mp,_⟩ := am_total w rm p
    have same := (an_group w).single ((ag_rows w rr ss am_refl).mp (ag_distrib w sum mr ms mp)) sum'
    exact ⟨p,ray,am_move w mp am_refl am_refl same⟩
  rintro ⟨_,ray',mp'⟩
  have mp := am_move w mp' am_refl (particle_ray_same w ray' ray) am_refl
  exact ⟨i,j,k,l,r,s,mi,bj,ck,dl,ik,jl,ag_distrib w sum mr ms mp⟩

#print axioms particle_weighted_ray
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
