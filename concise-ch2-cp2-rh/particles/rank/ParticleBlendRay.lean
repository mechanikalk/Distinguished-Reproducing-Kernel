import ParticlePlaneTerms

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

/-- Evaluating against the successive powers of a scalar gives
    exactly the two parity sums on the corresponding ray. -/
theorem particle_blend_ray (w : rw_marked Q e o f M D₀ P)
    (ss : am_mul Q e o s s p) (sp : am_mul Q e o s p q) :
    Blend Q e o e s p q a b c d z ↔ RayValue Q e o s a b c d z := by
  have rs := ad_axis w ss
  constructor
  · rintro ⟨_,_,k,_,r,t,ea,sb,pc,qd,ik,jl,rt⟩
    obtain ⟨v,pd,_⟩ := am_total w (am_closed w ss rs) d
    obtain ⟨h,bv⟩ := (an_group w).reversible.toProbeSum.total b v
    have ia := am_congr w ea am_one_left am_refl am_refl
    have sv := particle_reassociate w sp pd qd
    exact ⟨p,k,v,r,h,t,ss,pc,pd,(ag_rows w ia am_refl am_refl).mp ik,bv,
      particle_merge w bv sb sv jl,rt⟩
  rintro ⟨_,u,v,g,_,k,ss',tc,td,au,bv,sh,gk⟩
  have tp := am_congr w ss' ss am_refl am_refl
  obtain ⟨j,sb,_⟩ := am_total w rs b
  obtain ⟨l,sv,_⟩ := am_total w rs v
  have qd := am_compose w sp (am_move w td tp am_refl am_refl) sv
  exact ⟨a,j,u,l,g,k,am_one_left,sb,am_move w tc tp am_refl am_refl,qd,
    au,ag_distrib w bv sb sv sh,gk⟩

/-- Changing the multiplier on a blank coefficient preserves
    every representative of its output row. -/
theorem particle_blend_blank (w : rw_marked Q e o f M D₀ P)
    (ru : Aligned Q e u) (vo : am_mul Q e o v o z) : am_mul Q e o u o z :=
  am_move w (am_zero_right w ru) am_refl am_refl (am_rev ((am_zero w vo).mpr (.inr am_refl)))

theorem particle_blend_linear (w : rw_marked Q e o f M D₀ P)
    (ss : am_mul Q e o s s p) (sp : am_mul Q e o s p q)
    (ru : Aligned Q e u) (rv : Aligned Q e v) :
    Blend Q e o e s u v a b o o z ↔ RayValue Q e o s a b o o z := by
  have rp := am_closed w ss (ad_axis w ss)
  have rq := am_closed w sp rp
  refine Iff.trans ?_ (particle_blend_ray w ss sp)
  constructor
  · rintro ⟨_,_,_,_,_,_,ea,sb,uo,vo,ik,jl,rt⟩
    exact ⟨_,_,_,_,_,_,ea,sb,particle_blend_blank w rp uo,particle_blend_blank w rq vo,ik,jl,rt⟩
  rintro ⟨_,_,_,_,_,_,ea,sb,po,qo,ik,jl,rt⟩
  exact ⟨_,_,_,_,_,_,ea,sb,particle_blend_blank w ru po,particle_blend_blank w rv qo,ik,jl,rt⟩

theorem particle_blend_quadratic (w : rw_marked Q e o f M D₀ P)
    (ss : am_mul Q e o s s p) (sp : am_mul Q e o s p q) (rv : Aligned Q e v) :
    Blend Q e o e s p v a b c o z ↔ RayValue Q e o s a b c o z := by
  have rq := am_closed w sp (am_closed w ss (ad_axis w ss))
  refine Iff.trans ?_ (particle_blend_ray w ss sp)
  constructor
  · rintro ⟨_,_,_,_,_,_,ea,sb,pc,vo,ik,jl,rt⟩
    exact ⟨_,_,_,_,_,_,ea,sb,pc,particle_blend_blank w rq vo,ik,jl,rt⟩
  rintro ⟨_,_,_,_,_,_,ea,sb,pc,qo,ik,jl,rt⟩
  exact ⟨_,_,_,_,_,_,ea,sb,pc,particle_blend_blank w rv qo,ik,jl,rt⟩

theorem particle_blend_swap (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (blend : Blend Q e o A B C D a b c d z) : Blend Q e o a b c d A B C D z := by
  obtain ⟨_,_,_,_,_,_,aa,bb,cc,dd,ik,jl,rt⟩ := blend
  exact ⟨_,_,_,_,_,_,aq_comm w aa ra,aq_comm w bb rb,aq_comm w cc rc,aq_comm w dd rd,ik,jl,rt⟩

#print axioms particle_blend_ray
#print axioms particle_blend_blank
#print axioms particle_blend_linear
#print axioms particle_blend_quadratic
#print axioms particle_blend_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
