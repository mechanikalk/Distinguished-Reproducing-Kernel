import ParticleRay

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

/-- The two parity sums give a single output row. -/
theorem particle_ray_same (w : rw_marked Q e o f M D₀ P)
    (left : RayValue Q e o s a b c d x) (right : RayValue Q e o s a b c d y) :
    SameRow Q x y := by
  obtain ⟨_,_,_,_,_,_,ss,tc,td,au,bv,sh,gk⟩ := left
  obtain ⟨_,_,_,_,_,_,ss',tc',td',au',bv',sh',gk'⟩ := right
  have eq := am_congr w ss ss' am_refl am_refl
  have eu := am_congr w tc tc' eq am_refl
  have ev := am_congr w td td' eq am_refl
  have eg := (an_group w).single ((ag_rows w am_refl eu am_refl).mp au) au'
  have eh := (an_group w).single ((ag_rows w am_refl ev am_refl).mp bv) bv'
  have ek := am_congr w sh sh' am_refl eh
  exact (an_group w).single ((ag_rows w eg ek am_refl).mp gk) gk'

/-- Adding two responses adds their coefficients in each slot. -/
theorem particle_ray_add (w : rw_marked Q e o f M D₀ P)
    (left : RayValue Q e o s a b c d x) (right : RayValue Q e o s A B C D y)
    (aa : IntrinsicSum Q a A i) (bb : IntrinsicSum Q b B j)
    (cc : IntrinsicSum Q c C l) (dd : IntrinsicSum Q d D p)
    (xy : IntrinsicSum Q x y z) : RayValue Q e o s i j l p z := by
  obtain ⟨t,u,v,g,h,k,ss,tc,td,au,bv,sh,gk⟩ := left
  obtain ⟨_,_,_,G,H,_,ss',tC,tD,AU,BV,sH,GK⟩ := right
  have eq := am_congr w ss' ss am_refl am_refl
  have rs := ad_axis w ss
  have rt := ad_axis w tc
  obtain ⟨_,tl,_⟩ := am_total w rt l
  obtain ⟨_,tp,_⟩ := am_total w rt p
  obtain ⟨_,gG⟩ := (an_group w).reversible.toProbeSum.total g G
  obtain ⟨h',hH⟩ := (an_group w).reversible.toProbeSum.total h H
  obtain ⟨_,sk,_⟩ := am_total w rs h'
  have uU := ag_distrib w cc tc (am_move w tC eq am_refl am_refl) tl
  have vV := ag_distrib w dd td (am_move w tD eq am_refl am_refl) tp
  exact ⟨t,_,_,_,_,_,ss,tl,tp,raq_medial w au AU aa uU gG,raq_medial w bv BV bb vV hH,
    sk,raq_medial w gk GK gG (ag_distrib w hH sh sH sk) xy⟩

/-- A common scalar on the output commutes with the input displacement. -/
theorem particle_ray_scale (w : rw_marked Q e o f M D₀ P)
    (read : RayValue Q e o s a b c d x)
    (la : am_mul Q e o l a A) (lb : am_mul Q e o l b B)
    (lc : am_mul Q e o l c C) (ld : am_mul Q e o l d D)
    (lx : am_mul Q e o l x y) : RayValue Q e o s A B C D y := by
  obtain ⟨t,u,v,g,h,k,ss,tc,td,au,bv,sh,gk⟩ := read
  have rl := ad_axis w lx
  obtain ⟨_,lu,_⟩ := am_total w rl u
  obtain ⟨_,lv,_⟩ := am_total w rl v
  obtain ⟨_,lg,_⟩ := am_total w rl g
  obtain ⟨_,lh,_⟩ := am_total w rl h
  obtain ⟨_,lk,_⟩ := am_total w rl k
  exact ⟨t,_,_,_,_,_,ss,raq_cross w lc tc lu,raq_cross w ld td lv,
    ag_distrib w au la lu lg,ag_distrib w bv lb lv lh,raq_cross w lh sh lk,ag_distrib w gk lg lk lx⟩

#print axioms particle_ray_same
#print axioms particle_ray_add
#print axioms particle_ray_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
