import ParticleChannels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d j k l n r s t A B : X}

/-- In a flux step a blank input forces a blank output whenever
    both successive multipliers are nonzero. -/
theorem particle_flux_blank (w : rw_marked Q e o f M D₀ P)
    (kn : IntrinsicSum Q k e n) (nk : ¬ SameRow Q k o) (nn : ¬ SameRow Q n o)
    (flux : ZFlux Q e o l j k a b) (ao : SameRow Q a o) : SameRow Q b o := by
  obtain ⟨u,c,m,h,v,_,ku,kb,ja,ch,uh,la⟩ := flux
  have nh := am_move w uh ((an_group w).single ku kn) am_refl am_refl
  have vo := (am_zero w la).mpr (.inr ao)
  have ho := ((am_zero w nh).mp vo).resolve_left nn
  have co := am_trans ((rc_add_zero w ho).mp ch) ((am_zero w ja).mpr (.inr ao))
  exact ((am_zero w kb).mp co).resolve_left nk

/-- Any live coefficient forces a live origin reading. -/
theorem particle_origin_live (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k)
    (live : ¬ SameRow Q a o ∨ ¬ SameRow Q b o ∨ ¬ SameRow Q c o ∨ ¬ SameRow Q d o)
    (chain : ZFlux Q e o l o e a b ∧ ZFlux Q e o l e r b c ∧
      ZFlux Q e o l r t c d ∧ ZFlux Q e o l t k d o) :
    ¬ SameRow Q a o := by
  intro ao
  obtain ⟨ab,bc,cd,_⟩ := chain
  have ce := count_one w
  have cr := rc_succ ce two
  have nr := roc_live w ce two
  have nt := roc_live w cr three
  have nk := roc_live w (rc_succ cr three) four
  have bo := particle_flux_blank w two (am_one_live w) nr ab ao
  have co := particle_flux_blank w three nr nt bc bo
  have dz := particle_flux_blank w four nt nk cd co
  rcases live with na|nb|nc|nd
  · exact na ao
  · exact nb bo
  · exact nc co
  exact nd dz

/-- A common scale on adjacent coefficients preserves the flux
    equation at the original label. -/
theorem particle_flux_scale (w : rw_marked Q e o f M D₀ P)
    (flux : ZFlux Q e o l j k a b)
    (sa : am_mul Q e o s a A) (sb : am_mul Q e o s b B) :
    ZFlux Q e o l j k A B := by
  obtain ⟨u,c,m,h,v,jk,ku,kb,ja,ch,uh,la⟩ := flux
  have mul := am_total w (ad_axis w sa)
  obtain ⟨_,sc,_⟩ := mul c
  obtain ⟨_,sm,_⟩ := mul m
  obtain ⟨_,sh,_⟩ := mul h
  obtain ⟨_,sv,_⟩ := mul v
  exact ⟨u,_,_,_,_,jk,ku,raq_cross w sb kb sc,raq_cross w sa ja sm,
    ag_distrib w ch sc sh sm,raq_cross w sh uh sv,raq_cross w sa la sv⟩

/-- Divide every coefficient by the live origin reading. Restoring
    that single scale reproduces the original coefficients exactly. -/
theorem particle_origin_scale (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (ra : Aligned Q e a)
    (live : ¬ SameRow Q a o ∨ ¬ SameRow Q b o ∨ ¬ SameRow Q c o ∨ ¬ SameRow Q d o)
    (chain : ZFlux Q e o l o e a b ∧ ZFlux Q e o l e r b c ∧
      ZFlux Q e o l r t c d ∧ ZFlux Q e o l t k d o) :
    ∃ B C D, RadialFlux Q e o r t k l B C D ∧ am_mul Q e o a B b ∧
      am_mul Q e o a C c ∧ am_mul Q e o a D d := by
  have na := particle_origin_live w two three four live chain
  obtain ⟨p,rp,_,_,ap,pa,_⟩ := am_inverse w ra na
  obtain ⟨B,pb,_⟩ := am_total w rp b
  obtain ⟨C,pc,_⟩ := am_total w rp c
  obtain ⟨D,pd,_⟩ := am_total w rp d
  have restore : ∀ {x y}, am_mul Q e o p x y → am_mul Q e o a y x := by
    intro x y px
    obtain ⟨_,ay,_⟩ := am_total w ra y
    exact am_move w ay am_refl am_refl (am_rev (am_assoc w ap px am_one_left ay))
  obtain ⟨ab,bc,cd,dz⟩ := chain
  exact ⟨B,C,D,⟨particle_flux_scale w ab pa pb,particle_flux_scale w bc pb pc,
    particle_flux_scale w cd pc pd,particle_flux_scale w dz pd (am_zero_right w rp)⟩,
    restore pb,restore pc,restore pd⟩

#print axioms particle_flux_blank
#print axioms particle_origin_live
#print axioms particle_flux_scale
#print axioms particle_origin_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
