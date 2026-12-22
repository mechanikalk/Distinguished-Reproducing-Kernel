import ParticlePath

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d j k l r t : X}

/-- Starting at a coefficient already reached, the flux equation
    selects precisely the next coefficient. In the reverse direction
    the predecessor may be named differently on the two paths. -/
theorem particle_flux_adjacent (w : rw_marked Q e o f M D₀ P)
    (path : ZCoeff Q e o l j a) (jk : IntrinsicSum Q j e k) :
    ZFlux Q e o l j k a b ↔ ZCoeff Q e o l k b := by
  have cj := zcoeff_count path
  constructor
  · intro flux
    have rl : Aligned Q e l := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,la⟩ := flux
      exact ad_axis w la
    have step := (zflux_iff w cj rl).mp flux
    refine zcoeff_next cj ?_ path step
    obtain ⟨_,_,_,_,_,_,kn,_,_,qa,kv,vb⟩ := step
    have nv := aq_live w kv (roc_live w cj jk) (roc_live w (rc_succ cj jk) kn)
    obtain ⟨y,yv⟩ := ap_divide w (ad_axis w vb) (am_closed w qa (zcoeff_axis path)) nv
    have yb := (am_cancel w nv (aq_comm w yv (ad_axis w vb)) vb).mpr am_refl
    exact ad_axis w (am_move w yv yb am_refl am_refl)
  intro next
  rcases zcoeff_cases next with ⟨ko,_⟩|⟨i,x,prev,last⟩
  · subst k
    exact (roc_live w cj jk am_refl).elim
  obtain ⟨n,h,q,u,v,ik,kn,in',lq,qx,kv,vb⟩ := last
  have ij := rc_injective w ik jk am_refl
  have xa := particle_path_single w prev path ij
  have rn := am_star_axis w (rc_self w (rc_succ (rc_succ cj jk) kn))
  have rl := az_diff_axis w (ad_axis w qx) (am_closed w in' rn) (an_swap w lq)
  exact (zflux_iff w cj rl).mpr ⟨n,h,q,u,v,jk,kn,am_move w in' ij am_refl am_refl,
    lq,am_move w qx am_refl xa am_refl,kv,vb⟩

/-- Four adjacent flux readings with a blank outgoing coefficient
    are equivalent to a single normalized coefficient path. No value
    or alignment of the trial label has been prescribed. -/
theorem particle_flux_chain (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) :
    (ZFlux Q e o l o e e b ∧ ZFlux Q e o l e r b c ∧
      ZFlux Q e o l r t c d ∧ ZFlux Q e o l t k d o) ↔
    (ZCoeff Q e o l e b ∧ ZCoeff Q e o l r c ∧ ZCoeff Q e o l t d ∧
      ZCoeff Q e o l k o) := by
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have start : ZCoeff Q e o l o e := zcoeff_first
  constructor
  · rintro ⟨f₁,f₂,f₃,f₄⟩
    have pb := (particle_flux_adjacent w start oe).mp f₁
    have pc := (particle_flux_adjacent w pb two).mp f₂
    have pd := (particle_flux_adjacent w pc three).mp f₃
    exact ⟨pb,pc,pd,(particle_flux_adjacent w pd four).mp f₄⟩
  rintro ⟨pb,pc,pd,last⟩
  exact ⟨(particle_flux_adjacent w start oe).mpr pb,(particle_flux_adjacent w pb two).mpr pc,
    (particle_flux_adjacent w pc three).mpr pd,(particle_flux_adjacent w pd four).mpr last⟩

/-- Every scalar label has all four successor readings. If the last
    one is blank as a row, the recovered origin itself can be used. -/
theorem particle_flux_exists (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (rl : Aligned Q e l) :
    ∃ b c d h, ZCoeff Q e o l e b ∧ ZCoeff Q e o l r c ∧ ZCoeff Q e o l t d ∧
      ZCoeff Q e o l k h ∧ (SameRow Q h o → ZCoeff Q e o l k o) := by
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have start : ZCoeff Q e o l o e := zcoeff_first
  obtain ⟨b,rb,step₁⟩ := zstep_total w rl (zcoeff_count start) am_unit oe
  have pb := zcoeff_next (zcoeff_count start) rb start step₁
  obtain ⟨c,rc,step₂⟩ := zstep_total w rl (zcoeff_count pb) rb two
  have pc := zcoeff_next (zcoeff_count pb) rc pb step₂
  obtain ⟨d,rd,step₃⟩ := zstep_total w rl (zcoeff_count pc) rc three
  have pd := zcoeff_next (zcoeff_count pc) rd pc step₃
  obtain ⟨h,rh,step₄⟩ := zstep_total w rl (zcoeff_count pd) rd four
  refine ⟨b,c,d,h,pb,pc,pd,zcoeff_next (zcoeff_count pd) rh pd step₄,?_⟩
  intro ho
  obtain ⟨n,g,q,u,v,tk,kn,tn,lq,qd,kv,vh⟩ := step₄
  exact zcoeff_next (zcoeff_count pd) (am_null w) pd
    ⟨n,g,q,u,v,tk,kn,tn,lq,qd,kv,am_move w vh am_refl ho am_refl⟩

#print axioms particle_flux_adjacent
#print axioms particle_flux_chain
#print axioms particle_flux_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
