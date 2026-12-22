import ParticleCoordinates

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d h k q v m z B C D I J N W : X}

/-- Combine the four measured moments in ascending degree and
    regroup the result by parity. The two coordinate systems give
    exactly the same readings on every representative of q. -/
theorem particle_basis (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (coords : DegreeCoordinates Q e o h k a b c d I J N W)
    (qq : am_mul Q e o q q v) (qd : am_mul Q e o q v D)
    (one : Blend Q e o m B C D e e e e e) (lin : Blend Q e o m B C D o h k e q)
    (quad : Blend Q e o m B C D o o h e v) (cub : Blend Q e o m B C D o o o e D) :
    Blend Q e o m B C D I J N W z ↔ RayValue Q e o q a b c d z := by
  obtain ⟨ai,_,_,_,_,_,hb,kb,hc,au,av,gw,ab,_,pc,ld⟩ := coords
  have add := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have rq := ad_axis w qq
  have rv := am_closed w qq rq
  obtain ⟨x,qb,_⟩ := am_total w rq b
  obtain ⟨y,vc,_⟩ := am_total w rv c
  obtain ⟨u,vd,_⟩ := am_total w rv d
  obtain ⟨t,qu,_⟩ := am_total w rq u
  have ae := am_one_right w ra
  have first := particle_blend_scale w one (am_move w ae am_refl am_refl ai) ae ae ae ae
  have second := particle_blend_scale w lin (am_zero_right w rb) (aq_comm w hb rb)
    (aq_comm w kb rb) (am_one_right w rb) (aq_comm w qb rb)
  have third := particle_blend_scale w quad (am_zero_right w rc) (am_zero_right w rc)
    (aq_comm w hc rc) (am_one_right w rc) (aq_comm w vc rc)
  have fourth := particle_blend_scale w cub (am_zero_right w rd) (am_zero_right w rd)
    (am_zero_right w rd) (am_one_right w rd) (aq_comm w (am_compose w qd vd qu) rd)
  obtain ⟨p,ax⟩ := add a x
  obtain ⟨l,py⟩ := add p y
  obtain ⟨Z,lt⟩ := add l t
  have low := particle_blend_add w first second (zero I).2 au av ab ax
  have mid := particle_blend_add w low third (zero I).2 (zero J).2 gw pc py
  have high := particle_blend_add w mid fourth (zero I).2 (zero J).2 (zero N).2 ld lt
  obtain ⟨g,ay⟩ := add a y
  obtain ⟨r,bu⟩ := add b u
  obtain ⟨s,qr,_⟩ := am_total w rq r
  obtain ⟨_,yt⟩ := add y t
  have gs := raq_medial w ax yt ay (ag_distrib w bu qb qu qr) (az_rotate w py yt lt)
  have ray : RayValue Q e o q a b c d Z := ⟨v,y,u,g,r,s,qq,vc,vd,ay,bu,qr,gs⟩
  constructor
  · intro blend
    have eq := particle_blend_same w high blend
    exact ⟨v,y,u,g,r,s,qq,vc,vd,ay,bu,qr,(ag_rows w am_refl am_refl eq).mp gs⟩
  intro value
  have eq := particle_ray_same w ray value
  exact particle_blend_add w mid fourth (zero I).2 (zero J).2 (zero N).2 ld
    ((ag_rows w am_refl am_refl eq).mp lt)

#print axioms particle_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
