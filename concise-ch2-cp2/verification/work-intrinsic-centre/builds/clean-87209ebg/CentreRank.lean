import CentreBase

/-! The marked pair has unit spread. Every live direction admits a
perpendicular, and two directions perpendicular to it share a pencil. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop} {e f o : X}

theorem spread_rank (p : Spine Q e f o) :
    RaySpread Q e e f e ∧ (∀ x, ¬ Origin Q x → ∃ y, RaySpread Q e x y e) ∧
    ¬ ∃ x y z, RaySpread Q e x y e ∧ RaySpread Q e x z e ∧ RaySpread Q e y z e := by
  have unit (x y : X) : RaySpread Q e x y e ↔
      (¬ Origin Q x) ∧ (¬ Origin Q y) ∧ Same Q y o x := by
    constructor
    · rintro ⟨_,r⟩
      obtain ⟨nx,ny⟩ := ray_live p r
      have h := (ray_perpendicular p r).2.mp rfl
      exact ⟨nx,ny,fun t rt => ⟨fun k => (p.origin t k).elim,fun k => (h t rt k).elim⟩⟩
    rintro ⟨nx,ny,s⟩
    obtain ⟨a,t,r⟩ := ray_total p nx ny
    have eq := (ray_perpendicular p r).2.mpr (fun u ru h => p.origin u ((s u ru).mpr h))
    exact ⟨t,eq ▸ r⟩
  refine ⟨(unit e f).mpr ⟨p.unit,p.upright,(p.low e).mp (.inl rfl)⟩,?_,?_⟩
  · intro x nx
    obtain ⟨y,ny,s⟩ := p.perp x
    exact ⟨y,(unit x y).mpr ⟨nx,ny,s⟩⟩
  rintro ⟨x,y,z,xy,xz,yz⟩
  obtain ⟨nx,ny,sy⟩ := (unit x y).mp xy
  obtain ⟨_,nz,sz⟩ := (unit x z).mp xz
  have a := p.common_silent nx ny ((p.orthogonal ny nx).mp sy) ((p.orthogonal nz nx).mp sz)
  have self := (p.aligned_probe ny nz a o y).mpr ((unit y z).mp yz).2.2
  exact ny (diagonal_null p (silent_pair p (fun t rt h => p.origin t ((self t rt).mpr h))))

#print axioms spread_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
