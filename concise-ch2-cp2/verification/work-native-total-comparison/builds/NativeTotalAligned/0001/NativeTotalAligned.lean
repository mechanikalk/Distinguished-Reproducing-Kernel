import NativeSightBook

/-! A parallel correspondence fixing the origin preserves alignment with every direction. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop} {e f o : X}

theorem total_aligned (p : Spine Q e f o) (m : Generation.Parallel Q M) (mo : M o o)
    {x y : X} (xy : M x y) (k : X) : Aligned Q k x ↔ Aligned Q k y := by
  obtain ⟨_,_,b,h,r⟩ := p.orbits.transitive k
  rcases p.split r with z|n
  · have hk := (b.origin h).mpr z
    have all (u : X) : Aligned Q k u :=
      ⟨u,.inr (fun ⟨t,w,_⟩ => hk t w),fun _ => Iff.rfl⟩
    exact ⟨fun _ => all y,fun _ => all x⟩
  have nk : ¬ Origin Q k := fun z => n ((b.origin h).mp z)
  obtain ⟨j,nj,s⟩ := p.perp k
  have test (u : X) : Aligned Q k u ↔ Same Q j o u := by
    refine ⟨?_,p.common_silent nj nk s⟩
    rintro ⟨_,ray,row⟩
    exact link (p.on_ray nj nk s ray) (fun t _ => row t)
  exact (test x).trans ((m.compare nj mo xy).trans (test y).symm)

#print axioms total_aligned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
