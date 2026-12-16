import NativePencilOrbitFourSeparation
import NativePencilOrbitAxes

/-! Keep the initial crossing. Move a diagonal corner into the first
pencil and pull back the second test. The corner is silent for neither
original test, so neither member of the new pair can share an old ray. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop} {e f o k : X}
variable (p : Spine Q e f o)
include p

theorem perpendicular_crossing (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Crossing Q k l ∧ Same Q l o k := by
  obtain ⟨_,a,d,ka,ra⟩ := p.orbits.transitive k
  have na := fun hz => nk ((d.origin ka).mpr hz)
  obtain ⟨l,lf⟩ := d.right f
  refine ⟨l,fun hz => p.upright ((d.origin lf).mp hz),?_,
    d.flip.same lf (p.bridge_pin d.flip) ka ((p.low _).mp ra)⟩
  intro x y
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,dy⟩ := d.left y
  obtain ⟨_,u,v⟩ := p.crossing _ _
  obtain ⟨z,dz⟩ := d.right _
  exact ⟨z,d.flip.same ka dx dz ((p.change ra na _ _).mpr u),d.flip.same lf dz dy v⟩

theorem four : Four Q := by
  obtain ⟨k,col,row⟩ := p.corner
  have le : ¬ Same Q e o k := fun h => p.live (link h (flip col))
  have lf : ¬ Same Q f o k := by
    obtain ⟨_,d,ef,_⟩ := p.exchange
    exact fun h => p.live (d.flip.same ef (p.bridge_pin d.flip) ef (link h (flip row)))
  have nk : ¬ Origin Q k := fun hz => le ((p.pin hz).symm ▸ (ident (k:=e) (x:=o)))
  obtain ⟨l,nl,cross,s⟩ := p.perpendicular_crossing nk
  exact ⟨e,f,k,l,p.unit,p.upright,nk,nl,p.crossing,cross,
    p.separates p.unit nk (fun h => lf ((p.low k).mp ((p.aligned_axis k).mp h))),
    p.separates p.unit nl (fun h => le ((p.aligned_probe p.unit nl h _ _).mpr s)),
    p.separates p.upright nk (fun h => le ((p.vertical k).mpr h)),
    p.separates p.upright nl (fun h => lf ((p.aligned_probe p.upright nl h _ _).mpr s))⟩

#print axioms perpendicular_crossing
#print axioms four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
