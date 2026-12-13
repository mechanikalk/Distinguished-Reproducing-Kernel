import NativePencilOrbitFourCore

/-! Translate a shared pair to the origin. Any surviving edge of
the other image would place both tests on a common ray. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop} {e f o k l x y : X}
variable (p : Spine Q e f o)
include p

private theorem four_reverse (h : Q x y) : Q y x := by
  obtain ⟨_,_,g,dx,rx⟩ := p.orbits.transitive x
  obtain ⟨_,dy⟩ := g.left y
  exact (g.edge dy dx).mpr (p.reverse rx ((g.edge dx dy).mp h))

theorem separates (nk : ¬ Origin Q k) (nl : ¬ Origin Q l) (n : ¬ Aligned Q k l) :
    Generation.Separates Q k l := by
  intro x y a b
  obtain ⟨_,g,xo⟩ := p.move x
  obtain ⟨z,yz⟩ := g.total y
  have hz : Origin Q z := by
    intro t h
    have nz : ¬ Origin Q z := fun ho => ho t h
    exact n (p.common_silent nz nk (p.reciprocal_probe nk nz ((g.compare nk xo yz).mp a))
      (p.reciprocal_probe nl nz ((g.compare nl xo yz).mp b)))
  obtain rfl := p.pin hz
  intro t
  have probe (nt : ¬ Origin Q t) := (g.compare nt xo yz).mpr ident t (.inl rfl)
  exact ⟨fun h => (probe (fun ht => ht x (p.four_reverse h))).mp h,
    fun h => (probe (fun ht => ht y (p.four_reverse h))).mpr h⟩

#print axioms separates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
