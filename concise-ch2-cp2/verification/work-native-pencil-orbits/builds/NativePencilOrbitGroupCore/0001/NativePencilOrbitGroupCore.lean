import NativePencilOrbitContact
import NativePencilOrbitCancel
import NativePencilOrbitTorsion

/-! Nonzero left factors are precisely the actions of origin-fixing
parallel correspondences on the marked axis. Reversing the correspondence
solves left division and witnesses both inverse equations. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Times Inverse)
open PencilMoves (zero_axis cancel_factor)
variable {X : Type} {Q M : X → X → Prop} {e f o x y z t a : X}

theorem parallel_reverse (m : Generation.Parallel Q M) : Generation.Parallel Q (Reverse M) :=
  ⟨m.onto,m.total,fun n l r => (m.compare n l r).symm⟩

theorem product_axes (xy : Times Q e f x y z) : Radial Q e x ∧ Radial Q e y := by
  obtain ⟨_,_,gx,gy,_⟩ := xy
  exact ⟨gx.1,gy.2.1⟩

namespace Spine
variable (p : Spine Q e f o)
include p

theorem row_zero (rx : Radial Q e x) : Grid Q e f x o x := by
  obtain ⟨k,ck⟩ := p.corner
  exact ⟨rx,zero_axis p.origin,ident,k,o,ck,zero_axis p.origin,ident,flip ((p.low _).mp rx)⟩

theorem times_zero_right (rx : Radial Q e x) : Times Q e f x o o :=
  ⟨x,e,p.row_zero rx,p.row_zero (.inl rfl),rx⟩

theorem times_zero_left (rx : Radial Q e x) : Times Q e f o x o := by
  obtain ⟨_,g⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) rx
  exact ⟨o,_,p.row_zero (zero_axis p.origin),g,zero_axis p.origin⟩

theorem unit_left (rx : Radial Q e x) : Times Q e f e x x := by
  obtain ⟨_,g⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) rx
  exact ⟨_,_,g,g,.inl rfl⟩

theorem unit_right (rx : Radial Q e x) : Times Q e f x e x := by
  rcases p.split rx with z|nz
  · obtain rfl := p.pin z
    exact p.times_zero_left (.inl rfl)
  obtain ⟨_,_,m,hz,fix,ma⟩ := p.scale x rx nz
  obtain rfl := p.pin hz
  exact p.parallel_product m fix ma (.inl rfl) ma

theorem product (rx : Radial Q e x) (ry : Radial Q e y) : ∃ z, Times Q e f x y z := by
  obtain ⟨_,d,dx⟩ := p.moves.dilations x rx
  obtain ⟨_,dy⟩ := d.total y
  exact ⟨_,p.incidence.product p.moves d dx ry dy⟩

theorem product_nonzero (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (xy : Times Q e f x y z) : ¬ Origin Q z := by
  intro hz
  obtain rfl := p.pin hz
  have ey := cancel_factor p.incidence.rays nx xy (p.times_zero_right (product_axes xy).1)
  exact ny (ey.symm ▸ p.origin)

theorem parallel_at (m : Generation.Parallel Q M) (fix : M o o)
    (mx : M e x) (xy : Times Q e f x y a) : M y a := by
  obtain ⟨_,my⟩ := m.total y
  exact p.incidence.rays.single (p.parallel_product m fix mx (product_axes xy).2 my) xy ▸ my

theorem divide_left (rx : Radial Q e x) (nx : ¬ Origin Q x) (rt : Radial Q e t) :
    ∃ y, Radial Q e y ∧ Times Q e f x y t ∧ ∀ z, Times Q e f x z t → z=y := by
  obtain ⟨_,_,m,hz,fix,mx⟩ := p.scale x rx nx
  obtain rfl := p.pin hz
  obtain ⟨_,my⟩ := m.onto t
  have ry := p.parallel_axis (parallel_reverse m) fix rt my
  have xy := p.parallel_product m fix mx ry my
  exact ⟨_,ry,xy,fun _ h => cancel_factor p.incidence.rays nx h xy⟩

theorem two_sided_inverse (rx : Radial Q e x) (nx : ¬ Origin Q x) :
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ Inverse Q e f x y ∧ Inverse Q e f y x ∧
      ∀ z, Inverse Q e f x z ∨ Inverse Q e f z x → z=y := by
  obtain ⟨_,_,m,hz,fix,mx⟩ := p.scale x rx nx
  obtain rfl := p.pin hz
  obtain ⟨_,my⟩ := m.onto e
  have ry := p.parallel_axis (parallel_reverse m) fix (.inl rfl) my
  have xy := p.parallel_product m fix mx ry my
  have yx := p.parallel_product (parallel_reverse m) fix my rx mx
  refine ⟨_,ry,?_,xy,yx,fun _ h => h.elim
    (fun a => cancel_factor p.incidence.rays nx a xy) (fun b => p.cancel_right nx b yx)⟩
  intro hy
  obtain rfl := p.pin hy
  exact p.unit ((p.incidence.rays.single xy (p.times_zero_right rx)).symm ▸ p.origin)

#print axioms parallel_reverse
#print axioms product_axes
#print axioms row_zero
#print axioms times_zero_right
#print axioms times_zero_left
#print axioms unit_left
#print axioms unit_right
#print axioms product
#print axioms product_nonzero
#print axioms parallel_at
#print axioms divide_left
#print axioms two_sided_inverse
end Spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
