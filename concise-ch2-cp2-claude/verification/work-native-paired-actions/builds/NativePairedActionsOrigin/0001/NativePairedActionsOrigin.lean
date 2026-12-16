import NativePairedActionsScan

/-! Test a constant row at the origin and at a point that makes the shifted pairing vanish. No totality of the table is required. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop}

theorem constant_unit (d : Frame K e f o)
    (val : ∀ x y z, K x y z → Scan (KernelEdges K) e x y z)
    (row : ConstantRow K x z) : z=e := by
  have p := d.spine
  have m := Seed.moves p.incidence p.moves
  have ro := zero_axis (e:=e) p.origin
  have one : Radial (KernelEdges K) e e := .inl rfl
  obtain ⟨_,_,gx⟩ := p.cover x
  have j := adjoint_zero p
  have g := pair_grid p gx (p.row_zero ro) j j
    (p.times_zero_right gx.1) (p.times_zero_right gx.2.1) (m.plus_zero ro p.origin)
  have ee := p.unit_left one
  exact (scan_value p g (m.plus_zero one p.origin) ee ee).mp (val _ _ _ (row o))

theorem constant_origin (d : Frame K e f o)
    (val : ∀ x y z, K x y z → Scan (KernelEdges K) e x y z)
    (row : ConstantRow K x z) : Origin (KernelEdges K) x := by
  have p := d.spine
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,a,g,xa,ra,_⟩ := d.along.2 x
  apply (g.bridge.origin xa).mpr
  rcases p.split ra with zero|na
  · exact zero
  have ro := zero_axis (e:=e) p.origin
  have one : Radial (KernelEdges K) e e := .inl rfl
  obtain ⟨_,sum⟩ := m.solve p.origin one ro
  have rn := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1
  obtain ⟨_,rk,ak,_⟩ := p.divide_left ra na rn
  obtain ⟨y,j⟩ := adjoint_exists p rk
  obtain ⟨_,sy⟩ := g.2.1 y
  have v := val a y z ((g.2.2 xa sy z).mp (row _))
  have oo := p.times_zero_right ro
  have zo := (scan_value p (line_pair p ra (j.reverse p) ak) sum oo oo).mp v
  exact (p.unit ((zo.symm.trans (constant_unit d val row)) ▸ p.origin)).elim

#print axioms constant_unit
#print axioms constant_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
