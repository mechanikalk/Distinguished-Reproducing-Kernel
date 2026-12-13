import NativePairedActionsInverse
import NativePairedActionsCubes
import NativePairedActionsConjugate

/-! A paired action conjugates the shifted pairing by its first
axis image. Its unchanged output is therefore a cube commuting with
that image. Reaching all nonzero points makes every cube central. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Generation
open NativeIncidencePlane (Radial)
open PencilMoves (product_axis)
variable {X : Type} {K : X → X → X → Prop} {e f o : X}

theorem paired_comm (p : Spine (KernelEdges K) e f o) (anc : Anchor (KernelEdges K) e)
    (r : Reach K e o) (val : Agree K (Dual (KernelEdges K) e true)) :
    Abelian (KernelEdges K) e f := by
  apply of_central_cubes p anc
  intro h i c a z hh ih ca
  have ra := (product_axes ca).2
  rcases p.split ra with zero|na
  · obtain rfl := p.pin zero
    obtain rfl := p.incidence.rays.single ca (p.times_zero_right (product_axis ih))
    exact p.times_zero_left (product_axis ih)
  obtain ⟨_,_,act,ma,_⟩ := r a ra na
  obtain ⟨b,nb⟩ := act.cols.total e
  obtain ⟨_,adj⟩ := adjoint_exists p (p.parallel_axis act.cols act.right (.inl rfl) nb)
  have ak := act.inverse p anc ma nb adj
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have one : Radial (KernelEdges K) e e := .inl rfl
  obtain ⟨y,ey⟩ := m.solve p.origin one (product_axes hh).1
  have ry := ((add _ _ _).mpr ey).2.1
  obtain ⟨u,my⟩ := act.rows.total y
  obtain ⟨_,ay⟩ := p.product ra ry
  obtain ⟨_,tk⟩ := p.product (product_axis ay) adj.1
  have shifted := pair_move p act.rows act.cols act.left act.right ma nb adj my nb
    (p.unit_pair ry) ay tk
  have entry : K y e c := (val _ _ _).mpr
    ⟨h,⟨_,p.unit_pair ry,(add _ _ _).mpr ey⟩,i,(mul _ _ _).mpr hh,(mul _ _ _).mpr ih⟩
  obtain ⟨_,⟨_,pair,plus⟩,_,sq,cu⟩ :=
    (val u b c).mp ((act.labels my nb c).mp entry)
  obtain rfl := pair_unique p pair shifted
  have ex := (add _ _ _).mp plus
  obtain ⟨_,ia⟩ := p.product ex.1 ra
  have ah := conjugate_sum p ak ay tk ex ey ia
  exact commute_cube p ia ah ((mul _ _ _).mp sq) ((mul _ _ _).mp cu) hh ih ca

#print axioms paired_comm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
