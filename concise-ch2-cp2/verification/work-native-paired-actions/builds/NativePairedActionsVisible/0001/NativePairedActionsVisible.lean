import NativePairedActionsCentral
import NativePairedActionsScan

/-! One occupied comparison per radial probe class supplies every
cube. Only existing labels, before and after a paired action, need to
pass the chord test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Generation
open NativeIncidencePlane (Radial)
open PencilMoves (product_axis)
variable {X : Type} {K : X → X → X → Prop} {e f o : X}

def Visible (K : X → X → X → Prop) (e : X) :=
  ∀ a, Radial (KernelEdges K) e a →
    ∃ x y z, SameProbes (KernelEdges K) x y a e ∧ K x y z

theorem visible_comm (p : Spine (KernelEdges K) e f o) (anc : Anchor (KernelEdges K) e)
    (r : Reach K e o) (val : ∀ x y z, K x y z → Scan (KernelEdges K) e x y z)
    (occ : Visible K e) :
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
  have one : Radial (KernelEdges K) e e := .inl rfl
  obtain ⟨y,ey⟩ := m.solve p.origin one (product_axes hh).1
  have ry := ((add _ _ _).mpr ey).2.1
  obtain ⟨u,v,_,probes,label⟩ := occ y ry
  have pair := (probe_pair p probes y).mpr (p.unit_pair ry)
  obtain rfl := (scan_value p pair ey hh ih).mp (val _ _ _ label)
  obtain ⟨_,mu⟩ := act.rows.total u
  obtain ⟨_,nv⟩ := act.cols.total v
  obtain ⟨_,ay⟩ := p.product ra ry
  obtain ⟨_,tk⟩ := p.product (product_axis ay) adj.1
  have shifted := pair_move p act.rows act.cols act.left act.right ma nb adj mu nv pair ay tk
  obtain ⟨_,ex⟩ := m.sum_exists p.origin one (product_axis tk)
  obtain ⟨_,sq⟩ := p.product ex.1 ex.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) ex.1
  have moved := val _ _ _ ((act.labels mu nv _).mp label)
  obtain rfl := (scan_value p shifted ex sq cu).mp moved
  obtain ⟨_,ia⟩ := p.product ex.1 ra
  exact commute_cube p ia (conjugate_sum p ak ay tk ex ey ia) sq cu hh ih ca

#print axioms Visible
#print axioms visible_comm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
