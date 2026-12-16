import NativeRelationalFrameNames
import NativeRelationalFrameTranspose

/-! The common negative scale preserves the ordered pairing itself.
Swapping a pair of motions carries the resulting witness from the unit
to each seen pole. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Seed Generation
open NativeIncidencePlane (Radial Plus)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o x t : X}

variable (p : Spine (KernelEdges K) e f o)
include p

theorem visible_negative (probe : PreservesProbes (KernelEdges K) K)
    (v : Radial (KernelEdges K) e x) (neg : Plus (KernelEdges K) e f e x o) :
    Seen K e o x := by
  have m := Seed.moves p.incidence p.moves
  have nx := fun hx => p.unit ((m.single p.origin (m.plus_zero (.inl rfl) hx) neg).symm ▸ p.origin)
  obtain ⟨_,adj⟩ := adjoint_exists p v
  obtain ⟨_,hz,sum⟩ := (adjoint_unit p).negative p adj ⟨o,p.origin,neg⟩
  obtain rfl := m.cancel p.origin neg (p.pin hz ▸ sum)
  obtain ⟨M,_,j,ho,mo,mx⟩ := p.scale x v nx
  obtain rfl := p.pin ho
  refine ⟨M,M,⟨j,j,mo,mo,?_⟩,mx⟩
  intro a b u w ma mb
  obtain ⟨_,rt,h,_⟩ := pair_value p a b
  obtain ⟨_,xt⟩ := p.product v rt
  have opposite := p.right_dist neg (p.unit_left rt) xt (p.times_zero_left rt)
  obtain ⟨_,back⟩ := p.product (product_axis xt) v
  have eq := opposite_factors p opposite neg (p.unit_right rt) back
  have k := pair_move p j j mo mo mx mx adj ma mb h xt back
  exact probe a b u w ((probe_equal p h k).mpr eq)

theorem visible_opposite (a : Anchor (KernelEdges K) e)
    (g : Agree K (Dual (KernelEdges K) e true))
    (v : Radial (KernelEdges K) e x) (h : KernelEdges K x e) : Seen K e o x := by
  obtain ⟨_,hz,neg⟩ := (anchor_edge p.incidence p.moves a v).mp (p.symmetric h)
  exact visible_negative p (dual_probes p true g) v (p.pin hz ▸ neg)

theorem visible_shift (swap : Swap K o)
    (base : ∀ y, Radial (KernelEdges K) e y → KernelEdges K y e → Seen K e o y)
    (v : Radial (KernelEdges K) e x) (s : Seen K e o t)
    (h : KernelEdges K x t) : Seen K e o x := by
  obtain ⟨M,N,j,mt⟩ := s
  obtain ⟨y,ny⟩ := j.cols.onto x
  have ry := p.parallel_axis (parallel_reverse j.cols) j.right v ny
  have k := swap M N j
  obtain ⟨_,_,u,uy⟩ := base y ry ((k.edge ny mt).mpr h)
  exact ⟨_,_,u.compose k,y,uy,ny⟩

theorem visible_contact (a : Anchor (KernelEdges K) e)
    (g : Agree K (Dual (KernelEdges K) e true))
    (v : Radial (KernelEdges K) e x) (s : Seen K e o t)
    (h : KernelEdges K x t) : Seen K e o x :=
  visible_shift p (transpose_swap (transpose_signed p g) o)
    (fun _ => visible_opposite p a g) v s h

theorem contact_anchor (g : Agree K (Dual (KernelEdges K) e true)) :
    Anchor (KernelEdges K) e := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨u,eu⟩ := m.solve p.origin (.inl rfl) (zero_axis p.origin)
  have ru := ((join_iff p).mpr eu).2.1
  have oo := p.times_zero_left (zero_axis p.origin)
  have into {a b c} (h : Scan (KernelEdges K) e a b c) :=
    (g a b c).mpr ((scan_dual p a b c).mp h)
  exact ⟨o,u,p.origin,ru,((join_iff p).mpr (m.commute p.origin eu)).2.2.2,
    o,e,into ((scan_value p (p.unit_pair ru) eu oo oo).mpr rfl),fun y => into (scan_row p y)⟩

theorem visible_of_dual (g : Agree K (Dual (KernelEdges K) e true))
    (v : Radial (KernelEdges K) e x) (s : Seen K e o t)
    (h : KernelEdges K x t) : Seen K e o x :=
  visible_contact p (contact_anchor p g) g v s h

#print axioms visible_negative
#print axioms visible_opposite
#print axioms visible_shift
#print axioms visible_contact
#print axioms contact_anchor
#print axioms visible_of_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
