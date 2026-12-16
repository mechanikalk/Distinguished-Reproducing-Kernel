import NativeRelationalFrameMask

/-! One actual incidence at the unit supplies all the positive probes in the frame. Reach and the spine suffice for the remaining fields. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q M : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

theorem unit_observe (p : Spine (KernelEdges K) e f o) (edge : ∃ y, KernelEdges K e y)
    (r : Reach K e o) (x : X) :
    Same (KernelEdges K) e o x ∨ ∃ b, Radial (KernelEdges K) e b ∧ KernelEdges K x b := by
  obtain ⟨a,ra,s⟩ := p.read x
  rcases p.split ra with z|nz
  · exact .inl (p.pin z ▸ s)
  obtain ⟨y,hit⟩ := edge
  obtain ⟨_,_,h,m,_⟩ := r a ra nz
  obtain ⟨v,n⟩ := h.cols.total y
  obtain ⟨b,rb,t⟩ := p.read v
  have ba := (t a ra).mpr (p.symmetric ((h.edge m n).mp hit))
  exact .inr ⟨b,rb,(s b rb).mp (p.symmetric ba)⟩

theorem mask_structure (p : Spine Q e f o) (edge : ∃ x, Q e x) (r : Reach (Mask Q e o) e o) :
    Frame (Mask Q e o) e f o := by
  have g := mask_edges p
  have q := spine_under g p
  obtain ⟨x,h⟩ := edge
  have ex := (g e x).mp h
  obtain ⟨a,ra,s⟩ := q.read x
  refine ⟨q.origin,⟨a,ra,(s e (.inl rfl)).mpr (q.symmetric ex)⟩,
    fun _ => ⟨q.symmetric,q.symmetric⟩,(q.low e).mp (.inl rfl),?_,
    unit_observe q ⟨x,ex⟩ r,mask_along p,q.axis_slide (.inl rfl),?_,mask_swap p⟩
  · intro b u rb low same
    exact q.axis_unique rb ((q.low u).mpr low) same
  · intro y
    constructor
    · intro ry
      rcases q.split ry with z|nz
      · exact .inl z
      obtain ⟨_,_,m,b,_⟩ := r y ry nz
      exact .inr ⟨_,_,m,b⟩
    · rintro (z|⟨_,_,m,b⟩)
      · exact zero_axis z
      · exact q.parallel_axis m.rows m.left (.inl rfl) b

theorem mask_frame (p : Spine (KernelEdges K) e f o) (r : Reach K e o)
    (edge : ∃ x, KernelEdges K e x) : Frame (Mask (KernelEdges K) e o) e f o :=
  mask_structure p edge (mask_reach p r)

theorem mask_frame_iff (p : Spine (KernelEdges K) e f o) (r : Reach K e o) :
    Frame (Mask (KernelEdges K) e o) e f o ↔ ∃ x, KernelEdges K e x := by
  refine ⟨?_,mask_frame p r⟩
  intro d
  obtain ⟨a,_,h⟩ := d.meeting
  exact ⟨a,p.symmetric ((mask_edges p a e).mpr h)⟩

theorem mask_frame_possible (p : Spine (KernelEdges K) e f o) (r : Reach K e o) :
    ¬ ¬ Frame (Mask (KernelEdges K) e o) e f o :=
  fun n => p.unit fun x h => n (mask_frame p r ⟨x,h⟩)

#print axioms unit_observe
#print axioms mask_structure
#print axioms mask_frame
#print axioms mask_frame_iff
#print axioms mask_frame_possible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
