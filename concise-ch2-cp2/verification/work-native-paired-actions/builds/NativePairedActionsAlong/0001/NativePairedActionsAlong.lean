import NativePairedActionsBootstrap

/-! Transport of the compact labels preserves the shifted form. Cancelling its unit shift gives matching probes, so the same motions transport the original table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop} {S : X → X → Prop}

theorem motion_transport (h : MotionData K e f o)
    (t : Transport (Dual (KernelEdges K) e true) S) : Transport K S := by
  have p := h.spine
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have v := ((first_motions p h.anchor h.comm (K:=Dual (KernelEdges K) e true)
    (fun _ _ _ => Iff.rfl)).1 S).mp t
  refine ⟨t.1,t.2.1,?_⟩
  intro x y r s xr ys
  obtain ⟨a,ra,g,_⟩ := pair_value p x y
  obtain ⟨b,sum⟩ := m.sum_exists p.origin (.inl rfl) ra
  have first : Projective.form (KernelEdges K) e true x y b := ⟨a,g,(add _ _ _).mpr sum⟩
  obtain ⟨_,j,sum'⟩ := (v.2.2 xr ys b).mp first
  have eq := m.cancel p.origin sum ((add _ _ _).mp sum')
  exact (motion_iff.mp h).2.1 x y r s ((probe_equal p g j).mpr eq)

theorem motion_site (h : MotionData K e f o) : Site (KernelEdges K) e f o K := by
  have d := h.projection (L:=Dual (KernelEdges K) e true) (fun _ _ _ => Iff.rfl)
  exact site_under d.2.1.reverse (fun _ => motion_transport h) (pencil_data_iff.mp d.1).1

#print axioms motion_transport
#print axioms motion_site
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
