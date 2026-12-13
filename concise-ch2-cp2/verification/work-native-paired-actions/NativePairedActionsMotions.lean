import NativePairedActionsBootstrap

/-! Paired changes of a motion table preserve every probe comparison.
Hence they also act on any table with the same incidence that gives
equal label sets to matching probes. This applies in both directions
to the calibrated projection. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Generation
variable {X : Type} {K L : X → X → X → Prop} {e f o x y u v : X} {M N : X → X → Prop}

theorem motion_probes (h : MotionData K e f o) (j : Action K o M N) (mx : M x u) (ny : N y v) :
    SameProbes (KernelEdges K) x y u v := by
  have p := h.spine
  obtain ⟨_,ma⟩ := j.rows.total e
  obtain ⟨_,nb⟩ := j.cols.total e
  obtain ⟨_,adj⟩ := adjoint_exists p (p.parallel_axis j.cols j.right (.inl rfl) nb)
  have ak := j.inverse p h.anchor ma nb adj
  obtain ⟨_,rt,g,_⟩ := pair_value p x y
  obtain ⟨_,at'⟩ := p.product (product_axes ak).1 rt
  have rk := p.associate (h.comm at') ak (p.unit_right rt)
  have b := pair_move p j.rows j.cols j.left j.right ma nb adj mx ny g at' rk
  exact (probe_equal p g b).mpr rfl

theorem motion_transfer (h : MotionData K e f o)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) (r : PreservesProbes (KernelEdges L) L)
    (j : Action K o M N) : Action L o M N :=
  ⟨parallel_under g j.rows,parallel_under g j.cols,j.left,j.right,
    fun mx ny => r _ _ _ _ (probes_under g (motion_probes h j mx ny))⟩

theorem motion_projection_actions (h : MotionData K e f o)
    (v : Agree L (Dual (KernelEdges K) e true)) (M N : X → X → Prop) :
    Action K o M N ↔ Action L o M N := by
  obtain ⟨p,g,_⟩ := h.projection v
  exact ⟨motion_transfer h g p.2.1,motion_transfer p.motion g.reverse (motion_iff.mp h).2.1⟩

theorem motion_actions (h : MotionData K e f o) (M N : X → X → Prop) :
    Action K o M N ↔ Action (Dual (KernelEdges K) e true) o M N :=
  motion_projection_actions h (fun _ _ _ => Iff.rfl) M N

#print axioms motion_probes
#print axioms motion_transfer
#print axioms motion_projection_actions
#print axioms motion_actions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
