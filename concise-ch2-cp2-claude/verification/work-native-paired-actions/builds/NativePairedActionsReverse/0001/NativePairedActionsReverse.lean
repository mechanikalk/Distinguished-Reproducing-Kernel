import NativePairedActionsReach
import NativePairedActionsInverse

/-! Taking adjoints reverses the unit product, so exchanging the two motions preserves every table entry. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop} {M N : X → X → Prop}

theorem reverse_action (d : Datum K e f o) (h : Action K o M N) : Action K o N M := by
  have p := d.spine
  obtain ⟨a,ma⟩ := h.rows.total e
  obtain ⟨b,nb⟩ := h.cols.total e
  have rb := p.parallel_axis h.cols h.right (.inl rfl) nb
  obtain ⟨_,bk⟩ := adjoint_exists p rb
  have ak := h.inverse p (datum_iff.mp d).2.1 ma nb bk
  obtain ⟨_,aj⟩ := adjoint_exists p (product_axes ak).1
  obtain ⟨_,bj⟩ := p.product rb aj.1
  obtain rfl := adjoint_unique p (aj.product p (bk.reverse p) ak bj) (adjoint_unit p)
  exact make_action d h.cols h.rows h.right h.left nb ma aj bj

#print axioms reverse_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
