import NativePairedActionsSparseBase
import NativePairedActionsVisible

/-! The deletion also preserves both sets of motions. The radial
comparisons remain visible in the marked column, although the table
is missing an entire cell in the origin column. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Generation
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {K : X → X → X → Prop} {e f o x y u v z : X}
variable {M N S : X → X → Prop}

variable (d : Datum K e f o)
include d

theorem sparse_actions (M N : X → X → Prop) : Action K o M N ↔ Action (Sparse K o) o M N := by
  have g := sparse_edges d
  constructor
  · intro h
    refine ⟨parallel_under g h.rows,parallel_under g h.cols,h.left,h.right,?_⟩
    intro x y u v mx ny z
    have left := (sparse_pin d x).symm.trans ((h.origin mx).trans (sparse_pin d u))
    have right := (sparse_pin d y).symm.trans
      (((reverse_action d h).origin ny).trans (sparse_pin d v))
    exact and_congr (h.labels mx ny z) (or_congr left (not_congr right))
  · intro h
    refine ⟨parallel_under g.reverse h.rows,parallel_under g.reverse h.cols,h.left,h.right,?_⟩
    intro x y u v mx ny z
    have edge {a b} (ma : M a b) : KernelEdges K a y ↔ KernelEdges K b v :=
      (g _ _).trans ((h.edge ma ny).trans (g _ _).symm)
    have col : Origin (KernelEdges K) y ↔ Origin (KernelEdges K) v := by
      constructor
      · intro hy b hit
        obtain ⟨_,ma⟩ := h.rows.onto b
        exact hy _ (d.spine.symmetric ((edge ma).mpr (d.spine.symmetric hit)))
      · intro hv a hit
        obtain ⟨_,ma⟩ := h.rows.total a
        exact hv _ (d.spine.symmetric ((edge ma).mp (d.spine.symmetric hit)))
    exact sparse_restore d ((sparse_pin d y).symm.trans (col.trans (sparse_pin d v)))
      (h.labels mx ny z)

theorem sparse_observations : SameObservations K (Sparse K o) := by
  have g := sparse_edges d
  have tr := sparse_transports d
  refine observations g (sparse_rows d) tr ?_
  intro T
  constructor
  · intro h
    exact ⟨h.total,h.onto,fun r s => h.respects ((g.row _ _).mpr r) ((g.row _ _).mpr s),
      ((tr T).mp (table_transport h)).2.2⟩
  · intro h
    exact ⟨h.total,h.onto,fun r s => h.respects ((g.row _ _).mp r) ((g.row _ _).mp s),
      ((tr T).mpr (table_transport h)).2.2⟩

theorem sparse_frame : Frame (Sparse K o) e f o := by
  have frame := datum_frame d
  have g := sparse_edges d
  have site := (pencil_data_iff.mpr d).change (sparse_observations d)
  obtain ⟨u,ru,hit⟩ := frame.meeting
  refine ⟨(g.origin _).mp frame.origin,⟨u,(g.radial _ _).mp ru,(g _ _).mp hit⟩,
    fun x => (g _ _).symm.trans ((frame.reciprocity x).trans (g _ _)),
    (g.same _ _ _).mp frame.transverse,?_,?_,site.2.2.2,site.2.2.1,?_,?_⟩
  · intro _ _ r s h
    exact frame.distinguish _ _ ((g.radial _ _).mpr r) ((g.same _ _ _).mpr s)
      ((g.same _ _ _).mpr h)
  · intro a
    exact (frame.observe a).imp (g.same _ _ _).mp (fun ⟨_,r,t⟩ =>
      ⟨_,(g.radial _ _).mp r,(g _ _).mp t⟩)
  · intro a
    exact (g.radial _ _).symm.trans ((frame.orbit a).trans (or_congr (g.origin _)
      (exists_congr fun M => exists_congr fun N => and_congr (sparse_actions d M N) Iff.rfl)))
  · intro M N h
    exact (sparse_actions d N M).mp (frame.swap M N ((sparse_actions d M N).mpr h))

theorem sparse_visible : Visible (Sparse K o) e := by
  intro a _
  obtain ⟨_,v⟩ := d.2.1 a e
  exact ⟨a,e,_,fun _ _ => Iff.rfl,v,.inr (fun eq => d.spine.unit ((sparse_pin d e).mpr eq))⟩

#print axioms sparse_actions
#print axioms sparse_observations
#print axioms sparse_frame
#print axioms sparse_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
