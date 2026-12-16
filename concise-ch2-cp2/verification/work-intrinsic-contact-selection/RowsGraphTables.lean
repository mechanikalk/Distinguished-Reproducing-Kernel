import RowsGraphGrid

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.RowsGraph
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction Generation OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Plus Times Origin)
open NativeIncidenceDiagram.PencilMoves (product_axis zero_axis)
open Probes (Entries)
open FrameBridge PhaseGrowth EventFrame
variable {F X : Type} [Fld F] {K : X → X → X → Prop} {P : X → X → Prop}
variable {e f o x y z : X} {a b c : F} {U V W Z : Pt F} {S : X → F → Prop}

/-- An arbitrary point is covered. If its coordinate is a label
    on the first axis, the original point itself realizes that label. -/
theorem rows_graph_output (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (dz : rows_graph_plane P e f S z W) (a : F) : (a,𝟘)=W ↔ S z a := by
  refine Iff.trans ?_ (rows_graph_label p s z a)
  exact ⟨fun eq => eq.symm ▸ dz,fun dx => (rows_graph_rows p s dx dz).mp (fun _ => Iff.rfl)⟩

/-- Read both signs at the actual output z. In particular no output
    selector, section of the projection, or representative of z is given. -/
theorem rows_graph_tables (r : ReturnsAt K e f o) (s : rows_graph_axis (Links K) e f S)
    (dx : rows_graph_plane (Links K) e f S x U) (dy : rows_graph_plane (Links K) e f S y V)
    (z : X) :
    (K x y z ↔ S z (compactPoint U V).1) ∧
    (Dual (Links K) e false x y z ↔ S z (negPoint U V).1) := by
  have br := rows_graph_bridge r s
  have tr := xfer_dual r.spine (ReflectionExamples.model_frame F).1.spine br
    (rows_graph_marks r.spine s).1
  obtain ⟨W,dz⟩ := br.left z
  have compact := (Release.geometry r).2.2.2 x y z
  have pos := (tr true dx dy dz).trans (event_compact_graph F U V W)
  have neg := (tr false dx dy dz).trans (event_signed_graph F U V W)
  exact ⟨compact.trans (pos.trans (rows_graph_output r.spine s dz (compactPoint U V).1)),
    neg.trans (rows_graph_output r.spine s dz (negPoint U V).1)⟩

/-- A description for arbitrary inputs and outputs, using only
    existentially quantified coordinates for the input points. -/
theorem rows_graph_labels (r : ReturnsAt K e f o) (s : rows_graph_axis (Links K) e f S)
    (x y z : X) :
    let D := rows_graph_plane (Links K) e f S
    (K x y z ↔ ∃ U V, D x U ∧ D y V ∧ S z (compactPoint U V).1) ∧
    (Dual (Links K) e false x y z ↔ ∃ U V, D x U ∧ D y V ∧ S z (negPoint U V).1) := by
  intro D
  obtain ⟨U,dx⟩ := rows_graph_left r.spine s x
  obtain ⟨V,dy⟩ := rows_graph_left r.spine s y
  obtain ⟨pos,neg⟩ := rows_graph_tables r s dx dy z
  exact ⟨⟨fun v => ⟨U,V,dx,dy,pos.mp v⟩,
    fun ⟨_,_,du,dv,h⟩ => (rows_graph_tables r s du dv z).1.mpr h⟩,
    ⟨fun v => ⟨U,V,dx,dy,neg.mp v⟩,
    fun ⟨_,_,du,dv,h⟩ => (rows_graph_tables r s du dv z).2.mpr h⟩⟩

theorem rows_graph_operators (r : ReturnsAt K e f o) (s : rows_graph_axis (Links K) e f S)
    (dx : rows_graph_plane (Links K) e f S x U) (dy : rows_graph_plane (Links K) e f S y V)
    (dz : rows_graph_plane (Links K) e f S z W) :
    let A := Links K
    let B := Links (Entries (compactPoint (F:=F)))
    (Projective.plus A e x y z ↔ Projective.plus B pe U V W) ∧
    (Projective.minus A e x y z ↔ Projective.minus B pe U V W) ∧
    (Projective.times A e x y z ↔ Projective.times B pe U V W) ∧
    (Projective.inverse A e x y ↔ Projective.inverse B pe U V) ∧
    (Projective.exponent A e x y z ↔ Projective.exponent B pe U V W) ∧
    (Projective.both A e x y z ↔ Projective.both B pe U V W) ∧
    (Projective.either A e x y z ↔ Projective.either B pe U V W) ∧
    (Projective.star A e x y ↔ Projective.star B pe U V) := by
  intro A B
  have br := rows_graph_bridge r s
  have m := (rows_graph_marks r.spine s).1
  have p := r.spine
  have q := (ReflectionExamples.model_frame F).1.spine
  exact ⟨xfer_plus p q br m dx dy dz,xfer_minus p q br m dx dy dz,
    xfer_times p q br m dx dy dz,xfer_inverse p q br m dx dy,
    xfer_exponent p q br m dx dy dz,xfer_both p q br m dx dy dz,
    xfer_either p q br m dx dy dz,xfer_star p q br m dx dy⟩

theorem rows_graph_metrics (r : ReturnsAt K e f o) (s : rows_graph_axis (Links K) e f S)
    (dx : rows_graph_plane (Links K) e f S x U) (dy : rows_graph_plane (Links K) e f S y V)
    (dz : rows_graph_plane (Links K) e f S z W) (sign : Bool) :
    let A := Links K
    let B := Links (Entries (compactPoint (F:=F)))
    (Projective.domain A e sign x y ↔ Projective.domain B pe sign U V) ∧
    (Projective.quadrance A e sign x y z ↔ Projective.quadrance B pe sign U V W) ∧
    (Projective.spread A e sign x y z ↔ Projective.spread B pe sign U V W) := by
  intro A B
  have br := rows_graph_bridge r s
  have m := (rows_graph_marks r.spine s).1
  have p := r.spine
  have q := (ReflectionExamples.model_frame F).1.spine
  exact ⟨xfer_domain p q br m sign dx dy,xfer_quadrance p q br m sign dx dy dz,
    xfer_spread p q br m sign dx dy dz⟩

#print axioms rows_graph_output
#print axioms rows_graph_tables
#print axioms rows_graph_labels
#print axioms rows_graph_operators
#print axioms rows_graph_metrics
end Concise.FieldModel.RowsGraph
